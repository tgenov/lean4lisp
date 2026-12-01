;;;; kc/ref/interp.lisp -- the reference interpreter for KC.
;;;;
;;;; It implements doc/design/calculus.md §1-§4 and §10, and prints results
;;;; as §11 says.  Subset of CL: DEFUN, LET, COND, CASE, LOOP, hash tables,
;;;; one DEFSTRUCT; no macros of its own, no CLOS.  The static phases call
;;;; ERROR; only KC-RUN-TEXT (the top-level boundary) catches it.
;;;; Parts:  (a) reader  (b) desugaring (§2)  (c) static check (§2, §10)
;;;;         (d) CEK machine (§4)  (e) primitives (§3)  (f) printer (§11)
;;;;
;;;; Values:  integer -> Lisp integer;  <C v1..vk> -> simple vector #(C v1..vk);
;;;;          closure <lambda xs. e, rho> -> struct CLOSURE (params body env).
;;;; Environments are association lists (§7).
;;;;
;;;; Correspondence (§7).  The machine has a control C (an expression to
;;;; evaluate, or a value to return), an environment E and a stack K of frames.
;;;; Each rule of §4 maps to these transitions:
;;;;   VAR     eval x               -> return rho(x)
;;;;   INT     eval n               -> return n
;;;;   LAM     eval (lambda xs e)   -> return CLOSURE(xs, e, rho)
;;;;   CON, PRIM, GLOBAL, CALL, ABORT
;;;;           eval (h e1..ek)      -> push ARGS(h, done=(), todo=e1..ek, rho)
;;;;           NEXT with todo e:rest -> replace frame by ARGS(h, done, rest); eval e
;;;;           return v to ARGS     -> add v to done; NEXT
;;;;           NEXT with todo empty -> pop frame; conclude the rule:
;;;;             CON    return #(C v1..vk)
;;;;             PRIM   return prim(v1..vk), or abort (§3, C-7)
;;;;             ABORT  abort(v1, v2)
;;;;             GLOBAL charge fuel (C-9); eval body in [xi -> vi]
;;;;             CALL   v0 not a closure of arity k -> abort(TypeError, v0) (CALLERR);
;;;;                    else charge fuel; eval body in rho'[xi -> vi]
;;;;   LET     eval (let x e1 e2)   -> push LET(x, e2, rho); eval e1
;;;;           return v to LET      -> pop; eval e2 in rho[x -> v]
;;;;   MATCH   eval (match e cl..)  -> push MATCH(cl.., rho); eval e
;;;;           return v to MATCH    -> pop; first matching clause: eval body
;;;;                                   in rho[bindings]; none: abort(MatchFailure, v)
;;;;   An abort discards every frame: the machine returns it at once.  That is
;;;;   the implicit abort companion of each rule.  The empty stack plus a
;;;;   returned value is the final result.
;;;;
;;;; Strategies (§7, ADR-016), in part (g).  S-1 hash-consing: HC gives a
;;;; constructed value a canonical node, so equal values are usually EQ;
;;;; EQUAL and the closure scan use that, but EQUAL still compares
;;;; structurally.  S-2 define-memo: a table from the COMPLETE argument
;;;; tuple (compared with EQUAL) to the value, for one run.  Both are
;;;; invisible: KC values have no identity and KC functions are pure.

(defpackage #:lean4lisp.kc
  (:use #:common-lisp)
  (:export #:kc-load-program #:kc-run #:kc-parse-values #:kc-run-text
           #:kc-print-value #:kc-result-string #:kc-sym #:kc-list #:*default-fuel*))

(in-package #:lean4lisp.kc)

(defvar *src* (or (find-package "LEAN4LISP.KC.SOURCE") (make-package "LEAN4LISP.KC.SOURCE" :use '()))
  "Private package for the symbols of KC source text.")
(defparameter *default-fuel* 1000000000 "C-9.")
(defvar *info* (make-hash-table :test 'eq) "S-1, part (g).")
(defvar *hc* (make-hash-table :test 'eql) "S-1, part (g).")
(defparameter *info-limit* 2000000 "S-1: *INFO* and *HC* are emptied at this size.")
(defvar *memo* (make-hash-table :test 'eql) "S-2, part (g).")
(defvar *memo-count* 0 "S-2: the number of entries in *MEMO*.")
(defparameter *memo-limit* 500000 "S-2: *MEMO* is emptied when it holds this many entries.")
(defparameter *memo-min-size* 8 "S-2: a call is memoised only if an argument has this tree size.")

(defun kc-sym (name) (intern name *src*))
(defun fail (fmt &rest args) (error "KC static error: ~?" fmt args))
(defun src-symbol-p (x) (and x (symbolp x) (eq (symbol-package x) *src*)))

;;; (a) Reader.  LEX-CHECK enforces the token grammar C-1 on the raw text;
;;; then the CL reader (case preserved, no #. evaluation) builds the tree.
(defun symbol-char-p (c)
  (or (char<= #\a c #\z) (char<= #\A c #\Z) (char<= #\0 c #\9) (find c "_!?*<>=+-")))

(defun check-token (tok)
  (let ((start (if (char= (char tok 0) #\-) 1 0)))
    (cond ((and (< start (length tok)) (every #'digit-char-p (subseq tok start))) t)
          ((digit-char-p (char tok 0)) (fail "bad token ~A" tok))
          ((and (> (length tok) 1) (find (char tok 0) "+-") (digit-char-p (char tok 1)))
           (fail "bad token ~A" tok))
          (t t))))

(defun lex-check (text)
  (let ((i 0) (n (length text)) (start nil))
    (loop
      (let ((c (if (< i n) (char text i) nil)))
        (cond ((and c (symbol-char-p c)) (unless start (setf start i)) (incf i))
              (t (when start (check-token (subseq text start i)) (setf start nil))
                 (cond ((null c) (return t))
                       ((find c '(#\( #\) #\Space #\Tab #\Newline #\Return #\Page)) (incf i))
                       ((char= c #\;)
                        (loop while (and (< i n) (char/= (char text i) #\Newline)) do (incf i)))
                       ((char= c #\")
                        (incf i)
                        (loop (when (>= i n) (fail "unterminated string"))
                              (let ((d (char text i)))
                                (cond ((char= d #\") (incf i) (return))
                                      ((char= d #\\)
                                       (unless (and (< (1+ i) n) (find (char text (1+ i)) "\"\\"))
                                         (fail "bad string escape"))
                                       (incf i 2))
                                      (t (incf i))))))
                       (t (fail "character ~S is not allowed" c)))))))))

(defun read-source (text)
  "The list of S-expressions in TEXT."
  (lex-check text)
  (let ((*readtable* (copy-readtable nil)) (*read-eval* nil) (*package* *src*)
        (*read-base* 10) (forms '()))
    (setf (readtable-case *readtable*) :preserve)
    (with-input-from-string (in text)
      (loop for form = (read in nil in) until (eq form in) do (push form forms)))
    (nreverse forms)))

(defun read-file (path)
  (with-open-file (in path :external-format :utf-8)
    (let ((text (make-string (file-length in))))
      (read-source (subseq text 0 (read-sequence text in))))))

;;; (b) Desugaring: the derived forms of §2, by these rules and no others.
(defun head-is (form name) (and (consp form) (eq (car form) (kc-sym name))))

(defun desugar (e)
  (cond ((stringp e) (desugar (cons (kc-sym "list") (map 'list #'char-code e))))
        ((atom e) e)
        (t (let ((args (cdr e)) (n (length (cdr e))))
             (flet ((need (k) (unless (= n k) (fail "~A needs ~D arguments" (car e) k)))
                    (mk (name &rest xs) (cons (kc-sym name) xs)))
               (cond ((head-is e "if") (need 3)
                      (desugar (mk "match" (first args) (list (mk "True") (second args))
                                   (list (mk "False") (third args)))))
                     ((head-is e "and") (need 2) (desugar (mk "if" (first args) (second args) (mk "False"))))
                     ((head-is e "or") (need 2) (desugar (mk "if" (first args) (mk "True") (second args))))
                     ((head-is e "let*") (need 2)
                      (let ((bs (first args)))
                        (cond ((null bs) (desugar (second args)))
                              ((and (consp bs) (consp (car bs)) (= (length (car bs)) 2))
                               (desugar (mk "let" (caar bs) (cadar bs) (mk "let*" (cdr bs) (second args)))))
                              (t (fail "bad let* bindings")))))
                     ((head-is e "cond")
                      (let ((c (first args)))
                        (cond ((not (and (consp c) (= (length c) 2))) (fail "bad cond clause"))
                              ((head-is c "else") (if (= n 1) (desugar (second c)) (fail "else must be last")))
                              ((= n 1) (fail "cond must end with else"))
                              (t (desugar (mk "if" (first c) (second c) (cons (kc-sym "cond") (cdr args))))))))
                     ((head-is e "list")
                      (let ((acc (mk "Nil")))
                        (dolist (x (reverse (mapcar #'desugar args)) acc)
                          (setf acc (mk "Cons" x acc)))))
                     ((and (head-is e "lambda") (= n 2)) (list (car e) (first args) (desugar (second args))))
                     ((and (head-is e "let") (= n 3))
                      (list (car e) (first args) (desugar (second args)) (desugar (third args))))
                     ((and (head-is e "match") (>= n 1))
                      (list* (car e) (desugar (first args))
                             (mapcar (lambda (c) (if (and (consp c) (= (length c) 2))
                                                     (list (first c) (desugar (second c)))
                                                     c))
                                     (rest args))))
                     (t (cons (car e) (mapcar #'desugar args)))))))))

;;; (c) Static check (§2, C-3..C-6).  A program is a hash table from symbol
;;; to entry: (:keyword) (:prim k) (:type) (:ctor k) (:global params body).
;;; CHECK-EXPR turns a desugared expression into a core node:
;;;   (:int n) (:var x) (:con C e..) (:global g e..) (:prim p e..)
;;;   (:lam xs e) (:call e e..) (:let x e1 e2) (:abort e1 e2)
;;;   (:match e clause..), clause = (C xs e) or (:default e)
(defparameter *builtin-source*
  "(data Bool (False) (True)) (data List (Nil) (Cons head tail))
   (data Fault (TypeError) (MatchFailure) (OutOfFuel))")
(defparameter *prims*
  '(("+" . 2) ("-" . 2) ("*" . 2) ("div" . 2) ("mod" . 2) ("<" . 2) ("=" . 2) ("equal" . 2) ("int?" . 1)))
(defparameter *keywords*
  '("data" "define" "define-memo" "lambda" "call" "let" "match" "abort"
    "if" "let*" "and" "or" "cond" "else" "list" "_"))

(defun entry (prog s) (and (symbolp s) (gethash s prog)))

(defun check-var (prog x)
  (unless (and (src-symbol-p x) (null (entry prog x))) (fail "~S cannot be a variable" x))
  x)

(defun check-params (prog xs)
  (unless (listp xs) (fail "bad parameter list ~S" xs))
  (loop for (x . rest) on xs
        do (check-var prog x) (when (member x rest) (fail "~A occurs twice" x)))
  xs)

(defun check-expr (prog e scope)
  (cond ((integerp e) (list :int e))
        ((src-symbol-p e) (if (member e scope) (list :var e) (fail "unbound variable ~A" e)))
        ((or (atom e) (not (src-symbol-p (car e)))) (fail "not an expression: ~S" e))
        (t (let* ((h (car e)) (args (cdr e)) (n (length args)) (info (entry prog h)))
             (flet ((sub (x) (check-expr prog x scope))
                    (need (k) (unless (= n k) (fail "~A needs ~D arguments" h k))))
               (case (car info)
                 (:ctor (need (second info)) (list* :con h (mapcar #'sub args)))
                 (:global (need (length (second info))) (list* :global h (mapcar #'sub args)))
                 (:prim (need (cdr info)) (list* :prim h (mapcar #'sub args)))
                 (:keyword
                  (let ((k (symbol-name h)))
                    (cond ((string= k "lambda") (need 2)
                           (let ((xs (check-params prog (first args))))
                             (list :lam xs (check-expr prog (second args) (append xs scope)))))
                          ((string= k "call") (when (< n 1) (fail "call needs a function"))
                           (list* :call (mapcar #'sub args)))
                          ((string= k "let") (need 3)
                           (let ((x (check-var prog (first args))))
                             (list :let x (sub (second args)) (check-expr prog (third args) (cons x scope)))))
                          ((string= k "abort") (need 2) (list* :abort (mapcar #'sub args)))
                          ((string= k "match") (when (< n 1) (fail "match needs an expression"))
                           (list* :match (sub (first args))
                                  (mapcar (lambda (c) (check-clause prog c scope)) (rest args))))
                          (t (fail "~A is not allowed here" k)))))
                 (t (fail "~A is not a constructor or function" h))))))))

(defun check-clause (prog c scope)
  (unless (and (consp c) (= (length c) 2)) (fail "bad clause ~S" c))
  (let ((pat (first c)))
    (cond ((eq pat (kc-sym "_")) (list :default (check-expr prog (second c) scope)))
          ((and (consp pat) (eq (car (entry prog (car pat))) :ctor))
           (let ((xs (check-params prog (cdr pat))))
             (unless (= (length xs) (second (entry prog (car pat)))) (fail "bad arity in ~S" pat))
             (list (car pat) xs (check-expr prog (second c) (append xs scope)))))
          (t (fail "bad pattern ~S" pat)))))

(defun declare-name (prog s info)
  (unless (src-symbol-p s) (fail "bad name ~S" s))
  (when (gethash s prog) (fail "~A is declared twice" s))
  (setf (gethash s prog) info))

(defun declare-decl (prog d)
  "Pass 1: enter the names of declaration D."
  (cond ((and (head-is d "data") (>= (length d) 3))
         (declare-name prog (second d) (list :type))
         (dolist (c (cddr d))
           (unless (and (consp c) (every #'src-symbol-p c)) (fail "bad constructor ~S" c))
           (loop for (f . rest) on (cdr c) when (member f rest) do (fail "field ~A twice" f))
           (declare-name prog (car c) (list :ctor (length (cdr c))))))
        ((and (or (head-is d "define") (head-is d "define-memo")) (= (length d) 3) (consp (second d)))
         (declare-name prog (car (second d)) (list :global (cdr (second d)) (third d)
                                                   (head-is d "define-memo"))))
        (t (fail "bad declaration ~S" d))))

(defun kc-load-program (pathnames)
  "Read, desugar and check the KC files PATHNAMES.  Return the program."
  (let ((prog (make-hash-table :test 'eq))
        (decls (append (read-source *builtin-source*) (mapcan #'read-file pathnames))))
    (dolist (k *keywords*) (setf (gethash (kc-sym k) prog) (list :keyword)))
    (dolist (p *prims*) (setf (gethash (kc-sym (car p)) prog) (cons :prim (cdr p))))
    (dolist (d decls) (declare-decl prog d))
    (maphash (lambda (g info)                          ; pass 2: check bodies
               (when (eq (car info) :global)
                 (let ((xs (check-params prog (second info))))
                   (setf (gethash g prog)
                         (list :global xs (check-expr prog (desugar (third info)) xs) (fourth info))))))
             prog)
    prog))

(defun kc-parse-values (prog text)
  "C-11: argument values written as closed constant expressions."
  (labels ((const (node)
             (case (car node)
               (:int (second node))
               (:con (coerce (cons (second node) (mapcar #'const (cddr node))) 'simple-vector))
               (t (fail "an argument must be a constant value")))))
    (mapcar (lambda (form) (const (check-expr prog (desugar form) '()))) (read-source text))))

;;; (d) The CEK machine.
(defstruct (closure (:constructor make-closure (params body env))) params body env)

(defun tag (name) (vector (kc-sym name)))
(defun kc-bool (b) (hc (tag (if b "True" "False"))))
(defun kc-list (items)
  (let ((acc (tag "Nil")))
    (dolist (x (reverse items) acc) (setf acc (vector (kc-sym "Cons") x acc)))))
(defun out-of-fuel () (list :abort (tag "OutOfFuel") 0))
(defun machine (prog ctl env fuel)
  "Evaluate core expression CTL in ENV with FUEL.  Return (:value v) or (:abort t p)."
  (let ((mode :eval) (val nil) (stack '()))
    (loop
      (case mode
        (:eval
         (case (car ctl)
           (:int (setf val (second ctl) mode :return))
           (:var (setf val (cdr (assoc (second ctl) env)) mode :return))
           (:lam (setf val (make-closure (second ctl) (third ctl) env) mode :return))
           (:let (push (list :let (second ctl) (fourth ctl) env) stack) (setf ctl (third ctl)))
           (:match (push (list :match (cddr ctl) env) stack) (setf ctl (second ctl)))
           (t (push (list :args ctl '() (if (member (car ctl) '(:con :global :prim)) (cddr ctl) (cdr ctl)) env)
                    stack)
              (setf mode :next))))
        (:next
         (let ((fr (car stack)))
           (if (fourth fr)
               (setf (car stack) (list :args (second fr) (third fr) (rest (fourth fr)) (fifth fr))
                     ctl (first (fourth fr)) env (fifth fr) mode :eval)
               (let ((node (second fr)) (vals (reverse (third fr))))
                 (pop stack)
                 (case (car node)
                   (:con (setf val (hc (coerce (cons (second node) vals) 'simple-vector)) mode :return))
                   (:prim (let ((r (apply-prim (second node) vals)))
                            (if (eq (car r) :abort) (return r) (setf val (second r) mode :return))))
                   (:abort (return (list :abort (first vals) (second vals))))
                   (:global (when (<= fuel 0) (return (out-of-fuel)))
                            (decf fuel)
                            (let ((def (gethash (second node) prog)))
                              (multiple-value-bind (hit h)
                                  (if (fourth def) (memo-find (second node) vals) (values nil nil))
                                (cond (hit (setf val (cddr hit) mode :return))          ; S-2 hit
                                      (t (when h (push (list :memo (second node) vals h) stack))
                                         (setf env (pairlis (second def) vals) ctl (third def)
                                               mode :eval))))))
                   (:call (let ((f (car vals)) (xs (cdr vals)))
                            (unless (and (closure-p f) (= (length (closure-params f)) (length xs)))
                              (return (list :abort (tag "TypeError") f)))
                            (when (<= fuel 0) (return (out-of-fuel)))
                            (decf fuel)
                            (setf env (pairlis (closure-params f) xs (closure-env f))
                                  ctl (closure-body f) mode :eval))))))))
        (:return
         (if (null stack)
             (return (list :value val))
             (let ((fr (car stack)))
               (case (car fr)
                 (:args (setf (car stack) (list :args (second fr) (cons val (third fr)) (fourth fr) (fifth fr))
                              mode :next))
                 (:let (pop stack) (setf env (acons (second fr) val (fourth fr)) ctl (third fr) mode :eval))
                 (:memo (pop stack) (memo-store (second fr) (third fr) (fourth fr) val))
                 (:match
                  (pop stack)
                  (let ((c (find-if (lambda (c) (or (eq (car c) :default)
                                                    (and (simple-vector-p val) (eq (svref val 0) (car c)))))
                                    (second fr))))
                    (cond ((null c) (return (list :abort (tag "MatchFailure") val)))
                          ((eq (car c) :default) (setf env (third fr) ctl (second c) mode :eval))
                          (t (setf env (pairlis (second c) (cdr (coerce val 'list)) (third fr))
                                   ctl (third c) mode :eval)))))))))))))

(defun kc-run (prog name args &key (fuel *default-fuel*))
  "Call global function NAME (a string) on ARGS.  The entry call is a GLOBAL step (C-9)."
  (let ((def (entry prog (find-symbol name *src*))))
    (unless (and (eq (car def) :global) (= (length (second def)) (length args)))
      (fail "bad entry call ~A/~D" name (length args)))
    (memo-clear)
    (if (<= fuel 0)
        (out-of-fuel)
        (machine prog (third def) (pairlis (second def) (mapcar #'hc-value args)) (1- fuel)))))

;;; (e) Primitives (§3, C-7, C-8).  EQUAL and the closure scan use an
;;; explicit work list (C-12).  The closure scan reads INFO (S-1); EQUAL
;;; skips a pair of EQ values, which are equal because neither contains a
;;; closure (the scan comes first, C-8).
(defun has-closure (v) (and (not (integerp v)) (second (info v))))

(defun kc-equal (a b)
  "Structural equality of closure-free values.  S-1: a pair of EQ values is
equal; a pair with different structural hashes is not; a pair already
compared in this call is not compared again (so a shared value is walked
once per pair)."
  (let ((todo (list (cons a b))) (seen nil))
    (loop (when (null todo) (return t))
          (let* ((p (pop todo)) (x (car p)) (y (cdr p)))
            (cond ((eq x y))
                  ((integerp x) (unless (eql x y) (return nil)))
                  ((not (and (simple-vector-p y) (= (length x) (length y)) (eq (svref x 0) (svref y 0))
                             (= (code x) (code y))))
                   (return nil))
                  ((and seen (member y (gethash x seen) :test #'eq)))
                  (t (push y (gethash x (or seen (setf seen (make-hash-table :test 'eq)))))
                     (loop for i from 1 below (length x) do (push (cons (svref x i) (svref y i)) todo))))))))

(defun apply-prim (p vals)
  (let ((k (symbol-name p)) (a (first vals)) (b (second vals)))
    (flet ((ok (v) (list :value v)))
      (cond ((string= k "int?") (ok (kc-bool (integerp a))))
            ((string= k "equal") (if (or (has-closure a) (has-closure b))
                                     (list :abort (tag "TypeError") (kc-list vals))
                                     (ok (kc-bool (kc-equal a b)))))
            ((not (and (integerp a) (integerp b))) (list :abort (tag "TypeError") (kc-list vals)))
            ((string= k "+") (ok (+ a b)))
            ((string= k "-") (ok (- a b)))
            ((string= k "*") (ok (* a b)))
            ((string= k "<") (ok (kc-bool (< a b))))
            ((string= k "=") (ok (kc-bool (= a b))))
            ((zerop b) (list :abort (tag "TypeError") (kc-list vals)))
            ((string= k "div") (ok (values (floor a b))))
            (t (ok (mod a b)))))))

;;; (f) Canonical printer (§11), with an explicit work list (C-12).
(defun kc-print-value (v stream)
  (let ((todo (list v)))
    (loop (when (null todo) (return))
          (let ((x (pop todo)))
            (cond ((stringp x) (write-string x stream))
                  ((integerp x) (format stream "~D" x))
                  ((closure-p x) (format stream "#<closure ~D>" (length (closure-params x))))
                  (t (write-string "(" stream)
                     (write-string (symbol-name (svref x 0)) stream)
                     (push ")" todo)
                     (loop for i from (1- (length x)) downto 1 do (push (svref x i) todo) (push " " todo))))))))

(defun kc-result-string (r)
  (with-output-to-string (s)
    (case (car r)
      (:value (write-string "(value " s) (kc-print-value (second r) s))
      (:abort (write-string "(abort " s) (kc-print-value (second r) s)
       (write-string " " s) (kc-print-value (third r) s))
      (t (write-string "(static-error" s)))
    (write-string ")" s)))

(defun kc-run-text (pathnames name args-text &key (fuel *default-fuel*) (load #'kc-load-program)
                                                (run #'kc-run) (table #'identity))
  "Top-level boundary: load, parse arguments, check the entry call, run.
Return the §11 result string (without newline).  LOAD, RUN and TABLE select
a strategy; TABLE maps its program object to the checked program."
  (let ((setup (handler-case
                   (let* ((prog (funcall load pathnames))
                          (args (kc-parse-values (funcall table prog) args-text)))
                     (funcall run prog name args :fuel 0)     ; checks the entry call only
                     (list prog args))
                 (error (c) (format *error-output* "~A~%" c) nil))))
    (kc-result-string (if setup
                          (funcall run (first setup) name (second setup) :fuel fuel)
                          (list :static-error)))))
;;; (g) Strategies (§7, ADR-016; this part is the whole of them).
;;; S-1 Hash-consing.  INFO of a node (or closure) is (hash closure-p size):
;;;     a structural hash, whether a closure occurs in it, and its tree size
;;;     (constructed nodes, at most 1000), computed once,
;;;     bottom up, with a work list (C-12).  HC returns the node in *HC* with
;;;     the same hash, constructor and EQL fields, else it enters the new
;;;     node.  *HC* keeps one node per hash: a collision only leaves a second
;;;     copy.  Both tables are emptied when *INFO* reaches *INFO-LIMIT*
;;;     entries (memory bound); the hash is structural, so *MEMO* stays
;;;     valid.  HC-VALUE gives an argument value canonical nodes; it does
;;;     not descend into a node that is already canonical.
;;; S-2 define-memo.  For a call of a memo function whose arguments contain
;;;     no closure and one of which has a tree size of at least
;;;     *MEMO-MIN-SIZE* (smaller calls cost less than the lookup), *MEMO*
;;;     maps the complete argument tuple (compared with
;;;     KC-EQUAL, so the key is structural) to the value.  A hit costs the
;;;     GLOBAL fuel unit and skips the body; a miss stores the value when the
;;;     body returns.  An abort is never stored.  *MEMO* lives for one run,
;;;     and it is emptied when it holds *MEMO-LIMIT* entries (memory bound).
(defun mix (h x) (sxhash (cons h x)))
(defun code (x) (if (integerp x) (sxhash x) (car (info x))))

(defun info (x)
  (or (gethash x *info*)
      (let ((todo (list x)))
        (when (>= (hash-table-count *info*) *info-limit*) (clrhash *info*) (clrhash *hc*))
        (loop while todo
              do (let* ((y (car todo))
                        (new (and (simple-vector-p y)
                                  (loop for i from 1 below (length y) for f = (svref y i)
                                        unless (or (integerp f) (gethash f *info*)) collect f))))
                   (if new
                       (setf todo (append new todo))
                       (setf (gethash (pop todo) *info*)
                             (if (closure-p y)
                                 (list 7 t 1)
                                 (let ((h (sxhash (svref y 0))) (c nil) (n 1))
                                   (loop for i from 1 below (length y) for f = (svref y i)
                                         do (setf h (mix h (code f)))
                                            (unless (integerp f)
                                              (setf c (or c (second (info f)))
                                                    n (min 1000 (+ n (third (info f)))))))
                                   (list h c n)))))))
        (gethash x *info*))))

(defun hc (v)
  (let* ((h (code v)) (old (gethash h *hc*)))
    (if (and old (= (length old) (length v)) (every #'eql old v)) old (setf (gethash h *hc*) v))))

(defun hc-value (v)
  (let ((done (make-hash-table :test 'eq)) (todo (list v)))
    (loop while todo
          do (let ((y (car todo)))
               (cond ((or (not (simple-vector-p y)) (gethash y done)) (pop todo))
                     ((eq (gethash (code y) *hc*) y) (setf (gethash (pop todo) done) y))
                     (t (let ((new (loop for i from 1 below (length y) for f = (svref y i)
                                         when (and (simple-vector-p f) (not (gethash f done))) collect f)))
                          (if new
                              (setf todo (append new todo))
                              (setf (gethash (pop todo) done)
                                    (hc (map 'simple-vector (lambda (f) (if (simple-vector-p f) (gethash f done) f))
                                             y)))))))))
    (if (simple-vector-p v) (gethash v done) v)))

(defun memo-clear () (clrhash *memo*) (setf *memo-count* 0))
(defun memo-store (g vals h val)
  (when (>= *memo-count* *memo-limit*) (memo-clear))
  (incf *memo-count*)
  (push (list* g vals val) (gethash h *memo*)))

(defun memo-find (g vals)
  "The entry (g vals . value) of a memo call, or NIL; second value: its hash
\(NIL if an argument contains a closure: no memo)."
  (let ((h (sxhash g)) (n 0))
    (dolist (v vals)
      (if (integerp v)
          (setf h (mix h (sxhash v)))
          (let ((i (info v)))
            (when (second i) (return-from memo-find nil))
            (setf h (mix h (first i)) n (max n (third i))))))
    (when (< n *memo-min-size*) (return-from memo-find nil))
    (values (dolist (e (gethash h *memo*))
              (when (and (eq (car e) g)
                         (loop for a in (cadr e) for b in vals always (or (eql a b) (kc-equal a b))))
                (return e)))
            h)))
