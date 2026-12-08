;;;; kc/ref/interp.lisp -- the reference interpreter for KC.
;;;;
;;;; It implements doc/design/calculus.md §1-§4 and §10, and prints results
;;;; as §11 says.  Subset of CL: functions, LET, COND, CASE, LOOP, sequence
;;;; functions, hash tables, one DEFSTRUCT; no macros of its own, no CLOS.  The
;;;; static phases call ERROR; only KC-RUN-TEXT (the top-level boundary) catches it.
;;;; Parts: (a) reader, C-1   (b) desugaring, §2   (c) static check, §2 and §10
;;;;        (d) CEK machine, §4 and C-9   (e) primitives, §3   (f) printer, §11
;;;;        (g) strategies, ADR-016 and C-13   (i) JSON step, C-14 (A-JSON)
;;;; Size (§7: at most 460 lines without part i; 50 lines between the marker
;;;; lines of part g, 90 of part i): this file has 527 lines; part (g) has 50 lines; part (i) has 88 lines.
;;;; Values: integer -> Lisp integer; <C v1..vk> -> simple vector #(C v1..vk);
;;;; closure <lambda xs. e, rho> -> struct CLOSURE (params body env).
;;;; Environments are association lists (§7).
;;;;
;;;; Correspondence (§7).  The machine has a control (an expression to eval,
;;;; or a value to return), an environment rho and a stack of frames:
;;;;   VAR    eval x               -> return rho(x)
;;;;   INT    eval n               -> return n
;;;;   LAM    eval (lambda xs e)   -> return CLOSURE(xs, e, rho)
;;;;   CON, PRIM, GLOBAL, CALL, ABORT
;;;;          eval (h e1..ek)      -> push ARGS(h, done=(), todo=e1..ek, rho); NEXT
;;;;          NEXT, todo = e:rest  -> set todo to rest; eval e in the rho of the frame
;;;;          return v to ARGS     -> add v to done; NEXT
;;;;          NEXT, todo = ()      -> pop the frame; conclude the rule:
;;;;            CON    return #(C v1..vk)
;;;;            PRIM   return prim(v1..vk), or abort (§3, C-7)
;;;;            ABORT  abort(v1, v2)
;;;;            GLOBAL charge fuel (C-9); eval body in [xi -> vi]
;;;;            CALL   v0 not a closure of arity k: abort(TypeError, v0) (CALLERR);
;;;;                   else charge fuel (C-9); eval body in rho'[xi -> vi]
;;;;   LET    eval (let x e1 e2)   -> push LET(x, e2, rho); eval e1
;;;;          return v to LET      -> pop; eval e2 in rho[x -> v]
;;;;   MATCH  eval (match e cl..)  -> push MATCH(cl.., rho); eval e
;;;;          return v to MATCH    -> pop; eval the body of the first matching clause
;;;;                                  in rho[bindings]; none: abort(MatchFailure, v)
;;;;   An abort discards every frame (the implicit abort companion of each rule).
;;;;   A value returned to the empty stack is the final result.
;;;;
;;;; Strategies (part g; invisible, because KC values have no identity and KC
;;;; functions are pure).  S-1 hash-consing: HC replaces a new node by the node
;;;; in *HC* with the same structural hash, constructor and EQL fields (one node
;;;; per hash).  INFO of a node is its hash, or LOGNOT of it if the node has a closure; made
;;;; once, bottom up (C-12).  KC-EQUAL skips EQ pairs and rejects different hashes.  S-2 memoisation: a
;;;; define-memo call whose arguments have no closure looks up the complete
;;;; argument tuple (compared with KC-EQUAL) in *MEMO*.  A hit costs the GLOBAL
;;;; fuel unit and skips the body; a miss stores the value of the body, never an
;;;; abort.  *MEMO* lives for one run.  Memory bounds: *MEMO* is emptied at
;;;; *MEMO-LIMIT* entries; *INFO* and *HC* when *INFO* has *INFO-LIMIT* entries.
;;;; The value of a run keeps its INFO in *KEPT*, so a later run that gets it (an
;;;; environment) does not walk it again; HC-VALUE takes a kept node as it is.

(defpackage #:lean4lisp.kc
  (:use #:common-lisp)
  (:export #:kc-load-program #:kc-run #:kc-parse-values #:kc-run-text #:kc-json-lines
           #:kc-read-octets #:kc-print-value #:kc-result-string #:kc-sym #:kc-list #:*default-fuel*))
(in-package #:lean4lisp.kc)

(defvar *src* (or (find-package "LEAN4LISP.KC.SOURCE") (make-package "LEAN4LISP.KC.SOURCE" :use '()))
  "Private package for the symbols of KC source text.")
(defparameter *default-fuel* 10000000000 "C-9 (10^10, ADR-034).")
(defun kc-sym (name) (intern name *src*))
(defun fail (fmt &rest args) (error "KC static error: ~?" fmt args))
(defun src-symbol-p (x) (and x (symbolp x) (eq (symbol-package x) *src*)))

;;; (a) Reader: the token grammar of C-1.  An explicit stack builds the lists.
(defun symbol-char-p (c)
  (or (char<= #\a c #\z) (char<= #\A c #\Z) (char<= #\0 c #\9) (find c "_!?*<>=+-")))

(defun token (tok)
  "An integer or a symbol.  A token that starts like an integer must be one."
  (let ((digits (subseq tok (if (char= (char tok 0) #\-) 1 0))))
    (cond ((and (plusp (length digits)) (every #'digit-char-p digits)) (parse-integer tok))
          ((or (digit-char-p (char tok 0)) (and (> (length tok) 1) (find (char tok 0) "+-")
                                                (digit-char-p (char tok 1))))
           (fail "bad token ~A" tok))
          (t (kc-sym tok)))))

(defun read-source (text)
  "The list of forms in TEXT.  A string literal becomes a Lisp string."
  (let ((i 0) (n (length text)) (stack '()) (top '()))
    (loop while (< i n)
          do (let ((c (char text i)))
               (cond ((find c '(#\Space #\Tab #\Newline #\Return #\Page)) (incf i))
                     ((char= c #\;) (loop while (and (< i n) (char/= (char text i) #\Newline)) do (incf i)))
                     ((char= c #\() (setf stack (cons top stack) top '() i (1+ i)))
                     ((char= c #\)) (unless stack (fail "unbalanced )"))
                      (setf top (cons (nreverse top) (pop stack)) i (1+ i)))
                     ((char= c #\")
                      (let ((chars '()))
                        (loop (incf i)
                              (when (>= i n) (fail "unterminated string"))
                              (when (char= (char text i) #\") (return))
                              (when (char= (char text i) #\\)
                                (incf i)
                                (unless (and (< i n) (find (char text i) "\"\\")) (fail "bad string escape")))
                              (push (char text i) chars))
                        (setf top (cons (coerce (reverse chars) 'string) top) i (1+ i))))
                     ((symbol-char-p c)
                      (let ((j (or (position-if-not #'symbol-char-p text :start i) n)))
                        (setf top (cons (token (subseq text i j)) top) i j)))
                     (t (fail "character ~S is not allowed" c)))))
    (when stack (fail "unbalanced ("))
    (nreverse top)))

(defun read-file (path)
  (with-open-file (in path :external-format :utf-8)
    (let ((text (make-string (file-length in)))) (read-source (subseq text 0 (read-sequence text in))))))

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
                              (t (desugar (mk "if" (first c) (second c) (apply #'mk "cond" (rest args))))))))
                     ((head-is e "list")
                      (reduce (lambda (x acc) (mk "Cons" x acc)) (mapcar #'desugar args)
                              :from-end t :initial-value (mk "Nil")))
                     ((and (head-is e "lambda") (= n 2)) (list (car e) (first args) (desugar (second args))))
                     ((and (head-is e "let") (= n 3))
                      (list (car e) (first args) (desugar (second args)) (desugar (third args))))
                     ((and (head-is e "match") (>= n 1))     ; a pattern is not desugared
                      (list* (car e) (desugar (first args))
                             (mapcar (lambda (c) (if (and (consp c) (= (length c) 2))
                                                     (list (first c) (desugar (second c)))
                                                     c))
                                     (rest args))))
                     (t (cons (car e) (mapcar #'desugar args)))))))))

;;; (c) Static check (§2, C-3..C-6).  A program is a hash table from symbol
;;; to entry: (:keyword) (:prim . k) (:type) (:ctor k) (:global params body memo-p).
;;; CHECK-EXPR turns a desugared expression into a core node:
;;;   (:int n) (:var x) (:con C e..) (:global g e..) (:prim p e..)
;;;   (:lam xs e) (:call e e..) (:let x e1 e2) (:abort e1 e2)
;;;   (:match e clause..), clause = (C xs e) or (:default e)
(defparameter *builtin-source*
  "(data Bool (False) (True)) (data List (Nil) (Cons head tail))
   (data Fault (TypeError) (MatchFailure) (OutOfFuel))")
(defparameter *prims*
  '(("+" . 2) ("-" . 2) ("*" . 2) ("div" . 2) ("mod" . 2) ("<" . 2) ("=" . 2) ("equal" . 2) ("int?" . 1)))
(defparameter *keywords* '("data" "define" "define-memo" "lambda" "call" "let" "match" "abort"
                           "if" "let*" "and" "or" "cond" "else" "list" "_"))
(defun entry (prog s) (and (symbolp s) (gethash s prog)))

(defun check-params (prog xs)
  "XS, if it is a list of distinct variables (C-4)."
  (unless (listp xs) (fail "bad parameter list ~S" xs))
  (loop for (x . rest) on xs
        do (unless (and (src-symbol-p x) (null (entry prog x))) (fail "~S cannot be a variable" x))
           (when (member x rest) (fail "~A occurs twice" x)))
  xs)

(defun check-expr (prog e scope)
  (cond ((integerp e) (list :int e))
        ((src-symbol-p e) (if (member e scope) (list :var e) (fail "unbound variable ~A" e)))
        ((or (atom e) (not (src-symbol-p (car e)))) (fail "not an expression: ~S" e))
        (t (let* ((h (car e)) (args (cdr e)) (n (length args)) (info (entry prog h)) (k (symbol-name h)))
             (flet ((sub (x) (check-expr prog x scope))
                    (need (m) (unless (= n m) (fail "~A needs ~D arguments" h m))))
               (case (car info)
                 (:ctor (need (second info)) (list* :con h (mapcar #'sub args)))
                 (:global (need (length (second info))) (list* :global h (mapcar #'sub args)))
                 (:prim (need (cdr info)) (list* :prim h (mapcar #'sub args)))
                 (:keyword
                  (cond ((string= k "lambda") (need 2)
                         (let ((xs (check-params prog (first args))))
                           (list :lam xs (check-expr prog (second args) (append xs scope)))))
                        ((string= k "call") (when (< n 1) (fail "call needs a function"))
                         (list* :call (mapcar #'sub args)))
                        ((string= k "let") (need 3)
                         (let ((x (first (check-params prog (list (first args))))))
                           (list :let x (sub (second args)) (check-expr prog (third args) (cons x scope)))))
                        ((string= k "abort") (need 2) (list* :abort (mapcar #'sub args)))
                        ((string= k "match") (when (< n 1) (fail "match needs an expression"))
                         (list* :match (sub (first args))
                                (mapcar (lambda (c) (check-clause prog c scope)) (rest args))))
                        (t (fail "~A is not allowed here" k))))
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

(defun declare-decl (prog d)
  "Pass 1: enter the names of declaration D.  No name is declared twice (C-3)."
  (flet ((declare-name (s info)
           (unless (src-symbol-p s) (fail "bad name ~S" s))
           (when (gethash s prog) (fail "~A is declared twice" s))
           (setf (gethash s prog) info)))
    (cond ((and (head-is d "data") (>= (length d) 3))
           (declare-name (second d) (list :type))
           (dolist (c (cddr d))
             (unless (and (consp c) (every #'src-symbol-p c)) (fail "bad constructor ~S" c))
             (loop for (f . rest) on (cdr c) when (member f rest) do (fail "field ~A twice" f))
             (declare-name (car c) (list :ctor (length (cdr c))))))
          ((and (or (head-is d "define") (head-is d "define-memo")) (= (length d) 3) (consp (second d)))
           (declare-name (car (second d)) (list :global (cdr (second d)) (third d) (head-is d "define-memo"))))
          (t (fail "bad declaration ~S" d)))))

(defun kc-load-program (pathnames)
  "Read, desugar and check the KC files PATHNAMES.  Return the program."
  (let ((prog (make-hash-table :test 'eq)))
    (dolist (k *keywords*) (setf (gethash (kc-sym k) prog) (list :keyword)))
    (dolist (p *prims*) (setf (gethash (kc-sym (car p)) prog) (cons :prim (cdr p))))
    (dolist (d (append (read-source *builtin-source*) (mapcan #'read-file pathnames))) (declare-decl prog d))
    (maphash (lambda (g info)                          ; pass 2: check bodies
               (when (eq (car info) :global)
                 (let ((xs (check-params prog (second info))))
                   (setf (gethash g prog)
                         (list :global xs (check-expr prog (desugar (third info)) xs) (fourth info))))))
             prog)
    prog))

(defun kc-parse-values (prog text)
  "C-11: argument values written as closed constant expressions."
  (labels ((const (node) (case (car node)
                           (:int (second node))
                           (:con (coerce (cons (second node) (mapcar #'const (cddr node))) 'simple-vector))
                           (t (fail "an argument must be a constant value")))))
    (mapcar (lambda (form) (const (check-expr prog (desugar form) '()))) (read-source text))))

;;; (d) The CEK machine.
(defstruct (closure (:constructor make-closure (params body env))) params body env)
(defun tag (name) (vector (kc-sym name)))
(defvar *bools* (list (tag "False") (tag "True")) "The two Bool nodes: KC values have no identity (§1).")
(defun kc-bool (b) (hc (if b (second *bools*) (first *bools*))))
(defun kc-list (items)
  (reduce (lambda (x acc) (vector (kc-sym "Cons") x acc)) items :from-end t :initial-value (tag "Nil")))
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
           (t (let ((todo (if (member (car ctl) '(:con :global :prim)) (cddr ctl) (cdr ctl))))
                (push (list :args ctl '() todo env) stack)
                (setf mode :next)))))
        (:next                                  ; the top frame is ARGS(node, done, todo, env)
         (let* ((fr (car stack)) (node (second fr)) (done (third fr)) (todo (fourth fr)) (fenv (fifth fr)))
           (if todo
               (setf (fourth (car stack)) (rest todo) ctl (first todo) env fenv mode :eval)
               (let ((vals (reverse done)) (h (second node)))
                 (pop stack)
                 (case (car node)
                   (:con (setf val (hc (coerce (cons h vals) 'simple-vector)) mode :return))
                   (:prim (let ((r (apply-prim h vals)))
                            (if (eq (car r) :abort) (return r) (setf val (second r) mode :return))))
                   (:abort (return (list :abort (first vals) (second vals))))
                   (:global (let ((def (gethash h prog)))
                              (if (<= fuel 0) (return (out-of-fuel)) (decf fuel))
                              (multiple-value-bind (hit key) (and (fourth def) (memo-find h vals))
                                (cond (hit (setf val (cddr hit) mode :return))            ; S-2 hit
                                      (t (when key (push (list :memo h vals key) stack))  ; S-2 miss
                                         (setf env (pairlis (second def) vals) ctl (third def) mode :eval))))))
                   (:call (let ((f (car vals)) (xs (cdr vals)))
                            (unless (and (closure-p f) (= (length (closure-params f)) (length xs)))
                              (return (list :abort (tag "TypeError") f)))                 ; CALLERR
                            (if (<= fuel 0) (return (out-of-fuel)) (decf fuel))
                            (setf env (pairlis (closure-params f) xs (closure-env f))
                                  ctl (closure-body f) mode :eval))))))))
        (:return
         (let ((fr (car stack)))
           (case (car fr)
             ((nil) (return (list :value val)))
             (:args (push val (third fr)) (setf mode :next))
             (:let (pop stack) (setf env (acons (second fr) val (fourth fr)) ctl (third fr) mode :eval))
             (:memo (pop stack) (memo-store (second fr) (third fr) (fourth fr) val))
             (:match
              (pop stack)
              (let ((c (loop for c in (second fr)
                             when (or (eq (car c) :default) (and (simple-vector-p val) (eq (svref val 0) (car c)))) return c)))
                (cond ((null c) (return (list :abort (tag "MatchFailure") val)))
                      ((eq (car c) :default) (setf env (third fr) ctl (second c) mode :eval))
                      (t (setf env (pairlis (second c) (cdr (coerce val 'list)) (third fr))
                               ctl (third c) mode :eval))))))))))))

(defun kc-run (prog name args &key (fuel *default-fuel*))
  "Call global function NAME (a string) on ARGS.  The entry call is a GLOBAL step (C-9)."
  (let ((def (entry prog (find-symbol name *src*))))
    (unless (and (eq (car def) :global) (= (length (second def)) (length args)))
      (fail "bad entry call ~A/~D" name (length args)))
    (memo-clear)
    (if (<= fuel 0)
        (out-of-fuel)
        (let ((r (machine prog (third def) (pairlis (second def) (mapcar #'hc-value args)) (1- fuel))))
          (when (eq (car r) :value) (keep (second r)))      ; S-1: the driver may pass it to a later run
          r))))

;;; (e) Primitives (§3, C-7, C-8).  EQUAL and the closure scan use an
;;; explicit work list (C-12).  The closure scan comes first (C-8), so a
;;; pair of EQ values has no closure and is equal.
(defun kc-equal (a b)
  "Structural equality of closure-free values.  A pair is compared once per call."
  (let ((todo (list (cons a b))) (seen nil))
    (loop while todo
          do (destructuring-bind (x . y) (pop todo)
               (cond ((eql x y))
                     ((or (integerp x) (not (and (simple-vector-p y) (= (length x) (length y))
                                                 (eq (svref x 0) (svref y 0)) (= (code x) (code y)))))
                      (return-from kc-equal nil))
                     ((and seen (member y (gethash x seen) :test #'eq)))
                     (t (push y (gethash x (or seen (setf seen (make-hash-table :test 'eq)))))
                        (loop for i from 1 below (length x) do (push (cons (svref x i) (svref y i)) todo))))))
    t))

(defparameter *int-prims*                     ; the source symbol of each integer primitive
  (mapcar (lambda (e) (cons (kc-sym (car e)) (cdr e)))
          (list (cons "+" #'+) (cons "-" #'-) (cons "*" #'*)
                (cons "div" (lambda (a b) (values (floor a b)))) (cons "mod" #'mod)       ; floor division, remainder
                (cons "<" (lambda (a b) (kc-bool (< a b)))) (cons "=" (lambda (a b) (kc-bool (= a b)))))))

(defun apply-prim (p vals)
  "(:value v); or if V is NIL (no KC value is NIL), the TypeError abort of C-7."
  (let* ((k (symbol-name p)) (a (first vals)) (b (second vals)) (f (cdr (assoc p *int-prims*)))
         (v (cond (f (and (integerp a) (integerp b) (not (and (zerop b) (member k '("div" "mod") :test #'string=)))
                          (funcall f a b)))
                  ((string= k "int?") (kc-bool (integerp a)))
                  ((string= k "equal") (unless (or (has-closure a) (has-closure b)) (kc-bool (kc-equal a b)))))))
    (if v (list :value v) (list :abort (tag "TypeError") (kc-list vals)))))

;;; (f) Canonical printer (§11), with an explicit work list (C-12).
(defun kc-print-value (v stream)
  (let ((todo (list v)))
    (loop (when (null todo) (return))
          (let ((x (pop todo)))
            (cond ((stringp x) (write-string x stream))
                  ((integerp x) (format stream "~D" x))
                  ((closure-p x) (format stream "#<closure ~D>" (length (closure-params x))))
                  (t (format stream "(~A" (symbol-name (svref x 0)))
                     (push ")" todo)
                     (loop for i from (1- (length x)) downto 1 do (push (svref x i) todo) (push " " todo))))))))

(defun kc-result-string (r)
  "R is (:value v), (:abort t p) or (:static-error).  It prints like a constructed value."
  (let ((node (coerce (cons (kc-sym (string-downcase (car r))) (cdr r)) 'simple-vector)))
    (with-output-to-string (s) (kc-print-value node s))))

(defun kc-run-text (pathnames name args-text &key (fuel *default-fuel*) (load #'kc-load-program)
                                                (run #'kc-run) (table #'identity) json)
  "Top-level boundary: load, parse arguments, check the entry call, run.  Return the §11
result string (no newline).  LOAD, RUN and TABLE (to the checked program) select a path.
JSON, if not NIL, is a file path: its line values (C-14) are one more, last argument."
  (let ((setup (handler-case (let* ((prog (funcall load pathnames))
                                    (args (append (kc-parse-values (funcall table prog) args-text)
                                                  (and json (list (kc-json-lines (kc-read-octets json)))))))
                               (funcall run prog name args :fuel 0)     ; checks the entry call only
                               (list prog args))
                 (error (c) (format *error-output* "~A~%" c) nil))))
    (kc-result-string (if setup (funcall run (first setup) name (second setup) :fuel fuel) '(:static-error)))))


;;; ---- (g) Strategies S-1 and S-2 (documented in the header): start ----
(defvar *info* (make-hash-table :test 'eq) "S-1: node or closure -> hash, or (lognot hash) if it has a closure.")
(defvar *kept* (make-hash-table :test 'eq) "S-1: INFO of the nodes of the run values; never emptied.")
(defvar *hc* (make-hash-table :test 'eql) "S-1: hash -> canonical node.")
(defvar *memo* (make-hash-table :test 'eql) "S-2: hash -> list of (g args . value).")
(defvar *memo-count* 0 "S-2: the number of entries in *MEMO*.")
(defparameter *info-limit* 2000000)
(defparameter *memo-limit* 2000000)
(defun mix (h x) (sxhash (cons h x)))
(defun code (x) (if (or (integerp x) (symbolp x)) (sxhash x) (info x)))
(defun parts (y) (if (simple-vector-p y) (loop for i from 1 below (length y) unless (integerp (svref y i)) collect (svref y i)) '()))
(defun has-closure (v) (and (not (integerp v)) (minusp (info v))))
(defun post-order (x donep visit)
  "Call VISIT on X and on each part below it, parts first, but not on what is DONEP (C-12)."
  (loop with todo = (if (funcall donep x) '() (list x)) while todo
        do (let ((new (remove-if donep (parts (car todo)))))
             (if new (setf todo (append new todo)) (funcall visit (pop todo))))))
(defun known (x) (or (gethash x *info*) (gethash x *kept*)))
(defun info (x)
  (or (known x)
      (progn (when (>= (hash-table-count *info*) *info-limit*) (clrhash *info*) (clrhash *hc*))
             (post-order x #'known (lambda (y) (setf (gethash y *info*) (if (closure-p y) (lognot 7) (fields-info y)))))
             (gethash x *info*))))
(defun fields-info (y)                 ; the code of an integer or a symbol is not negative
  (loop with h = 0 with c = nil for f across y do (let ((k (code f))) (setf h (mix h k) c (or c (minusp k))))
        finally (return (if c (lognot h) h))))
(defun keep (v)
  "Enter each node of V, the value of a run, in *KEPT*; a value that a later run gets is not walked again."
  (post-order v (lambda (f) (or (integerp f) (gethash f *kept*))) (lambda (y) (setf (gethash y *kept*) (info y)))))
(defun hc (v)
  (let* ((h (code v)) (old (gethash h *hc*)))
    (if (and old (= (length old) (length v)) (loop for a across old for b across v always (eql a b)))
        old (setf (gethash h *hc*) v))))
(defun hc-value (v)
  "V with canonical nodes.  It does not descend into a node that is canonical or kept."
  (let ((done (make-hash-table :test 'eq)))
    (flet ((done (f) (cond ((or (not (simple-vector-p f)) (gethash f *kept*)) f)
                           ((gethash f done))
                           ((eq (gethash (code f) *hc*) f) (setf (gethash f done) f)))))
      (post-order v #'done (lambda (y) (setf (gethash y done) (hc (map 'simple-vector #'done y)))))
      (done v))))
(defun memo-clear () (clrhash *memo*) (setf *memo-count* 0))
(defun memo-store (g vals h val)
  (when (>= *memo-count* *memo-limit*) (memo-clear))
  (setf *memo-count* (1+ *memo-count*) (gethash h *memo*) (cons (list* g vals val) (gethash h *memo*))))
(defun memo-find (g vals)
  "The entry (g vals . value) of a memo call, or NIL; second value: its hash (NIL: no memo)."
  (unless (loop for v in vals thereis (has-closure v))
    (let ((h (reduce #'mix vals :key #'code :initial-value (sxhash g))))
      (values (loop for e in (gethash h *memo*) when (and (eq (car e) g) (every #'kc-equal (cadr e) vals)) return e)
              h))))
;;; ---- (g) Strategies S-1 and S-2: end ----
;;; ---- (i) JSON step, C-14 (calculus.md §9 item 6a, assumption A-JSON): start ----
(defun mk (name &rest fields) (coerce (cons (kc-sym name) fields) 'simple-vector))
(defun kc-read-octets (path)
  (with-open-file (in path :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length in) :element-type '(unsigned-byte 8)))) (subseq v 0 (read-sequence v in)))))
(defun kc-json-lines (octets)
  "The KC list of the line values of OCTETS: split at each byte 10; no last empty line."
  (let ((lines '()) (start 0) (n (length octets)))
    (loop while (< start n)
          do (let ((end (or (position 10 octets :start start) n)))
               (push (json-line (utf8-decode octets start end)) lines)
               (setf start (1+ end))))
    (kc-list (nreverse lines))))
(defun utf8-decode (octets start end)
  "The code points of OCTETS[START, END) as a vector, or NIL if they are not strict UTF-8."
  (let ((out '()) (i start))
    (loop while (< i end)
          do (let* ((b (aref octets i))
                    (k (cond ((< b #x80) 0) ((<= #xC2 b #xDF) 1) ((<= #xE0 b #xEF) 2) ((<= #xF0 b #xF4) 3)
                             (t (return-from utf8-decode nil))))
                    (c (logand b (ash #x7F (if (= k 0) 0 (- -1 k))))))
               (loop for j from 1 to k
                     do (unless (and (< (+ i j) end) (= (logand (aref octets (+ i j)) #xC0) #x80))
                          (return-from utf8-decode nil))
                        (setf c (+ (* c 64) (logand (aref octets (+ i j)) #x3F))))
               (when (or (< c (nth k '(0 #x80 #x800 #x10000))) (> c #x10FFFF) (<= #xD800 c #xDFFF))
                 (return-from utf8-decode nil))
               (push c out)
               (incf i (1+ k))))
    (coerce (nreverse out) 'simple-vector)))
(defun json-line (s)
  "The KC value of the JSON text S (code points, or NIL), or (JBad).  Depth is at most 512."
  (let ((i 0) (n (length s)))
    (labels ((bad () (return-from json-line (mk "JBad")))
             (peek () (if (< i n) (svref s i) -1))
             (next () (if (< i n) (prog1 (svref s i) (incf i)) (bad)))
             (expect (c) (unless (eql (next) c) (bad)))
             (ws () (loop while (member (peek) '(32 9 10 13)) do (incf i)))
             (word (w v) (loop for c across w do (expect (char-code c))) (mk v))
             (hex4 () (let ((v 0))
                        (dotimes (k 4 v)
                          (let ((c (next)))
                            (setf v (+ (* 16 v) (cond ((<= 48 c 57) (- c 48)) ((<= 97 c 102) (- c 87))
                                                      ((<= 65 c 70) (- c 55)) (t (bad)))))))))
             (escape-u () (let ((hi (hex4)))
                            (cond ((<= #xDC00 hi #xDFFF) (bad))
                                  ((not (<= #xD800 hi #xDBFF)) hi)
                                  (t (expect 92) (expect 117)
                                     (let ((lo (hex4)))
                                       (if (<= #xDC00 lo #xDFFF) (+ #x10000 (* (- hi #xD800) 1024) (- lo #xDC00)) (bad)))))))
             (str () (expect 34)
               (let ((out '()))
                 (loop (let ((c (next)))
                         (cond ((= c 34) (return (kc-list (nreverse out))))
                               ((< c 32) (bad))
                               ((/= c 92) (push c out))
                               (t (let* ((e (next)) (k (position e '(34 92 47 98 102 110 114 116))))
                                    (push (cond (k (nth k '(34 92 47 8 12 10 13 9))) ((= e 117) (escape-u)) (t (bad)))
                                          out))))))))
             (num () (let ((neg (eql (peek) 45)) (v 0))
                       (when neg (incf i))
                       (cond ((eql (peek) 48) (incf i))
                             ((<= 49 (peek) 57) (loop while (<= 48 (peek) 57) do (setf v (+ (* 10 v) (- (next) 48)))))
                             (t (bad)))
                       (mk "JInt" (if neg (- v) v))))
             (items (close depth item)
               (incf i) (ws)
               (let ((out '()))
                 (unless (eql (peek) close)
                   (loop (push (funcall item depth) out) (if (eql (peek) 44) (incf i) (return))))
                 (expect close)
                 (kc-list (nreverse out))))
             (field (depth) (ws) (unless (eql (peek) 34) (bad))
               (let ((k (str))) (ws) (expect 58) (mk "JField" k (value depth))))
             (value (depth)
               (when (> depth 512) (bad))
               (ws)
               (prog1 (let ((c (peek)))
                        (cond ((= c 123) (mk "JObj" (items 125 (1+ depth) #'field)))
                              ((= c 91) (mk "JArr" (items 93 (1+ depth) #'value)))
                              ((= c 34) (mk "JStr" (str)))
                              ((= c 116) (word "true" "JTrue"))
                              ((= c 102) (word "false" "JFalse"))
                              ((= c 110) (word "null" "JNull"))
                              ((or (= c 45) (<= 48 c 57)) (num))
                              (t (bad))))
                 (ws))))
      (unless s (bad))
      (let ((v (value 0))) (if (< i n) (bad) v)))))
;;; ---- (i) JSON step: end ----
