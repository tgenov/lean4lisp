;;;; kc/compile.lisp -- the accelerated path: KC to Common Lisp, then SBCL.
;;;;
;;;; This file is NOT trusted (doc/design/calculus.md §8, §9).  It only finds
;;;; answers quickly.  The differential tests (kc/test/) compare it with the
;;;; two reference interpreters.
;;;;
;;;; It uses the front end of kc/ref/interp.lisp (reader, desugaring, static
;;;; check) and the same value representation, so the same printer and the
;;;; same EQUAL serve both Lisp paths.  It translates each checked core node
;;;; compositionally, one rule per form ([[e]] is the translation of e):
;;;;
;;;;   [[n]]                    = n
;;;;   [[x]]                    = x                (a CL lexical variable)
;;;;   [[(C e1..ek)]]           = (hc (vector 'C [[e1]] .. [[ek]])), or the quoted
;;;;                              canonical value if every ei is constant
;;;;   [[(g e1..ek)]]           = (G [[e1]] .. [[ek]])   G = the global function of g;
;;;;                              G starts with (TICK): the GLOBAL fuel step
;;;;   [[(p e1..ek)]]           = (P [[e1]] .. [[ek]])   P = native primitive with the
;;;;                              type checks of §3; a failure throws the abort
;;;;   [[(lambda (xs) e)]]      = (make-cfn :params 'xs :fn (lambda (xs) (TICK) [[e]]))
;;;;   [[(call f e1..ek)]]      = (kc-call [[f]] (list [[e1]] .. [[ek]]))
;;;;                              kc-call does the CALLERR test; the CALL fuel
;;;;                              step is the TICK in the lambda body
;;;;   [[(let x e1 e2)]]        = (let ((x [[e1]])) [[e2]])
;;;;   [[(match e cl..)]]       = (let ((v [[e]])) (cond [[cl]].. (t (abort MatchFailure v))))
;;;;     [[((C x1..xk) b)]]     = ((and (simple-vector-p v) (eq (svref v 0) 'C))
;;;;                               (let ((x1 (svref v 1)) .. (xk (svref v k))) [[b]]))
;;;;     [[(_ b)]]              = (t [[b]])
;;;;   [[(abort e1 e2)]]        = (kc-abort [[e1]] [[e2]])
;;;;
;;;; CL evaluates function arguments and LET initforms left to right, as §4
;;;; requires.  An abort is a THROW to the tag KC-ABORT.  Only the run
;;;; boundary (KC-COMPILED-RUN) has the CATCH; it returns the same result list
;;;; as the reference interpreter.  Fuel: TICK counts GLOBAL and CALL steps
;;;; exactly as C-9 says, so OutOfFuel results are comparable.
;;;; Compilation policy: (safety 1) at least, never (safety 0).
;;;; Strategies (ADR-016): the same as kc/ref/interp.lisp part (g), with its
;;;; functions HC, HC-VALUE and MEMO-FIND.  A define-memo function g becomes
;;;;   (G xs) = (TICK), then on a hit the stored value, else [[body]], stored.

(in-package #:lean4lisp.kc)

(export '(kc-compile-program kc-compiled-run kc-compiled-run-text kc-call-with-large-stack))

(defstruct (cfn (:include closure)) fn)
(defstruct (cprog (:constructor make-cprog (table fns))) table fns)

(defvar *fuel* 0)
(defvar +true+ (hc (tag "True")))
(defvar +false+ (hc (tag "False")))

(defun kc-abort (tg payload) (throw 'kc-abort (list :abort tg payload)))
(defun tick () (if (<= *fuel* 0) (throw 'kc-abort (out-of-fuel)) (decf *fuel*)))
(defun type-abort (&rest vals) (kc-abort (tag "TypeError") (kc-list vals)))
(defun kc-call (f args)
  (if (and (cfn-p f) (= (length (closure-params f)) (length args)))
      (apply (cfn-fn f) args)
      (kc-abort (tag "TypeError") f)))

(defun p+ (a b) (if (and (integerp a) (integerp b)) (+ a b) (type-abort a b)))
(defun p- (a b) (if (and (integerp a) (integerp b)) (- a b) (type-abort a b)))
(defun p* (a b) (if (and (integerp a) (integerp b)) (* a b) (type-abort a b)))
(defun p< (a b) (if (and (integerp a) (integerp b)) (if (< a b) +true+ +false+) (type-abort a b)))
(defun p= (a b) (if (and (integerp a) (integerp b)) (if (= a b) +true+ +false+) (type-abort a b)))
(defun pdiv (a b) (if (and (integerp a) (integerp b) (/= b 0)) (values (floor a b)) (type-abort a b)))
(defun pmod (a b) (if (and (integerp a) (integerp b) (/= b 0)) (mod a b) (type-abort a b)))
(defun pint? (a) (if (integerp a) +true+ +false+))
(defun pequal (a b)
  (if (or (has-closure a) (has-closure b)) (type-abort a b) (if (kc-equal a b) +true+ +false+)))

(defparameter *native-prims*
  '(("+" . p+) ("-" . p-) ("*" . p*) ("<" . p<) ("=" . p=) ("div" . pdiv) ("mod" . pmod)
    ("int?" . pint?) ("equal" . pequal)))

(defun constant-node-p (node)
  (or (eq (car node) :int) (and (eq (car node) :con) (every #'constant-node-p (cddr node)))))

(defun constant-node-value (node)
  (if (eq (car node) :int)
      (second node)
      (coerce (cons (second node) (mapcar #'constant-node-value (cddr node))) 'simple-vector)))

(defun translate (node fnames)
  "The CL form for core NODE.  FNAMES maps a global symbol to the symbol of its compiled function."
  (flet ((tr (x) (translate x fnames)))
    (let ((args (cddr node)))
      (case (car node)
        (:int (second node))
        (:var (second node))
        (:con (if (constant-node-p node)       ; a constant value: KC values have no identity
                  `',(hc-value (constant-node-value node))
                  `(hc (vector ',(second node) ,@(mapcar #'tr args)))))
        (:global `(,(cdr (assoc (second node) fnames)) ,@(mapcar #'tr args)))
        (:prim `(,(cdr (assoc (symbol-name (second node)) *native-prims* :test #'string=))
                 ,@(mapcar #'tr args)))
        (:lam `(make-cfn :params ',(second node)
                         :fn (lambda ,(second node) (declare (ignorable ,@(second node)))
                               (tick) ,(tr (third node)))))
        (:call `(kc-call ,(tr (second node)) (list ,@(mapcar #'tr args))))
        (:let `(let ((,(second node) ,(tr (third node))))
                 (declare (ignorable ,(second node)))
                 ,(tr (fourth node))))
        (:abort `(kc-abort ,(tr (second node)) ,(tr (third node))))
        (:match
         (let ((v (gensym "V")))
           `(let ((,v ,(tr (second node))))
              (cond ,@(mapcar (lambda (c)
                                (if (eq (car c) :default)
                                    `(t ,(tr (second c)))
                                    `((and (simple-vector-p ,v) (eq (svref ,v 0) ',(first c)))
                                      (let ,(loop for x in (second c) for i from 1 collect `(,x (svref ,v ,i)))
                                        (declare (ignorable ,@(second c)))
                                        ,(tr (third c))))))
                              (cddr node))
                    (t (kc-abort (tag "MatchFailure") ,v))))))))))

(defun kc-compile-program (pathnames)
  "Load and check PATHNAMES with the reference front end, then compile every
global function.  Return a compiled program.
Each global function g is compiled on its own, as the global function of a
fresh uninterned symbol G, so it is its own SBCL component.  SBCL gives every
function of one component the frame size of the largest one; with all KC
globals in one LABELS form every KC call took about 3.9 KB of control stack
(WP-KC-INIT: a KC recursion without end then exhausted the 1 GiB stack, a
fatal error for the whole file, before the fuel ran out).  A call is a full
call through G; SBCL still compiles a call in tail position as a tail call."
  (let* ((table (kc-load-program pathnames)) (globals '()) (fnames '()))
    (maphash (lambda (g info) (when (eq (car info) :global) (push (cons g info) globals))) table)
    (dolist (g globals) (push (cons (car g) (make-symbol (symbol-name (car g)))) fnames))
    (let ((fns (make-hash-table :test 'equal)))
      (sb-ext:restrict-compiler-policy 'safety 1)
      (loop for (g nil params body memo) in globals
            for fname = (cdr (assoc g fnames))
            for form = `(sb-int:named-lambda ,fname ,params
                          (declare (optimize (safety 1) (speed 1) (debug 0))
                                   (sb-ext:muffle-conditions sb-ext:compiler-note)
                                   (ignorable ,@params))
                          (tick)
                          ,(if memo
                               `(multiple-value-bind (hit h) (memo-find ',g (list ,@params))
                                  (if hit
                                      (cddr hit)
                                      (let ((v ,(translate body fnames)))
                                        (when h (memo-store ',g (list ,@params) h v))
                                        v)))
                               (translate body fnames)))
            do (setf (fdefinition fname)
                     ;; Style warnings: G calls globals not defined yet.
                     (handler-bind ((style-warning #'muffle-warning)) (compile nil form)))
               (setf (gethash (symbol-name g) fns) (fdefinition fname)))
      (make-cprog table fns))))

(defun kc-compiled-run (cprog name args &key (fuel *default-fuel*))
  "Call global function NAME on ARGS.  Same result format as KC-RUN."
  (let ((def (entry (cprog-table cprog) (find-symbol name *src*))))
    (unless (and (eq (car def) :global) (= (length (second def)) (length args)))
      (fail "bad entry call ~A/~D" name (length args)))
    (memo-clear)
    (let ((*fuel* fuel) (args (mapcar #'hc-value args)))
      (catch 'kc-abort (list :value (apply (gethash name (cprog-fns cprog)) args))))))

(defun kc-compiled-run-text (pathnames name args-text &key (fuel *default-fuel*) json)
  (kc-run-text pathnames name args-text :fuel fuel :load #'kc-compile-program
               :run #'kc-compiled-run :table #'cprog-table :json json))

(defun kc-call-with-large-stack (fn &optional (bytes (* 1024 1024 1024)))
  "Call FN in a new thread with a control stack of BYTES.  Compiled KC code
uses the host stack, so deep KC recursion needs it."
  (setf (sb-alien:extern-alien "thread_control_stack_size" sb-alien:unsigned-long) bytes)
  (sb-thread:join-thread (sb-thread:make-thread fn :name "kc compiled")))
