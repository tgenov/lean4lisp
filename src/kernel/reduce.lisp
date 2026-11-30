;;;; reduce.lisp -- weak-head reduction.
;;;;
;;;; Reduction relation (SPECIFICATION.md §5):
;;;;   beta        (λx:A. b) a            ~>  b[a/x]
;;;;   zeta        let x:A := v; b        ~>  b[v/x]
;;;;   zeta-fvar   x  (a local with value v) ~> v
;;;;   delta       c.{ls}                 ~>  value(c)[ls/params]   (definitions only)
;;;; WHNF-CORE applies beta and zeta at the head.  WHNF adds delta.
;;;;
;;;; Termination is not guaranteed in Lean's type theory (Abel-Coquand
;;;; counterexample, SOUNDNESS.md R-T-1).  Every step consumes one unit of
;;;; *FUEL*.  When fuel runs out the kernel signals RESOURCE-EXHAUSTED, which
;;;; gives the verdict UNKNOWN.  It never answers "not equal" because of fuel.

(in-package #:lean4lisp.kernel)

(defconstant +default-fuel+ 10000000)

(defvar *fuel* +default-fuel+
  "Remaining reduction and conversion steps for the current declaration.")

(defvar *env* nil "The environment of the current check.")

(defvar *level-params* '()
  "The universe parameter names of the declaration being checked.")

(defmacro with-fuel ((n) &body body)
  `(let ((*fuel* ,n)) ,@body))

(defvar *defeq-cache* nil
  "NIL, or the conversion cache of the current declaration (defeq.lisp).
WITH-CHECKING-CONTEXT binds a new, empty cache for each check.")

(defmacro with-checking-context ((env level-params &key (fuel '+default-fuel+)) &body body)
  `(let ((*env* ,env) (*level-params* ,level-params) (*fuel* ,fuel)
         (*defeq-cache* (make-hash-table :test 'eq)))
     ,@body))

(defvar *max-depth* 20000
  "Maximum nesting of INFER-TYPE, WHNF-CORE and DEFEQ-P calls.  Exceeding it
signals RESOURCE-EXHAUSTED (verdict UNKNOWN) before the Lisp control stack
can overflow (SOUNDNESS.md R-RES-1).")

(defvar *depth* 0)

(defmacro with-depth (&body body)
  "Run BODY one nesting level deeper; signal RESOURCE-EXHAUSTED at the limit."
  `(let ((*depth* (1+ *depth*)))
     (when (> *depth* *max-depth*)
       (error 'resource-exhausted :rule (first *current-rules*)
                                  :message "recursion depth limit reached"))
     ,@body))

(declaim (inline tick))
(defun tick ()
  (when (<= (decf *fuel*) 0)
    (error 'resource-exhausted :rule (first *current-rules*)
                               :message "reduction fuel exhausted")))

(defrule-doc beta :kind :reduction
  :judgment "(λx:A. b) a  ~>  b[a/x]" :spec "SPEC §5.1 R-BETA")
(defrule-doc zeta :kind :reduction
  :judgment "let x:A := v; b  ~>  b[v/x]" :spec "SPEC §5.1 R-ZETA")
(defrule-doc zeta-fvar :kind :reduction
  :judgment "x  ~>  v   if (x : A := v) ∈ Γ" :spec "SPEC §5.1 R-ZETA-FVAR")
(defrule-doc delta :kind :reduction
  :judgment "c.{ls}  ~>  v[ls/us]   if (def c.{us} : T := v) ∈ E" :spec "SPEC §5.1 R-DELTA")

(defun whnf-core (e)
  "Weak-head normal form under beta and zeta (no delta)."
  (tick)
  (with-depth
   (typecase e
    (app (let ((f (whnf-core (app-fn e))))
           (if (lam-p f)
               (with-rule (beta)
                 (whnf-core (instantiate1 (binder-body f) (app-arg e))))
               (if (eq f (app-fn e)) e (mk-app f (app-arg e))))))
    (let-expr (with-rule (zeta)
                (whnf-core (instantiate1 (let-body e) (let-value e)))))
    (fvar (if (fvar-value e)
              (with-rule (zeta-fvar) (whnf-core (fvar-value e)))
              e))
    (t e))))

(defun delta-info (e)
  "If the head of E is a constant that delta may unfold, return its
CONSTANT-INFO.  Only :DEFINITION constants unfold.  Axioms, theorems and
opaque constants do not (SPECIFICATION.md §5.1, D-OPAQUE, Q-3).  The
reducibility hint of a definition is not read here: a hint changes only the
unfolding order, never which constants unfold (SPECIFICATION.md §7.3)."
  (let ((h (get-app-fn e)))
    (when (const-p h)
      (let ((info (env-lookup *env* (const-name h))))
        (when (and info (eq (constant-kind info) :definition))
          info)))))

(defun unfold (e info)
  "Replace the head constant of E by its value."
  (with-rule (delta)
    (tick)
    (let* ((h (get-app-fn e))
           (ls (const-levels h))
           (ps (constant-level-params info)))
      (unless (= (length ls) (length ps))
        (invariant "delta: constant ~A has ~D levels, expects ~D"
                   (name-to-string (const-name h)) (length ls) (length ps)))
      (apply #'mk-app* (expr-instantiate-levels (constant-value info) (mapcar #'cons ps ls))
             (get-app-args e)))))

(defun whnf (e)
  "Weak-head normal form under beta, zeta and delta."
  (loop
    (let* ((e1 (whnf-core e))
           (info (delta-info e1)))
      (if info
          (setf e (unfold e1 info))
          (return e1)))))
