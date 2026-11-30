;;;; reduce.lisp -- weak-head reduction.
;;;;
;;;; Reduction relation (SPECIFICATION.md §5):
;;;;   beta        (λx:A. b) a            ~>  b[a/x]
;;;;   zeta        let x:A := v; b        ~>  b[v/x]
;;;;   zeta-fvar   x  (a local with value v) ~> v
;;;;   delta       c.{ls}                 ~>  value(c)[ls/params]
;;;;               (definitions and theorems; not axioms, not opaque constants)
;;;;   iota        I.rec ... (c ps bs) ... ~> rhs_c ...   (SPEC §5.1 R-IOTA)
;;;;   iota-k      K-like I.rec on a major premise whose type fixes c ps
;;;; WHNF-CORE applies beta, zeta and iota at the head.  Iota reduces the major
;;;; premise with WHNF (so with delta), as the reference kernel does.  WHNF
;;;; adds delta at the head.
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
  :judgment "c.{ls}  ~>  v[ls/us]   if (def c.{us} : T := v) ∈ E or (theorem c.{us} : T := v) ∈ E"
  :spec "SPEC §5.1 R-DELTA")
(defrule-doc iota :kind :reduction
  :judgment "I.rec.{ls} ps ms fs is m extra  ~>  rhs_c[ls/us] ps ms fs bs extra   if whnf(m) = c ps' bs, c a ctor of I, |bs| = nfields(c)"
  :spec "SPEC §5.1 R-IOTA")
(defrule-doc iota-k :kind :reduction
  :judgment "K-like I.rec: m ~> c.{ls'} ps'   if whnf(type(m)) = I.{ls'} ps' is  and  type(c.{ls'} ps') ≡ type(m)"
  :spec "SPEC §5.1 R-IOTA-K")

(defun %k-major (rv major)
  "R-IOTA-K.  For a K-like recursor, replace MAJOR by the constructor
application c ps that its type determines, if the two types are convertible.
[MATH] The index check (conversion of the types) is required.  Without it, a
hypothesis h : Eq a b with a ≢ b would reduce as Eq.refl a (SOUNDNESS.md
R-K-5).  INFER-TYPE checks fully (no infer-only mode, R-PI-1)."
  (with-rule (iota-k)
    (let* ((mtype (whnf (infer-type major)))
           (head (get-app-fn mtype)))
      (if (not (and (const-p head) (eq (const-name head) (recursor-val-induct rv))))
          major
          (let ((ind (constant-extra (env-lookup *env* (const-name head))))
                (args (get-app-args mtype))
                (p (recursor-val-num-params rv)))
            (if (or (not (inductive-val-p ind)) (< (length args) p)
                    (/= (length (inductive-val-ctors ind)) 1))
                major
                (let ((k (apply #'mk-app* (mk-const (first (inductive-val-ctors ind))
                                                    (const-levels head))
                                (subseq args 0 p))))
                  (if (defeq-p (infer-type k) mtype) k major))))))))

(defun iota-reduce (e)
  "R-IOTA.  E is an application whose head is a constant.  Return the
reduct, or NIL if no iota step applies."
  (let* ((h (get-app-fn e))
         (info (env-lookup *env* (const-name h))))
    (when (and info (eq (constant-kind info) :recursor))
      (let* ((rv (constant-extra info))
             (args (get-app-args e))
             (mi (recursor-major-index rv)))
        (when (> (length args) mi)
          (with-rule (iota)
            (let ((major (whnf (nth mi args))))
              (when (or (nat-lit-p major) (str-lit-p major))
                (unsupported "iota on a literal major premise is not supported yet (literals)"))
              (when (recursor-val-k rv)
                (setf major (%k-major rv major)))
              (let* ((mh (get-app-fn major))
                     (margs (get-app-args major))
                     (p (recursor-val-num-params rv))
                     (rule (and (const-p mh)
                                (find (const-name mh) (recursor-val-rules rv)
                                      :key #'recursor-rule-ctor :test #'eq))))
                (when (and rule (= (length margs) (+ p (recursor-rule-nfields rule))))
                  (let ((ls (const-levels h))
                        (ps (constant-level-params info)))
                    (unless (= (length ls) (length ps))
                      (invariant "iota: recursor ~A has ~D levels, expects ~D"
                                 (name-to-string (const-name h)) (length ls) (length ps)))
                    (apply #'mk-app*
                           (expr-instantiate-levels (recursor-rule-rhs rule) (mapcar #'cons ps ls))
                           (append (subseq args 0 (+ p (recursor-val-num-motives rv)
                                                     (recursor-val-num-minors rv)))
                                   (nthcdr p margs)
                                   (nthcdr (1+ mi) args)))))))))))))

(defun whnf-core (e)
  "Weak-head normal form under beta, zeta and iota (no delta at the head)."
  (tick)
  (with-depth
   (typecase e
    (app (let* ((fn (get-app-fn e))
                (f (whnf-core fn)))
           (if (lam-p f)
               ;; Beta: substitute as many arguments as there are lambdas.
               (with-rule (beta)
                 (let ((args (get-app-args e)) (body f) (used '()))
                   (loop while (and (lam-p body) args)
                         do (push (pop args) used)
                            (setf body (binder-body body)))
                   (whnf-core (apply #'mk-app* (instantiate body used) args))))
               (let* ((e1 (if (eq f fn) e (apply #'mk-app* f (get-app-args e))))
                      (r (and (const-p f) (iota-reduce e1))))
                 (if r (whnf-core r) e1)))))
    (let-expr (with-rule (zeta)
                (whnf-core (instantiate1 (let-body e) (let-value e)))))
    (fvar (if (fvar-value e)
              (with-rule (zeta-fvar) (whnf-core (fvar-value e)))
              e))
    (t e))))

(defun delta-info (e)
  "If the head of E is a constant that delta may unfold, return its
CONSTANT-INFO.  Definitions and theorems unfold.  Axioms, opaque constants
and inductive constants do not (SPECIFICATION.md §5.1, D-OPAQUE, Q-3).  The
reducibility hint of a definition is not read here: a hint changes only the
unfolding order, never which constants unfold (SPECIFICATION.md §7.3)."
  (let ((h (get-app-fn e)))
    (when (const-p h)
      (let ((info (env-lookup *env* (const-name h))))
        (when (and info (member (constant-kind info) '(:definition :theorem)))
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
