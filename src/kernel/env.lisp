;;;; env.lisp -- the global environment of checked constants.
;;;;
;;;; Invariant ENV-1 (validated vs unvalidated): the environment holds only
;;;; CONSTANT-INFO objects.  Only decl.lisp, inductive.lisp and quot.lisp
;;;; construct them, and only after the full check of a declaration succeeds.
;;;; Input declarations are DECL and INDUCTIVE-DECL objects, different types,
;;;; so an unchecked declaration cannot enter the environment by accident.
;;;;
;;;; Staging (inductive.lisp): while it checks an inductive block, the kernel
;;;; adds the block's constants to an EXTENSION of the environment.  An
;;;; extension has its own table and a parent.  ENV-LOOKUP and the duplicate
;;;; check of %ENV-ADD search the whole parent chain, so an extension can never
;;;; hide or replace a constant of its parent.  The extension is discarded after
;;;; the check; only the final constants enter the real environment.
;;;;
;;;; Invariant ENV-2 (monotone): constants are added, never removed or
;;;; replaced.  A judgment established in environment E stays valid in every
;;;; extension of E, because no rule looks at the absence of a constant
;;;; except the name-freshness check of a new declaration.
;;;;
;;;; The table is keyed by interned NAME objects with EQ.

(in-package #:lean4lisp.kernel)

(defparameter *theorem-shelve-hook* nil
  "Optional in-run theorem-body shelving hook (IP-7).  When non-NIL, called on a
checked theorem's value EXPR to return a 0-argument thunk reconstructing the
exact original EXPR on demand (Q-3).  NIL by default.")

(defstruct (constant-info (:constructor %make-constant-info
                              (name kind level-params type %value height hint axioms
                               &optional extra extensions))
                          (:conc-name constant-) (:copier nil))
  (name nil :type name :read-only t)
  (kind nil :type (member :axiom :definition :theorem :opaque
                          :inductive :constructor :recursor :quot)
        :read-only t)
  (level-params nil :type list :read-only t)
  (type nil :type expr :read-only t)
  (%value nil :type (or null expr function) :read-only t) ; NIL for axioms; thunk if shelved
  (height 0 :type (integer 0) :read-only t)      ; definitional height (delta order)
  (hint nil :read-only t)                        ; recorded reducibility hint; no rule reads it
  (axioms nil :type list :read-only t)           ; transitive axiom dependencies
  ;; Derived data of an inductive, constructor, recursor or quotient constant
  ;; (an INDUCTIVE-VAL, CONSTRUCTOR-VAL, RECURSOR-VAL or a QUOT kind keyword).
  ;; The kernel computes it; it never comes from the input.  For a
  ;; definition, :NATOP-VALIDATED records NATOP-VALID (literal.lisp).
  (extra nil :read-only t)
  ;; Transitive extension IDs (strings, for example "ext:Nat.div"): the
  ;; assumed extensions that the check of this constant, or of a constant it
  ;; uses, needed (SPECIFICATION.md §9.5).  Not NAMEs, so an extension ID can
  ;; never be confused with an axiom of the same spelling.
  (extensions nil :type list :read-only t))

(defun constant-value (info)
  "The checked value expression of INFO (or NIL for axioms).  If the theorem
body was shelved in-run by *THEOREM-SHELVE-HOOK*, transparently unpacks the
exact original expression on demand (Q-3)."
  (let ((v (constant-%value info)))
    (if (functionp v) (funcall v) v)))

;;; Derived data (SPECIFICATION.md §7.7).  inductive.lisp builds these values
;;; only from checked declarations.  reduce.lisp and infer.lisp read them.
(defstruct (ind-flags (:constructor make-ind-flags
                          (&key is-impredicative is-k has-projections has-eta has-large-elim))
                      (:copier nil))
  (is-impredicative nil :type boolean :read-only t)
  (is-k nil :type boolean :read-only t)
  (has-projections nil :type boolean :read-only t)
  (has-eta nil :type boolean :read-only t)
  (has-large-elim nil :type boolean :read-only t))

(defstruct (inductive-val (:constructor %make-inductive-val
                              (num-params num-indices all ctors is-rec is-reflexive
                               result-level &optional flags))
                          (:copier nil))
  (num-params 0 :type (integer 0) :read-only t)
  (num-indices 0 :type (integer 0) :read-only t)
  (all nil :type list :read-only t)        ; names of the block, in order
  (ctors nil :type list :read-only t)      ; constructor names, in order
  (is-rec nil :type boolean :read-only t)
  (is-reflexive nil :type boolean :read-only t)
  (result-level nil :type level :read-only t)
  (flags nil :type (or null ind-flags) :read-only t))

(defstruct (constructor-val (:constructor %make-constructor-val
                                (induct cidx num-params num-fields))
                            (:copier nil))
  (induct nil :type name :read-only t)
  (cidx 0 :type (integer 0) :read-only t)
  (num-params 0 :type (integer 0) :read-only t)
  (num-fields 0 :type (integer 0) :read-only t))

(defstruct (recursor-rule (:constructor %make-recursor-rule (ctor nfields rhs))
                          (:copier nil))
  (ctor nil :type name :read-only t)
  (nfields 0 :type (integer 0) :read-only t)
  (rhs nil :type expr :read-only t))       ; closed; level params = the recursor's

(defstruct (recursor-val (:constructor %make-recursor-val
                             (induct all num-params num-indices num-motives num-minors
                              rules k))
                         (:copier nil))
  (induct nil :type name :read-only t)     ; the type of the major premise
  (all nil :type list :read-only t)
  (num-params 0 :type (integer 0) :read-only t)
  (num-indices 0 :type (integer 0) :read-only t)
  (num-motives 0 :type (integer 0) :read-only t)
  (num-minors 0 :type (integer 0) :read-only t)
  (rules nil :type list :read-only t)      ; RECURSOR-RULEs, constructor order
  (k nil :type boolean :read-only t))

(defun projectable-val (env name)
  "If NAME is a projectable inductive type (SPECIFICATION.md §4.9, T-PROJ):
it has zero indices, exactly one constructor, and (under format 3.2.0
IND-FLAGS) HAS-PROJECTIONS = T, return its INDUCTIVE-VAL and the
CONSTANT-INFO of the constructor.  Else NIL.  The block may be recursive
(ADR-033).  While a block is staged (inductive.lisp), its constructors are
not yet in the environment; then the answer is NIL."
  (let ((info (env-lookup env name)))
    (when (and info (eq (constant-kind info) :inductive))
      (let ((iv (constant-extra info)))
        (when (and (inductive-val-p iv)
                   (or (null (inductive-val-flags iv))
                       (ind-flags-has-projections (inductive-val-flags iv)))
                   (zerop (inductive-val-num-indices iv))
                   (= (length (inductive-val-ctors iv)) 1))
          (let ((cinfo (env-lookup env (first (inductive-val-ctors iv)))))
            (when (and cinfo (eq (constant-kind cinfo) :constructor))
              (values iv cinfo))))))))

(defun structure-like-val (env name)
  "If NAME is a structure-like inductive type (SPECIFICATION.md §4.9):
projectable, its block is not recursive, and (under format 3.2.0 IND-FLAGS)
HAS-ETA = T, return its INDUCTIVE-VAL and the CONSTANT-INFO of the
constructor.  Else NIL, which only disables rules (the eta rules
C-ETA-STRUCT, C-UNIT and R-IOTA-ETA)."
  (multiple-value-bind (iv cinfo) (projectable-val env name)
    (when (and iv
               (not (inductive-val-is-rec iv))
               (or (null (inductive-val-flags iv))
                   (ind-flags-has-eta (inductive-val-flags iv))))
      (values iv cinfo))))

(defun inductive-prop-p (env name levels)
  "True when the inductive type NAME, at the universe LEVELS, is a family of
propositions: its result level, read from the checked declaration, is
equivalent to 0.  This test does not depend on reduction (SOUNDNESS.md
R-PROP-1)."
  (let* ((info (env-lookup env name))
         (iv (and info (constant-extra info))))
    (unless (and (inductive-val-p iv) (= (length levels) (length (constant-level-params info))))
      (invariant "inductive-prop-p: bad inductive ~A" (name-to-string name)))
    (level-equiv (level-instantiate (inductive-val-result-level iv)
                                    (mapcar #'cons (constant-level-params info) levels))
                 (level-zero))))

(defun recursor-major-index (rv)
  "Position of the major premise in the arguments of a recursor."
  (+ (recursor-val-num-params rv) (recursor-val-num-motives rv)
     (recursor-val-num-minors rv) (recursor-val-num-indices rv)))

(defun %constant-with-extensions (info extensions)
  "A copy of INFO whose extension IDs are EXTENSIONS (inductive.lisp)."
  (%make-constant-info (constant-name info) (constant-kind info) (constant-level-params info)
                       (constant-type info) (constant-%value info) (constant-height info)
                       (constant-hint info) (constant-axioms info) (constant-extra info)
                       extensions))

(defmethod print-object ((c constant-info) stream)
  (print-unreadable-object (c stream :type t)
    (format stream "~A ~A" (constant-kind c) (name-to-string (constant-name c)))))

(defstruct (environment (:constructor %make-environment (&optional parent)) (:copier nil))
  (table (make-hash-table :test 'eq) :read-only t)
  (parent nil :type (or null environment) :read-only t)
  (order '()))                           ; names, most recent first

(defun make-empty-environment () (%make-environment))

(defun %make-extension (env)
  "Internal.  A staging environment on top of ENV (see the file header)."
  (%make-environment env))

(defun env-lookup (env name)
  "The CONSTANT-INFO for NAME in ENV or one of its parents, or NIL."
  (loop for e = env then (environment-parent e)
        while e
        do (multiple-value-bind (info found) (gethash name (environment-table e))
             (when found (return info)))))

(defun env-constants (env)
  "All constants, in the order they were added."
  (mapcar (lambda (n) (env-lookup env n)) (reverse (environment-order env))))

(defun env-size (env) (hash-table-count (environment-table env)))

(defun %env-add (env info)
  "Internal.  Only decl.lisp calls this, after a successful check."
  (check-type info constant-info)
  (let ((name (constant-name info)))
    (when (env-lookup env name)
      (invariant "constant ~A added twice" (name-to-string name)))
    (setf (gethash name (environment-table env)) info)
    (push name (environment-order env))
    env))
