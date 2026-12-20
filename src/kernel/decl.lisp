;;;; decl.lisp -- declaration checking.
;;;;
;;;; A DECLARATION is unvalidated input.  CHECK-DECLARATION turns it into a
;;;; CONSTANT-INFO, or signals a condition.  ADD-DECLARATION is the only path
;;;; into the environment (invariant ENV-1).
;;;;
;;;; Checks for every declaration kind (SPECIFICATION.md §7):
;;;;   D-FRESH     the name is not already in the environment
;;;;   D-UPARAMS   the universe parameter names are distinct
;;;;   D-CLOSED    type and value are closed (no loose bvar, no fvar)
;;;;   D-TYPE      the type is a type:  Δ; · ⊢ T : Sort u
;;;; Additional checks:
;;;;   axiom       none
;;;;   definition  Δ; · ⊢ v : T
;;;;   theorem     Δ; · ⊢ T : Prop  and  Δ; · ⊢ v : T
;;;;   opaque      Δ; · ⊢ v : T   (as a definition, but it adds no equation)
;;;;
;;;; Unsafe and partial declarations (SPECIFICATION.md §7.8): a DECL has no
;;;; unsafe or partial flag, and this file has no relaxed check for them.
;;;; The shell must never pass an unsafe or partial declaration to the
;;;; kernel.  It must give such a declaration UNKNOWN (declined) itself.
;;;;
;;;; Reducibility hints (SPECIFICATION.md §7.3) [PERF]: a definition can carry
;;;; a hint, :OPAQUE, :ABBREV or (:REGULAR n).  The kernel validates its shape
;;;; and records it in the CONSTANT-INFO.  No rule reads it.  Only the
;;;; unfolding order of lazy delta reads its kind (DELTA-CLASS, defeq.lisp,
;;;; ADR-019); the definitional height that the kernel computes itself orders
;;;; regular definitions, and a definition with hint :OPAQUE still unfolds.
;;;; A hint can never add or remove a definitional equation.

(in-package #:lean4lisp.kernel)

(defstruct (decl (:constructor %make-declaration (kind name level-params type value
                                                   &optional hint))
                        (:conc-name decl-) (:copier nil))
  (kind nil :type (member :axiom :definition :theorem :opaque) :read-only t)
  (name nil :type name :read-only t)
  (level-params nil :type list :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type (or null expr) :read-only t)
  (hint nil :read-only t))          ; definitions only; unvalidated input

(defun make-axiom-decl (name level-params type)
  (%make-declaration :axiom name level-params type nil))
(defun make-definition-decl (name level-params type value &key hint)
  "HINT is NIL (no hint), :OPAQUE, :ABBREV or (:REGULAR n)."
  (%make-declaration :definition name level-params type value hint))
(defun make-theorem-decl (name level-params type value)
  (%make-declaration :theorem name level-params type value))
(defun make-opaque-decl (name level-params type value)
  (%make-declaration :opaque name level-params type value))

(defun %valid-hint-p (hint)
  (or (member hint '(nil :opaque :abbrev))
      (and (consp hint) (eq (first hint) :regular) (consp (rest hint))
           (typep (second hint) '(integer 0)) (null (cddr hint)))))

(defrule-doc decl-fresh :kind :declaration
  :judgment "c ∉ dom(E)" :spec "SPEC §7 D-FRESH")
(defrule-doc decl-uparams :kind :declaration
  :judgment "the universe parameters us are pairwise distinct" :spec "SPEC §7 D-UPARAMS")
(defrule-doc decl-closed :kind :declaration
  :judgment "T and v have no loose bound variables and no free variables"
  :spec "SPEC §7 D-CLOSED")
(defrule-doc decl-axiom :kind :declaration
  :judgment "us; · ⊢ T : Sort u   ⟹   E ⊢ (axiom c.{us} : T) ok" :spec "SPEC §7 D-AXIOM")
(defrule-doc decl-definition :kind :declaration
  :judgment "us; · ⊢ T : Sort u,  us; · ⊢ v : T   ⟹   E ⊢ (def c.{us} : T := v) ok"
  :spec "SPEC §7 D-DEF")
(defrule-doc decl-theorem :kind :declaration
  :judgment "us; · ⊢ T : Prop,  us; · ⊢ v : T   ⟹   E ⊢ (theorem c.{us} : T := v) ok"
  :spec "SPEC §7 D-THM")
(defrule-doc decl-opaque :kind :declaration
  :judgment "us; · ⊢ T : Sort u,  us; · ⊢ v : T   ⟹   E ⊢ (opaque c.{us} : T := v) ok   (no equation)"
  :spec "SPEC §7 D-OPAQUE")

(defun %check-closed (what e)
  (with-rule (decl-closed)
    (unless (expr-closed-p e)
      (malformed "~A has a loose bound variable" what))
    (when (expr-has-fvar e)
      (malformed "~A contains a free variable" what))))

(defun %axioms-of (env exprs self)
  "Transitive axiom dependencies: the axioms of every constant in EXPRS,
plus SELF if SELF is non-NIL.  The constants that a literal abbreviates
count as constants of EXPRS (EXPR-DEPENDENCIES, literal.lisp)."
  (let ((acc (if self (list self) '())))
    (dolist (e exprs)
      (dolist (c (expr-dependencies-in env e))
        (let ((info (env-lookup env c)))
          (unless info
            (invariant "axiom tracking: constant ~A not in environment" (name-to-string c)))
          (dolist (a (constant-axioms info))
            (pushnew a acc :test #'eq)))))
    (cl:sort acc #'string< :key #'name-to-string)))

(defun %extensions-of (env exprs used)
  "Transitive extension IDs (SPECIFICATION.md §9.5): USED (the IDs that this
check recorded) plus the extension IDs of every constant in EXPRS.  Exactly
as for axioms: a constant whose check assumed an extension passes the
assumption to every constant that uses it."
  (let ((acc (copy-list used)))
    (dolist (e exprs)
      (dolist (c (expr-dependencies-in env e))
        (let ((info (env-lookup env c)))
          (unless info
            (invariant "extension tracking: constant ~A not in environment" (name-to-string c)))
          (dolist (x (constant-extensions info))
            (pushnew x acc :test #'string=)))))
    (cl:sort acc #'string<)))

(defun %height-of (env value)
  (1+ (reduce #'max (mapcar (lambda (c) (let ((i (env-lookup env c)))
                                          (if (and i (eq (constant-kind i) :definition))
                                              (constant-height i) 0)))
                            (expr-constants value))
              :initial-value 0)))

(defun check-declaration (env decl &key (fuel +default-fuel+))
  "Check DECL against ENV.  Return a CONSTANT-INFO, or signal a condition.
ENV is not modified."
  (check-type decl decl)
  (let ((name (decl-name decl))
        (us (decl-level-params decl))
        (type (decl-type decl))
        (value (decl-value decl))
        (kind (decl-kind decl)))
    (with-rule (decl-fresh)
      (when (env-lookup env name)
        (reject "constant ~A is already declared" (name-to-string name))))
    (with-rule (decl-uparams)
      (unless (every #'name-p us)
        (malformed "universe parameters must be names"))
      (unless (= (length us) (length (remove-duplicates us :test #'eq)))
        (reject "duplicate universe parameter in ~A" (name-to-string name))))
    (%check-closed "the type" type)
    (when value (%check-closed "the value" value))
    (unless (%valid-hint-p (decl-hint decl))
      (malformed "bad reducibility hint ~S" (decl-hint decl)))
    (when (and (decl-hint decl) (not (eq kind :definition)))
      (malformed "only a definition can carry a reducibility hint"))
    (let ((*extensions-used* '()))
     (with-checking-context (env us :fuel fuel)
      (ecase kind
        (:axiom
         (with-rule (decl-axiom) (ensure-sort (infer-type type))))
        (:definition
         (with-rule (decl-definition)
           (ensure-sort (infer-type type))
           (check-expr value type)))
        (:theorem
         (with-rule (decl-theorem)
           (let ((u (ensure-sort (infer-type type))))
             (unless (level-equiv u (level-zero))
               (reject "the type of theorem ~A is not a proposition" (name-to-string name))))
           (check-expr value type)))
        (:opaque
         (with-rule (decl-opaque)
           (ensure-sort (infer-type type))
           (check-expr value type)))))
     (let ((stored-val (if (and *theorem-shelve-hook* (eq kind :theorem) value)
                           (funcall *theorem-shelve-hook* value)
                           value)))
       (flet ((info (extra)
                (%make-constant-info name kind us type stored-val
                                     (if (eq kind :definition) (%height-of env value) 0)
                                     (decl-hint decl)
                                     (%axioms-of env (if value (list type value) (list type))
                                                 (and (eq kind :axiom) name))
                                     extra
                                     (%extensions-of env (if value (list type value) (list type))
                                                     *extensions-used*))))
         ;; NATOP-VALID (literal.lisp): a definition of one of the validatable
         ;; Nat operations is validated now, by its defining equations.  The
         ;; result is kernel data, never input.
         (let ((plain (info nil)))
           (if (and (eq kind :definition) (not (eq *nat-extension* :off))
                    (natop-validate env plain :fuel fuel))
               (info :natop-validated)
               plain)))))))

(defun add-declaration (env decl &key (fuel +default-fuel+))
  "Check DECL and add it to ENV.  Return the new CONSTANT-INFO."
  (let ((info (check-declaration env decl :fuel fuel)))
    (%env-add env info)
    info))
