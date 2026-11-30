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

(in-package #:lean4lisp.kernel)

(defstruct (decl (:constructor %make-declaration (kind name level-params type value))
                        (:conc-name decl-) (:copier nil))
  (kind nil :type (member :axiom :definition :theorem) :read-only t)
  (name nil :type name :read-only t)
  (level-params nil :type list :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type (or null expr) :read-only t))

(defun make-axiom-decl (name level-params type)
  (%make-declaration :axiom name level-params type nil))
(defun make-definition-decl (name level-params type value)
  (%make-declaration :definition name level-params type value))
(defun make-theorem-decl (name level-params type value)
  (%make-declaration :theorem name level-params type value))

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

(defun %check-closed (what e)
  (with-rule (decl-closed)
    (unless (expr-closed-p e)
      (malformed "~A has a loose bound variable" what))
    (when (expr-has-fvar e)
      (malformed "~A contains a free variable" what))))

(defun %axioms-of (env exprs self)
  "Transitive axiom dependencies: the axioms of every constant in EXPRS,
plus SELF if SELF is non-NIL."
  (let ((acc (if self (list self) '())))
    (dolist (e exprs)
      (dolist (c (expr-constants e))
        (let ((info (env-lookup env c)))
          (unless info
            (invariant "axiom tracking: constant ~A not in environment" (name-to-string c)))
          (dolist (a (constant-axioms info))
            (pushnew a acc :test #'eq)))))
    (cl:sort acc #'string< :key #'name-to-string)))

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
           (check-expr value type)))))
    (%make-constant-info name kind us type value
                         (if (eq kind :definition) (%height-of env value) 0)
                         (%axioms-of env (if value (list type value) (list type))
                                     (and (eq kind :axiom) name)))))

(defun add-declaration (env decl &key (fuel +default-fuel+))
  "Check DECL and add it to ENV.  Return the new CONSTANT-INFO."
  (let ((info (check-declaration env decl :fuel fuel)))
    (%env-add env info)
    info))
