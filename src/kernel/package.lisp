;;;; package.lisp -- the trusted kernel package.
;;;;
;;;; Everything in LEAN4LISP.KERNEL is part of the trusted computing base.
;;;; Rules for this package (enforced by test/test-tcb.lisp):
;;;;   * No (SAFETY 0).
;;;;   * No EQUALP on names, levels, expressions or strings.
;;;;   * No IGNORE-ERRORS and no handler that converts a failure into success.

(defpackage #:lean4lisp.kernel
  (:use #:common-lisp)
  (:shadow #:open #:sort #:pi)
  (:export
   ;; conditions
   #:kernel-condition #:kernel-rejection #:malformed-input
   #:unsupported-construct #:resource-exhausted #:kernel-invariant-violation
   #:condition-rule #:condition-message #:condition-detail
   #:reject #:malformed #:unsupported #:invariant
   ;; names
   #:name #:name-p #:anonymous-name #:name-str #:name-num #:name-prefix
   #:name-component #:name-from-string #:name-to-string
   ;; levels
   #:level #:level-p #:level-zero #:mk-succ #:mk-max #:mk-imax #:mk-param
   #:level-zero-p #:level-succ-p #:level-max-p #:level-imax-p #:level-param-p
   #:level-succ-of #:level-lhs #:level-rhs #:level-param-name
   #:level-of-nat #:level-equal #:level<= #:level-equiv
   #:level-instantiate #:level-params-of #:level-eval
   #:level-to-string #:level-normal-form
   ;; expressions
   #:expr #:expr-p #:expr-lbr #:expr-has-fvar
   #:bvar #:bvar-p #:bvar-index #:mk-bvar
   #:fvar #:fvar-p #:fvar-id #:fvar-name #:fvar-type #:fvar-value #:mk-fvar
   #:sort #:sort-p #:sort-level #:mk-sort
   #:const #:const-p #:const-name #:const-levels #:mk-const
   #:app #:app-p #:app-fn #:app-arg #:mk-app #:mk-app*
   #:binder #:binder-p #:binder-name #:binder-info #:binder-type #:binder-body
   #:lam #:lam-p #:mk-lam #:pi #:pi-p #:mk-pi
   #:let-expr #:let-expr-p #:let-name #:let-type #:let-value #:let-body #:mk-let
   #:expr-equal #:expr-closed-p #:instantiate1 #:instantiate #:abstract1 #:lift
   #:open #:open-binder #:fresh-local #:get-app-fn #:get-app-args
   #:expr-instantiate-levels #:expr-to-string #:expr-constants #:expr-level-params
   #:expr-size
   #:nat-lit #:nat-lit-p #:nat-lit-value #:mk-nat-lit
   #:str-lit #:str-lit-p #:str-lit-value #:mk-str-lit
   #:byte-array-lit #:byte-array-lit-p #:byte-array-lit-value #:mk-byte-array-lit
   #:proj #:proj-p #:proj-struct-name #:proj-index #:proj-struct #:mk-proj
   ;; environment
   #:environment #:make-empty-environment #:env-lookup #:env-constants
   #:constant-info #:constant-info-p #:constant-name #:constant-kind
   #:constant-level-params #:constant-type #:constant-value #:constant-height
   #:*theorem-shelve-hook*
   #:constant-axioms #:constant-hint #:env-size #:constant-extensions
   ;; literals (literal.lisp)
   #:*nat-extension* #:nat-shape-p #:str-shape-p #:bool-shape-p
   #:byte-array-shape-p #:str-shape-32-p #:str-any-shape-p
   #:nat-lit-expand #:str-lit-expand #:expr-dependencies #:expr-dependencies-in
   #:natop-validated-p #:find-natop #:natop-fuel-equations
   ;; rules
   #:defrule #:*rule-registry* #:rule-info #:rule-info-name #:rule-info-kind
   #:rule-info-judgment #:rule-info-premises #:rule-info-spec
   #:rule-info-doc #:rule-info-source #:list-rules #:*current-rules* #:with-rule #:defrule-doc
   ;; reduction / conversion / inference
   #:*fuel* #:with-fuel #:+default-fuel+
   #:whnf-core #:whnf #:defeq-p #:infer-type #:check-expr #:ensure-sort
   #:with-checking-context #:*level-params* #:*env* #:ensure-defeq #:ensure-pi
   #:*level-split-limit* #:*fvar-counter* #:*max-depth* #:*defeq-cache* #:*use-defeq-cache* #:*infer-cache* #:*use-infer-cache* #:*use-hints* #:*whnf-cache* #:*use-whnf-cache* #:*heap-limit* #:*heap-exceeded* #:*heap-ceiling* #:note-heap-after-gc
   ;; declarations
   #:decl #:decl-p #:make-axiom-decl #:make-definition-decl #:make-theorem-decl
   #:make-opaque-decl
   #:decl-name #:decl-kind #:decl-level-params #:decl-type #:decl-value #:decl-hint
   #:check-declaration #:add-declaration
   ;; derived data of inductive constants
   #:constant-extra #:inductive-val #:inductive-val-p #:inductive-val-num-params
   #:inductive-val-num-indices #:inductive-val-all #:inductive-val-ctors
   #:inductive-val-is-rec #:inductive-val-is-reflexive #:inductive-val-result-level
   #:inductive-val-flags
   #:ind-flags #:ind-flags-p #:make-ind-flags
   #:ind-flags-is-impredicative #:ind-flags-is-k #:ind-flags-has-projections
   #:ind-flags-has-eta #:ind-flags-has-large-elim
   #:constructor-val #:constructor-val-p #:constructor-val-induct #:constructor-val-cidx
   #:constructor-val-num-params #:constructor-val-num-fields
   #:recursor-val #:recursor-val-p #:recursor-val-induct #:recursor-val-all
   #:recursor-val-num-params #:recursor-val-num-indices #:recursor-val-num-motives
   #:recursor-val-num-minors #:recursor-val-rules #:recursor-val-k
   #:recursor-rule #:recursor-rule-ctor #:recursor-rule-nfields #:recursor-rule-rhs
   ;; inductive declarations
   #:inductive-decl #:inductive-decl-p #:make-inductive-decl #:inductive-decl-types
   #:inductive-decl-level-params #:inductive-decl-num-params #:inductive-decl-claims
   #:make-inductive-claims #:make-type-claim #:make-ctor-claim #:make-rec-claim
   #:check-inductive #:add-inductive #:recursor-name
   ;; quotients
   #:quot-decl #:quot-decl-p #:make-quot-decl #:quot-decl-name #:quot-decl-kind
   #:check-quot #:add-quot #:quot-fixed-type
   ;; input items
   #:input-item-p #:input-name #:input-names #:input-constants #:add-input))
