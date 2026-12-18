;;;; meta/package.lisp -- package definition for lean4lisp/meta (UNTRUSTED).
;;;;
;;;; See doc/design/meta.md.  This package is never depended on by
;;;; lean4lisp/kernel, lean4lisp/kc, or lean4lisp (zero TCB footprint).

(defpackage #:lean4lisp.meta
  (:use #:common-lisp)
  (:export
   ;; Model structs
   #:meta-model #:meta-model-functions #:meta-model-program
   #:meta-model-obligations #:meta-model-invariants #:meta-model-contracts
   #:fn-info #:fn-info-name #:fn-info-file #:fn-info-params #:fn-info-memo-p
   #:fn-info-body #:fn-info-callees #:fn-info-self-recursive-p
   #:fn-info-prims #:fn-info-ctors
   #:fn-info-contract-pre #:fn-info-contract-post
   #:fn-info-contract-rules #:fn-info-contract-uses
   #:obligation #:obligation-id #:obligation-status #:obligation-proof
   #:obligation-functions #:obligation-depends #:obligation-doc
   #:invariant #:invariant-id #:invariant-params #:invariant-doc
   #:invariant-source #:invariant-pred
   ;; Loading
   #:load-meta-model
   #:kc-ast-collect-callees
   ;; Auditing (Phase 1)
   #:audit-report
   #:audit-report-function-count
   #:audit-report-obligation-count
   #:audit-report-missing-uses
   #:audit-report-unused-uses
   #:audit-report-unknown-uses
   #:audit-report-sccs
   #:audit-report-obligation-errors
   #:audit-report-obligation-order
   #:audit-report-cross-obligation-gaps
   #:find-sccs
   #:topological-sort-obligations
   #:audit-meta-model
   #:print-audit-report
   ;; Phase 2: AST rewriting & printing
   #:kc-ast-map
   #:kc-ast->source
   #:read-data-decls
   #:kc-program->source
   ;; Phase 2: Executable contract monitor weaver
   #:*contract-fault-data*
   #:*kernel-invariant-monitors*
   #:weave-contract-monitors
   ;; Phase 2: Compiled rule-coverage & derivation tracer
   #:trace-report #:trace-report-call-counts #:trace-report-rule-counts
   #:trace-report-events #:trace-report-total-calls
   #:kc-compile-traced
   #:kc-traced-run
   #:print-trace-report
   ;; Phase 2: AST-level soundness mutator
   #:kc-mutant #:kc-mutant-id #:kc-mutant-fn-name #:kc-mutant-kind
   #:kc-mutant-description #:kc-mutant-mutated-body
   #:generate-ast-mutants
   #:emit-mutant-program
   #:test-mutant
   ;; Phase 3: Lean 4 deep-embedding exporter
   #:lean-ident
   #:kc-ast->lean
   #:export-kc-base->lean
   #:export-model->lean
   ;; Phase 4: Untrusted KC AST optimizer
   #:opt-stats #:opt-stats-inlined-calls #:opt-stats-folded-nodes
   #:opt-stats-before-nodes #:opt-stats-after-nodes
   #:kc-ast-size
   #:optimize-kc-model
   #:emit-optimized-program
   ;; Phase 5: Parametric kernel variant generator
   #:kernel-variant #:make-kernel-variant #:kernel-variant-name
   #:kernel-variant-doc #:kernel-variant-overrides
   #:*standard-variants*
   #:find-standard-variant
   #:emit-variant-program
   #:diff-variant-against-baseline))
