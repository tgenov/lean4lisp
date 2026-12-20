;;;; meta/theory/obligations.sexp -- explicit S-expression encoding of the
;;;; CORRECTNESS.md §4 proof obligations and kernel/encoding.md invariants.

;;; ------------------------------------------------------------------
;;; Core representation invariants (kernel/encoding.md)

(definv ENC-2
  :params (e)
  :source "kernel/encoding.md"
  :doc "Closed term: no loose bound variables.")

(definv ENC-3
  :params (s e)
  :source "kernel/encoding.md"
  :doc "Well-scoped term: every free variable level in e is < (scope-depth s).")

(definv ENC-5
  :params (env)
  :source "kernel/encoding.md"
  :doc "Environment AVL tree satisfies BST search order and balance invariant.")

;;; ------------------------------------------------------------------
;;; Proof obligations (CORRECTNESS.md §4)

(defobligation O-ENV-1
  :status proved
  :proof "doc/proofs/O-ENV.md"
  :functions (env-insert env-lookup tree-insert tree-lookup rebalance
              rotate-left rotate-right name-compare)
  :depends ()
  :doc "Environment AVL tree keeps ENC-5 and env-lookup finds inserted constants.")

(defobligation O-LVL-2
  :status proved
  :proof "doc/proofs/O-LVL.md"
  :functions (level-instantiate instantiate-levels levels-instantiate)
  :depends ()
  :doc "level-instantiate decodes to semantic substitution.")

(defobligation O-LVL-1
  :status proved
  :proof "doc/proofs/O-LVL.md"
  :functions (level<= level-equiv level-split nf<= normal-form
              zero-status zero-relevant-params imax-rhs-params)
  :depends (O-LVL-2)
  :doc "level<= returns True iff [[a]] <= [[b]] for all valuations (SPEC §3.2).")

(defobligation O-SUB-3
  :status proved
  :proof "doc/proofs/O-SUB.md"
  :functions (bvars-below?)
  :depends ()
  :doc "Substitution into a subterm whose loose indices are below offset is identity.")

(defobligation O-SUB-1
  :status proved
  :proof "doc/proofs/O-SUB.md"
  :functions (instantiate instantiate-at instantiate-at-node open-body)
  :depends (O-SUB-3)
  :doc "instantiate decodes to capture-avoiding substitution for closed values.")

(defobligation O-SUB-2
  :status proved
  :proof "doc/proofs/O-SUB.md"
  :functions (abstract abstract-at)
  :depends (O-SUB-1)
  :doc "abstract is inverse to opening with a fresh level variable.")

(defobligation O-READ-1
  :status proved
  :proof "doc/proofs/O-READ.md"
  :functions (read-export read-header read-lines read-items)
  :depends (O-ENV-1)
  :doc "read-export satisfies RD-1..RD-13 and M-1..M-7 (SPEC §8.7).")

(defobligation O-STR-1
  :status proved
  :proof "doc/proofs/O-CORE.md"
  :functions (fvar-bound scope-truncate scope-push)
  :depends (O-SUB-2)
  :doc "Strengthening/weakening: judgments in Gamma and Gamma|k coincide (ADR-036).")

;; Simultaneous-induction core clique (51-function mutual SCC in kernel/*.kc):
;; O-RED-1, O-CONV-1, O-INF-1, O-IND-6, O-LIT-1, O-LIT-2.

(defobligation O-RED-1
  :status proved
  :proof "doc/proofs/O-CORE.md"
  :functions (head-step whnf-core whnf-core-in delta-info unfold whnf whnf-in)
  :depends (O-ENV-1 O-LVL-2 O-SUB-1 O-STR-1)
  :mutual (O-CONV-1 O-INF-1 O-IND-6 O-LIT-1 O-LIT-2)
  :doc "Each whnf step is a valid reduction of SPEC §5.")

(defobligation O-CONV-1
  :status proved
  :proof "doc/proofs/O-CORE.md"
  :functions (defeq defeq-in defeq-reduce beta-zeta proj-congr? proj-struct-eq?
              binder-defeq lazy-delta delta-step
              structural structural-rest app-congruence? proof-irrel?
              proposition? eta?)
  :depends (O-RED-1 O-LVL-1 O-SUB-1 O-STR-1)
  :mutual (O-INF-1 O-IND-6 O-LIT-1 O-LIT-2)
  :doc "defeq returning True implies Gamma |- a == b (SPEC §6).")

(defobligation O-INF-1
  :status proved
  :proof "doc/proofs/O-CORE.md"
  :functions (infer infer-in infer-sort infer-const infer-pi infer-lam
              infer-app infer-let ensure-sort ensure-pi ensure-defeq check-expr)
  :depends (O-CONV-1 O-RED-1 O-ENV-1 O-LVL-2 O-SUB-2 O-STR-1)
  :mutual (O-IND-6 O-LIT-1 O-LIT-2)
  :doc "infer returning T implies Gamma |- e : T (SPEC §4).")

(defobligation O-LIT-1
  :status proved
  :proof "doc/proofs/O-LIT.md"
  :functions (nat-shape? bool-shape? str-shape? enumeration-shape? ctor-shapes?
              typed-constant? list-ctor-shape? nat-lit-expand str-lit-expand
              char-list whnf-nat-value literal-defeq str-vs nat-lit-vs
              succ-step expr-dependencies literal-constants literal-kinds)
  :depends (O-ENV-1 O-RED-1 O-CONV-1)
  :mutual (O-INF-1 O-IND-6 O-LIT-2)
  :doc "Nat and String literals are conservative abbreviations (SPEC §4.8, §6.1).")

(defobligation O-IND-1
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (check-types check-more-types check-type open-params open-indices
              open-pis close-pis close-lams close-binders push-locals)
  :depends (O-INF-1 O-SUB-2)
  :doc "check-types implies I-TYPE and I-MUTUAL (SPEC §7.7).")

(defobligation O-LIT-2
  :status proved
  :proof "doc/proofs/O-LIT.md"
  :functions (nat-step natop-step natop-of natop-lookup natop-type natop-compute
              natop-guard? bit-length square-powers bit-length-down nat-pow
              nat-gcd bitwise bitwise-split bit-op natop-valid? validated-ops?
              equations-hold? natop-needs natop-equations allowed-assumptions)
  :depends (O-LIT-1 O-INF-1 O-IND-1)
  :mutual (O-RED-1 O-CONV-1 O-IND-6)
  :doc "Validated Nat operations (NATOP-VALID) agree with core rules on literals.")

(defobligation O-IND-2
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (check-ctors check-type-ctors check-ctor-list check-ctor
              ctor-params ctor-fields positivity nested? block-occurrence
              check-result)
  :depends (O-IND-1 O-RED-1 O-CONV-1)
  :doc "check-ctors implies I-CTOR, I-UNIV, I-POS and I-RESULT.")

(defobligation O-IND-3
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (large-elim? fields-elim-ok? fields-elim-ok-from? k-like?
              block-rec? block-reflexive?)
  :depends (O-IND-2 O-LVL-1)
  :doc "Derived inductive flags decide I-ELIM, I-K, rec and reflexive.")

(defobligation O-IND-4
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (generate-recursors push-motives motive-type push-minors minor-type
              push-ihs ih-type rec-telescope gen-recs gen-rec gen-rules gen-rule
              ih-values ih-value rule-types self-check)
  :depends (O-IND-3 O-INF-1)
  :doc "Generated recursors and iota rules satisfy I-REC and preserve typing.")

(defobligation O-IND-6
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (proj-step const-step iota-step k-major eta-major struct-prop?
              eta-expand quot-step infer-proj proj-fields eta-struct?
              projs-defeq? unit-like? projectable? structure-like?
              inductive-prop?)
  :depends (O-IND-4 O-RED-1 O-CONV-1 O-INF-1 O-LIT-1)
  :mutual (O-LIT-2)
  :doc "Inductive reductions, projections, structure/unit eta, and quotients.")

(defobligation O-NEST-1
  :status proved
  :proof "doc/proofs/O-NEST.md"
  :functions (nested-translate param-scope strip-params original-bodies
              translate-types translate-ctors translate-auxes walk walk2
              occurrence make-auxes make-aux-list aux-ctors fresh-aux-name
              restore-open restore-app restore-node restore-closed
              check-nested-fresh finish-nested original-view check-original-ctors
              check-bodies restore-gens restore-gen restore-rules)
  :depends (O-IND-4 O-SUB-2 O-ENV-1)
  :mutual (O-IND-5)
  :doc "Nested inductive auxiliary mutual translation and restore (SPEC §7.7.1).")

(defobligation O-IND-5
  :status proved
  :proof "doc/proofs/O-IND.md"
  :functions (check-inductive check-block check-block-fresh check-block-closed
              stage-types stage-ctors stage-recs elim-name claimed-elim-name
              compare-claims compare-types compare-ctors compare-recs
              compare-rec compare-rules claimed-expr=)
  :depends (O-IND-4 O-NEST-1 O-ENV-1)
  :mutual (O-DECL-1)
  :doc "check-inductive implies E |- block ok and I-EXPORT agreement.")

(defobligation O-QUOT-1
  :status proved
  :proof "doc/proofs/O-QUOT.md"
  :functions (check-quot quot-type eq-shape-ok? quot-uparams-ok?)
  :depends (O-ENV-1 O-INF-1 O-CONV-1 O-LIT-1 O-LIT-2)
  :mutual (O-DECL-1)
  :doc "check-quot returning (Ok env') implies Q-INIT.")

(defobligation O-DECL-1
  :status proved
  :proof "doc/proofs/O-DECL.md"
  :functions (check-declaration check-fresh check-uparams check-closed
              check-hint check-kind make-constant decl-axioms)
  :depends (O-INF-1 O-IND-5 O-QUOT-1 O-LIT-2 O-ENV-1)
  :doc "check-declaration returning Ok implies E |- d ok (SPEC §7).")
