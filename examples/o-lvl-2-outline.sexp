;; Certified milestone outline for O_LVL_2 (Universe-level semantic substitution soundness).
;; Auto-discovered via `lean4lisp bottlenecks build/O_LVL_2.ndjson Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_semantic_subst`.

(defmilestone M-STRING-INJ
  :doc "Injectivity of String.ofList over List Char (foundational identifier equality for KC universe parameter names)."
  :exports (String.ofList_injective)
  :depends ())

(defmilestone M-LEVEL-INST
  :doc "Pointwise evaluation of KC level-instantiate matches semantic universe environment lookup."
  :exports (Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_level_instantiate)
  :depends (M-STRING-INJ))

(defmilestone M-O-LVL-2
  :doc "Top-level O-LVL-2 obligation: instantiate-levels preserves level denotation and nil substitution is identity."
  :exports (Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_semantic_subst
            Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_instantiate_levels_nil)
  :depends (M-LEVEL-INST))
