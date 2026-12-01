# Proof obligations

All obligations below apply to the proposed experimental model. Their status is open until the associated formal artifact is checked.

| Obligation | Evidence required |
|---|---|
| Type and scope preservation | Each adapter and transported result inhabits the requested fiber, including its context, universe and indices. Every rewrite respects typing and binds the correct variables. |
| Transport correctness | Check the inverse and composition data of each route. Relate ua-transport in the chosen family to the observation and to the explicit fiber adapter. State whether equality is judgmental, given by a path, or observed only after normalization. |
| Semantic preservation | Prove the pointwise commuting square for each construction. Independent native implementations need the square even if the abstract types are equivalent. |
| Coherence | Prove identity and composition laws for the action on the selected families. Compare routes only with sufficient compatibility evidence and keep higher witnesses where the observation needs them. |
| Cache validity | Prove that a hit bound to a checked request preserves the uncached observation. Include definition versions and contexts, proof/route status, the family and query direction. A cache miss or rejected entry uses the specified fallback. |
| Schedule independence | Prove publication and read rules preserve the checked request/result judgment under concurrent arrival, sharing and eviction. Bound or classify failures separately from logical results. |
| Normalization and decidability | Identify the actual fragment and its host guarantees. Distinguish termination of normalizing a known input, effective type checking, and discovery of an equivalence or proof. Use explicit finite search/normalization budgets in experiments. |
| Failure containment | Demonstrate the validator rejects absent, tampered, stale and incorrectly scoped proofs. Prove a successful validation implies the requested judgment independently of producer behavior. |
| Lean compatibility | Any future route to Lean acceptance needs a theorem connecting the original Lean input context and judgment to checked evidence under Lean's own rules. Account for proof-irrelevant Prop, universes, inductives, recursion, quotients, axioms, conversion and reduction. |

Paired executions help catch faulty adapters and instruments. Their agreement establishes evidence about observed runs only.
