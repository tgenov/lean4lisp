# Controlled experiments

## Implementation choice

Use Agda 2.8.0 with Cubical library v0.9 as the proposed pinned baseline. This version pair is documented by the library. Resolve the tag to an exact commit and record the evaluator build hash before running. Adopt the built-in evaluator and the smallest library import closure needed by the fixtures. Use the same evaluator front end and shared core source for conventional and cubical variants wherever possible. Lean with explicit maps is a later external replication. [Version compatibility](https://github.com/agda/cubical/releases/tag/v0.9)

| Arm | Mechanism | Cache variants |
|---|---|---|
| A | Native conventional programs with the same algorithms at the same representations as the other arms. | None and equal-budget syntactic memoization. |
| B | Conventional explicit certified input and fiber maps. | None, syntactic, and equivalence-aware. Run the explicit variant in both ordinary and cubical modes to quantify mode costs. |
| C | Ordinary identity transport along an isolated postulated univalence path. | None. Record whether the declared observation reduces and classify stuck results separately. |
| D | Cubical transport along ua in the same family and with the same supplied equivalence. | None and syntactic memoization. |
| E | D plus equivalence-aware reuse. | Match B's policy, capacity, workload order, supplied equivalences and validation obligations. |

Compare B/D with the cache off, B/E with the same equivalence-aware cache, and A/B with the same syntactic cache budget. Preserve both the direct native algorithms and the transported definitions as distinct routes. A wrapper through a slow representation cannot establish efficient representation selection.

## Fixtures and observations

1. **Identity and flip on Bool.** Request the same endpoint pair with both maps on both inputs. Verify all four observations. Compose flip twice, compare it with identity and check a path between the corresponding routes. Include an intentional endpoint-only lookup as a negative control in validation tests. Add the higher-path circle fixture after this sanity check.
2. **Finite carrier and dependent outputs.** Compare a Boolean pair with a four-constructor tag, using a fixed bijection and a dependent fiber over an observation. Check inverse laws, distinguish every point in the observation stream and include a wrong fiber map. Sweep tuple reassociation depth 1, 2, 4, 8 and 16 while retaining a fixed semantic payload per matched comparison.
3. **Unary and binary natural numbers.** Use canonical binary encodings with zero represented uniquely. Compare an identity or cheap observation (transport overhead control), finite iteration and a workload with repeated arithmetic results. Keep native algorithm variants fixed across arms. Use sizes 4, 16, 64 and 256, and stream lengths 1, 8, 64 and 256. Use the same requested input/output sequence for all arms, with single-encoding and alternating-encoding variants.
4. **Later scope.** Extend to vectors of fixed length n versus lists paired with evidence that their length is n, finite maps with invariant-preserving equivalences, finite algebraic structure, and proof-producing symbolic rewrites. Capture native representation and operation-preservation laws before enabling caching.

## Reproduction and exclusions

M1 should save the fixture sources, exact commands, tool and dependency commits/hashes, architecture, OS, optimization settings, limits and raw observations. The first fixtures use enumerated inputs and deterministic streams. Randomized arm order for paired timing uses seed 20261201 and records the actual order. Use 20 paired repetitions per timing cell. Report median, dispersion and a paired bootstrap interval (10,000 resamples, seed 20261202), with comparisons restricted to matched successful cells. Keep all errors, stuck runs, timeouts, memory limits and excluded samples in the results. Use one common time and memory budget, recorded before the first run.

Separate process startup/import checking, cold evaluation with empty caches, steady-state warm evaluation and independent certificate replay. Make evaluator normalization of closed observables the first timing target. Record proof elaboration and checking as separate phases. Compiled execution or erased transport is a separate experiment. Count reductions only where instrumentation records the relevant steps and benchmark its overhead. Specify exact runner commands and thresholds in the saved manifest when the fixture modules exist.
