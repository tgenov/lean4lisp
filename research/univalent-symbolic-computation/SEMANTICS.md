# Minimal experimental fragment

Use the shared intensional fragment of Agda with one small universe viewed from a larger universe, functions, dependent pairs, identity elimination, Booleans, finite indices and finite products. Add structurally recursive computation on natural numbers only for the scaling workload. A simply typed reducer could serve as an instrumentation control. The primary comparison requires an evaluator with genuine dependent families.

Conventional conversion uses the host's ordinary judgmental rules. Identity elimination computes on reflexivity. The explicit adapter consists of applicable forward/inverse maps, inverse laws and certified fiber maps for the chosen family. In the axiomatic control, assume univalence only in an isolated module and use ordinary identity elimination. A neutral closed result is recorded as stuck, with its normal form where available.

The cubical variant uses the host interval, composition and transport and the library's construction of ua using Glue. Evaluate transport through that path in the same mode as the explicit control, and verify its observation with the published computation lemma. A postulate or a handwritten special rule rewriting transport directly to the explicit implementation would erase the effect this experiment is meant to test.

## Common specification of a transported computation

For e from A to B, let q map inputs of the A program to inputs of the B program, and let r(x) map output fibers over x to output fibers over q(x). Prove the pointwise square

```text
r(x)(computeA(x)) = computeB(q(x)).
```

For D, derive compatible q and r from transport of the selected construction along ua(e), and relate those maps to the shared specification. The identity family gives the element-level sanity check. A dependent family such as the fiber of a selected Boolean observation exercises index transport. For this family, supplying the observation and the law that relates the observations after conversion is part of the input. Keep β computation, internal path proofs and observable normal forms distinct when collecting data.

A cache hit for B must identify the source computation and input, the selected equivalence and its direction, and the output family and compatibility proof. Using a representative requires a checked route from the source to that representative and back to the requested result. Begin with explicitly supplied paths and direct composition, before exploring equivalence search or saturation.
