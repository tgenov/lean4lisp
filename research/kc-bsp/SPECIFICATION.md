# KC-BSP research specification

[Mandate](MANDATE.md) · [Instrumentation](INSTRUMENTATION.md) · [Literature](LITERATURE.md) · [Abstract machine proposal](MACHINE.md)

## Subject

At core revision `d5b3cbc`, KC is a strict, deterministic, fuel-bounded calculus over integers, constructor values and lexically scoped closures. The [canonical semantics](../../doc/design/calculus.md) specify left-to-right evaluation, first abort, and fuel charged at entry, global and closure calls. Match and desugared short-circuit constructs select a branch before entering it. ADR-016 adds hash-consing and per-run structural memoization. C-13 makes fuel accounting sensitive to memo hits.

The [Lisp reference](../../kc/ref/interp.lisp) and [Python reference](../../kc/ref/interp.py) implement explicit continuation stacks. The [compiler](../../kc/compile.lisp) translates checked KC to Common Lisp, uses host calls and a dynamic fuel counter, and maps aborts through a non-local exit. It provides an accelerated path. The [KC kernel](../../kernel/encoding.md) implements Lean declaration checking over encoded names, universe levels, expressions, environments and contexts. Inference delegates to weak-head reduction and conversion. Reduction and conversion can in turn require inference and dependent substitutions. The declaration entry point validates inputs and returns a persistent environment. Inductive blocks and quotient records have dedicated validation. The standalone CL checker implements the logical rules separately.

The [shell](../../src/shell/verdict.lisp) handles dependency failures, pending declarations, axiom policy and verdict construction. The certified CLI invokes the Lisp KC reference through the [bridge](../../src/shell/kc-bridge.lisp). The [trust inventory](../../SOUNDNESS.md) includes input decoding and verdict handling. This study invokes the KC entry point directly as a benchmark, so its `Ok` is a KC result. The research files have no production caller and generate no checker verdicts.

## Questions and decision rules

The pilot is exploratory. It uses the following quantitative decision rules to make the next run falsifiable. Freeze the corpus, sampling rule, graph schema and thresholds before the confirmatory run. Report each workload and declaration class, including negative and censored observations.

| ID | Prediction | Test and falsifier |
|---|---|---|
| H1 | There is substantial operation-level parallelism in successful production declarations. | Median flow work/span is at least 4 and at least half the observed work belongs to declarations with ratio at least 4. A miss on either threshold falsifies the prediction for the observed stratum. |
| H2 | Strict-let sequencing hides significant parallelism. | Relaxing only the initializer-to-let edge lowers median span by at least 25% on the same successful traces. A smaller drop falsifies the prediction for this edge family. |
| H3 | Modest synchronization still leaves enough headroom for eight workers. | The summed 8-worker simulated time at barrier cost 0.1 units gives at least 2× speedup over summed serial node work for the production stratum. |
| H4 | The graph regularly presents accelerator-sized batches. | At least 25% of production work lies on ASAP levels containing at least 128 operations of one family. The mixed cost of those operations makes this a permissive screen. |
| H5 | Repeated closure-free calls are common outside synthetic stress tests. | At least 10% of eligible calls repeat within individual production runs, aggregating numerator and denominator across completed traces. Count memo hits independently and report candidate misses. |

Use exported `Init.Prelude` as the production pilot and small controls covering literal reduction, proof irrelevance, invalid input and repetition. The production sample is systematically every twentieth declaration in export order. Summaries describe the observed sample, with no confidence claim for all Lean code. Confirmatory sampling should be deterministic and stratified by declaration kind and baseline cost or fuel bins across pinned Init, Std and Mathlib exports. Use independent corpus slices for threshold validation. Include samples with expensive conversion, nested inductives, long dependency chains and small checks. A preregistered coverage floor of 95% completed traces by stratum and 95% of sampled baseline CPU time is needed before interpreting an aggregate screening result as representative.

## Acceleration criteria

### Restart gates

Pause the performance investigation and retain the pilot as a dated record. Resume when both conditions hold:

1. **Kernel coverage.** Canonical KC successfully checks the pinned production workloads selected for the study, including their declaration dependency chains.
2. **Trace coverage.** Complete traces cover at least 95% of sampled declarations and 95% of sampled reference CPU time in each workload stratum.

The pilot covered 46.3% of sampled production reference CPU time. Use the existing harness to verify both gates, then retest the strict-let sensitivity on the covered workloads. Full kernel feature completion is outside these gates.

### Prototype criteria

A multicore prototype is justified when H3 passes on held-out production workloads and results are stable across sampling and plausible calibration ranges. Then measure end-to-end wall time, including decoding, dependency discovery and replay, and peak memory against the compiled KC path. Require at least 1.5× wall speedup at eight workers on the selected workload mix without exceeding 2× peak memory. Report per-workload regressions.

A GPU prototype also requires large homogeneous **weighted** frontiers across multiple production workloads, evidence of bounded operand/record size or a layout that handles skew, and a transfer/dispatch/replay model predicting at least 2× end-to-end improvement over the measured multicore result. Compute width, sustained occupancy and memory bandwidth from calibrated measurements. Audit the proof or witness validation path independently of those gates.

Soundness means accepted declarations satisfy the existing judgments and refer to the intended input. Completeness compares all supported decisions with a specified canonical evaluation. Termination and resource equivalence require separate arguments, especially under finite fuel and memoization. Predicted and measured performance are separate empirical claims.
