# Initial KC-BSP experiment

2026-12-01 · Core revision `d5b3cbcb655c99921fb10a7e09e3b2d63f2d8685`

## Finding

The observed successful `Init.Prelude` checks exposed modest operation-level parallelism under the flow model. Median work/span was **1.60×** and the best observed declaration was **1.90×**. An eight-worker replay reached **1.49×** in aggregate with a barrier cost of 0.1 task units. Relaxing one family of strict-let edges lowered median span by **62.5%** and raised the simulated eight-worker result to **3.66×**. In this model, much of the span comes from waiting for let initializers even when later work has no recorded value dependency on them. The relaxed schedule has no established bounded-fuel or first-abort equivalence.

## Sample and baseline

The pinned September Arena archive includes genuine exported `Init.Prelude` declarations and small controls. It is a single historical production module, exported by Lean 4.29.1. The [reproduction protocol](README.md#reproduce) times the unchanged Python reference from an empty environment, using 100,000 KC fuel units per declaration. Each trace was capped at 100,000 recorded nodes. Production sampling used every twentieth declaration. The other files were traced in full.

| Workload | Raw KC baseline outcomes | Scheduled sample | Completed and matched |
|---|---|---:|---:|
| Init.Prelude | 971 Ok, 158 Unsupported, 644 Reject, 4 OutOfFuel | 89 | 82 |
| Proof irrelevance under binder | 7 Ok | 7 | 7 |
| Invalid proof-irrelevance control | 2 Ok, 1 Reject | 3 | 3 |
| Nat literal addition | 14 Ok, 1 Unsupported | 15 | 15 |
| Repeated subproblem | 5 Ok | 5 | 4 |

On arm64 macOS, the median wall times over three reference-only repetitions were 56.93 s for Init.Prelude and 0.027, 0.045, 0.549 and 0.405 s for the four controls in table order. The separate instrumentation run recorded 122.71 s for one production timing pass while other research work overlapped. This variation limits the timing comparison. Both passes measure the raw KC engine without export decoding or trace analysis. [Timing repetitions](results/baseline-repetitions.json)

The first unsupported production input, `Nat.pow.match_1`, reaches the canonical KC Nat literal restriction. The first raw rejection, `Nat.mul`, reports an unknown constant. The harness retains the prior environment after each abort. Later counts include this kind of dependency effect and cannot be interpreted as false rejections of Lean proofs. Seven sampled `Init.Prelude` successes and the target theorem `kernel_repeated_subproblem` hit the trace cap. Completed production traces covered 92.1% of sampled declarations and only 46.3% of their paired reference CPU time, below both coverage floors. All 111 completed traces agreed structurally with the reference for the checked input and fuel. [Pilot summary and censored inputs](results/pilot-summary.json)

## Hypothesis screens

The production comparison below uses the **33 completed and matched successful** `Init.Prelude` traces. The 49 additional matched production traces that ended in abort are retained separately in the aggregate data.

| Screen | Observed result |
|---|---|
| H1, median ratio and work share | Median 1.60×. No observed work in declarations with a ratio of 4× or more. |
| H2, strict-let sensitivity | Median span reduction 62.5%, above the 25% screen. |
| H3, eight workers at 0.1 barrier units | 1.49× aggregate simulated speedup, below the 2× screen. |
| H4, work on levels with a family batch of at least 128 | 1,366 of 1,087,992 nodes, or 0.13%, below the 25% screen. |
| H5, repeated closure-free calls | 72,638 repeats among 135,403 eligible calls (53.6%), including 8,471 memo hits. |

The successful production traces have a median peak frontier of 25 and a maximum of 210. The largest same-family batch was 173 nodes. Of 663,613 ASAP levels, 65.9% have width one and 89.2% have width at most two. Variable reads make up 51.6% of recorded work, so treating every node as equally expensive may substantially change the interpretation of wall-time potential. The median logical live-slot peak was 276, the maximum was 744, and the median CEK frame peak was 50. These proxies exclude the retained object graph and cache. The full Python harness peaked at approximately 676 MiB RSS. Equal-argument repeats include cheap calls and cannot be interpreted as a 53.6% work reduction. Cache sharing at a different order can also change fuel outcomes.

| Successful completed traces | Median work/span | 8 workers, flow | 8 workers, relaxed let |
|---|---:|---:|---:|
| Init.Prelude (33) | 1.60× | 1.49× | 3.66× |
| Proof irrelevance under binder (7) | 1.29× | 1.19× | 2.59× |
| Accepted inputs of the invalid control (2) | 1.67× | 1.59× | 4.53× |
| Accepted inputs of Nat literal addition (14) | 1.66× | 1.46× | 3.02× |
| Setup inputs of the repeated-subproblem stress case (4) | 1.84× | 1.63× | 3.52× |

Both schedule columns use a barrier cost of 0.1. The literal-addition and repeated-subproblem rows describe setup inputs. Their target cases were unsupported and censored, respectively.

## Dependency interpretation

The declaration-level syntactic graph has 1,777 input nodes, 8,838 edges and a span of 36 unit declaration steps. Its work/span is 49.36 and its widest ASAP level contains 289 declarations. These figures measure the input reference relation with equal declaration costs. Checking any given set of declarations in parallel would additionally have to preserve effective environments, freshness, implicit dependencies, failure handling and ordered commitment. This coarse graph reveals a different potential source of parallelism from the intra-declaration replay. Across the 33 successful traces, 124 per-item static references also appeared as runtime name probes against the initial environment, while 22 probes had no matching direct reference. No direct reference in this cohort was absent from those probes. The extra queries can include freshness and indirect lookups, so the counts identify a gap between the two inventories without giving a semantic dependency oracle.

The flow graph tracks values, observed branch selection and cache producers without adding arbitrary edges between adjacent trace events. Strict-let relaxation preserves use edges but permits evaluation to start before an initializer finishes. This can move work before an earlier abort or fuel charge, and it can change memo availability. The gap between the two schedules identifies a candidate for speculation with ordered retirement. Neither graph proves that every retained edge is necessary or that the removed edges can be discarded in a sound checker.

## Scope of the conclusion

This pilot gives a bounded negative result for direct fine-grained BSP across the completed production traces. It also finds a large sensitivity to strict-let rules and a wide syntactic declaration graph. It does not establish the attainable speedup of an equivalent runtime, a case for CUDA, or performance over Mathlib. The archive dates, literal coverage, strided sampling, trace censoring, unit operation costs, free communication and absence of a measured certificate checker all limit the claim. The next evidence required by the [research specification](SPECIFICATION.md) is a covered, stratified replication with calibrated operations and a proof of the candidate evaluator's ordered commitment.
