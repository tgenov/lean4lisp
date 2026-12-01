# Cost and dependency model

For P interchangeable unit-speed workers with dependency-constrained tasks, the work–span lower bound is max(W/P, D), with W the summed work and D the weighted longest path. The simulator adds barriers. Weighting all nodes equally is an explicit model whose validity must be assessed against observed operation costs.

| Component | Charge to record |
|---|---|
| Evaluation | Native operand and term reduction, including recomputation after a miss. |
| Equivalence | Discovery/search separately from proof construction and initial admission. Record supplied equivalence construction as setup, even when no discovery is attempted. |
| Transport | Source-to-representative conversions, fiber transport and conversion back to the requested representation. |
| Coherence | Composition, comparison or construction of route witnesses and dependent compatibility evidence. |
| Validation | Independent proof/certificate replay and binding checked evidence to the exact request and context. |
| Management | Cache key construction, lookup, allocation, eviction, synchronization and serialization. |

Attribute each event to one category. Report phase sums and whole-process wall time so overlap and measurement overhead remain visible. Record live bytes, peak RSS, allocations, cache accesses, certificate bytes and source/proof construction time separately. Mark absent metrics as unavailable. A counter for primitive reductions does not cover allocation or external proof checking.

For N requests in a uniform no-eviction regime, let S be one-time setup, R baseline inclusive cost per request, M recurring request overhead, H incremental hit cost, C incremental miss cost, and h the hit fraction. The estimated net saving is N times (R − M − hH − (1 − h)C) minus S. Break-even requires positive per-request savings and N large enough to cover S. Use measured per-request sums when h, operand sizes or validation costs vary with N. Show cold and warm crossover curves, including zero saving.

Build traces with argument, guard, transport witness, route validation, cache producer, and scheduler-order edges. Use the KC-BSP node format through a study-local adapter. Reuse the flow analyzer and unit-task barrier simulator while leaving KC-specific strict-let relaxation out of the comparison. Record average and peak frontier width, width distribution, homogeneous batches, span, duplicated operations and live slots as a proxy for locality. Measure locality and allocation separately where counters are available. Avoid interpreting an offline DAG whose tasks include successful observed cache hits as a proof about parallel memo availability.
