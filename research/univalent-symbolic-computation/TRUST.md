# Trust and repository boundaries

The canonical KC semantics and production trust boundary are documented in [calculus.md](../../doc/design/calculus.md) and [SOUNDNESS.md](../../SOUNDNESS.md). The CL shell reads Lean exports and the bridge encodes declarations. KC certification runs the reference evaluator and the shell maps its outcomes to verdicts. This study's proposed tools emit research observations without verdict authority.

| Component | Experimental trust |
|---|---|
| A and B | Ordinary Agda typing, conversion and evaluator, the reviewed definitions and formal specification, required library imports and runtime. Check conventional modules under safe mode where supported. |
| C | A/B assumptions for the shared fragment plus the explicit univalence postulate. Import its isolated module only into this control. |
| D and E | Cubical Agda typing and evaluator, including the interval, face constraints, composition, transport and Glue rules, the relevant library and runtime. Record implementation version and the exact import and primitive closure. |
| Optimization and scheduling | Untrusted candidate producers. Discoveries, representations, cache entries and proposed schedules require certification before they can justify a result. |
| Measurements | The measurement conclusions depend on the host, trace adapter, timing tools and analyzer. These tools have no role in deriving judgments. |

Report trusted source footprint and rule inventory separately. Record axioms, transitively trusted libraries, host assumptions, theorem status and reviewer prerequisites. A cubical theory theorem about one system does not automatically justify the implementation or a translation from Lean.

## Shared infrastructure with KC-BSP

At repository revision `c49f778`, [KC-BSP](../kc-bsp/) supplies a topologically ordered trace schema, analysis and scheduling in [graph.py](../kc-bsp/graph.py), and a reference-replay benchmark pattern. Its tracer, adapter and strict-let model are tied to KC. A study-local exporter can adapt completed traces to the existing graph analysis functions and store separate accounting for event costs. Leave both projects runnable independently and treat the analyzer as a replaceable research tool. The [KC-BSP restart gates](../kc-bsp/SPECIFICATION.md#restart-gates) apply to its production performance investigation. The finite-calculus controls here can proceed independently.

A future proof-producing optimizer may return a candidate and a certificate that binds its full input, output, context, observable specification, transformations and route witnesses. Validate in the theory that owns the stated judgment. Lean acceptance would use ordinary Lean evidence or require a separate sound transport theorem into Lean. No additional production rule or unchecked conversion is introduced by this design.
