# Research Mandate: Univalent Symbolic Computation

## 1. Research question

**Can computational univalence be exploited to eliminate redundant symbolic computation, enable representation-independent execution, and improve the computational efficiency of formal mathematical verification?**

A secondary research question connects this investigation to KC-BSP:

**Can equivalence-aware, massively parallel symbolic computation provide a more efficient substrate for formal mathematical verification without proportionally increasing the trusted computing base?**

## 2. Motivation

Conventional symbolic computation operates primarily on syntactic representations of mathematical objects.

Consequently, mathematically equivalent constructions may induce distinct computational workloads, even when their results could be transported between representations.

Dependent type theory provides mechanisms for reasoning about equality and transporting constructions. Homotopy Type Theory (HoTT), particularly computational interpretations of univalence through cubical type theory, may offer additional mechanisms for exploiting equivalences computationally.

We hypothesize that these mechanisms could enable:

- Elimination of redundant symbolic computations.
- Reuse of previously established computational results.
- Certified selection of computationally efficient representations.
- Representation-independent symbolic execution.
- Improved opportunities for batching and parallel execution.
- Reduced computational work in formal verification.

These are hypotheses, not established advantages.

The purpose of this research is to determine whether they hold, under what conditions, and at what cost.

## 3. Foundational principles

This research inherits Lean4Lisp's architectural priorities:

1. Soundness is a hard constraint.
2. Auditability is the primary engineering objective.
3. Computational efficiency is an optimization objective.
4. All additional trust assumptions must be explicit.
5. Experimental results must be reproducible.

The choice of mathematical foundation is itself an object of investigation.

Neither conventional dependent type theory nor HoTT shall be privileged beyond what is justified by mathematical and empirical evidence.

Do not confuse mathematical elegance with computational efficiency.

## 4. Scope

Investigate and compare:

- Simply typed lambda calculus, where useful as a control.
- Martin-Löf dependent type theory.
- Lean's dependent type theory.
- Axiomatic Homotopy Type Theory.
- Computational interpretations of univalence.
- Cubical type theory.
- Univalent parametricity.
- Proof-producing equality saturation.
- Equivalence-aware memoization.
- Certified representation transformations.
- Bulk-synchronous symbolic execution.

Where necessary, construct minimal experimental calculi rather than adopting complete existing proof assistants.

The objective is to isolate the computational consequences of particular foundational choices.

## 5. Research hypotheses

### H1 — Work elimination

Computational univalence permits the reuse of symbolic computations across equivalent representations.

The total cost of establishing equivalences, performing transport, maintaining coherence and validating results may be lower than the cost of independent recomputation.

### H2 — Representation independence

Mathematical constructions can be expressed independently of their eventual execution representations.

Computationally efficient representations can subsequently be selected according to workload and execution hardware, with correctness preserved through certified transformations.

### H3 — Distinct foundational advantage

Computational univalence provides measurable advantages over equivalent optimizations implemented using conventional dependent type theory, explicit equivalences and certified transformations.

This is a critical hypothesis.

An optimization that can be implemented equally effectively without univalence does not constitute evidence of a distinct computational advantage attributable to univalence.

### H4 — Computational sharing

Equivalence-aware execution permits greater computational sharing than purely syntactic memoization, hash-consing or conventional normalization.

### H5 — Parallelism

Equivalence-aware representation selection and symbolic computation can expose additional opportunities for bulk-synchronous and massively parallel execution.

### H6 — Trust preservation

The computational advantages of equivalence-aware execution can be realized without proportionally increasing the size, complexity or epistemic burden of the trusted computing base.

### H7 — Amortization

The cost of establishing and maintaining equivalences can be amortized across sufficiently large mathematical corpora or repeated computational workloads.

Identify the conditions under which this amortization becomes beneficial.

## 6. Research methodology

### 6.1 Establish foundational distinctions

Document the precise distinctions between:

- Judgmental equality.
- Propositional equality.
- Definitional equality.
- Type equivalence.
- Isomorphism.
- Transport.
- Computational univalence.
- Path types.
- Higher paths.
- Parametricity.
- Congruence.
- Observational equivalence.

Do not conflate propositional equality with definitional equality.

Do not assume that equivalent types are interchangeable without computational or logical consequences.

Do not assume that equivalence discovery is decidable or computationally inexpensive.

Do not assume that higher-dimensional identity structure can be represented faithfully by ordinary equivalence classes.

### 6.2 Establish a literature review

Investigate existing research in:

- Cubical type theory and its operational semantics.
- Computational univalence.
- Normalization for cubical type theories.
- Univalent parametricity.
- Automatic transport of programs and proofs.
- Proof reuse across equivalent representations.
- Verified representation transformations.
- Proof-producing equality saturation.
- Dependently typed e-graphs.
- Typed graph reduction.
- Interaction nets.
- Parallel symbolic computation.
- Certified computation and proof certificates.

Initial literature should include:

- *Cubical Type Theory: A Constructive Interpretation of the Univalence Axiom.*
- *Equivalences for Free: Univalent Parametricity for Effective Transport.*
- *Normalization for Cubical Type Theory.*
- *egg: Fast and Extensible Equality Saturation.*

Verify all bibliographic references against primary sources.

Distinguish established mathematical results, demonstrated implementations, experimental observations and speculative proposals.

Identify existing implementations before proposing new ones.

### 6.3 Establish experimental controls

Implement or adopt comparable execution environments supporting:

A. Conventional dependent type theory without equivalence-aware optimization.

B. Conventional dependent type theory with explicit certified equivalences and transport.

C. Axiomatic univalence, where applicable.

D. Computational univalence through an appropriate cubical calculus.

E. Computational univalence combined with equivalence-aware symbolic optimization.

Comparisons between A and E alone are insufficient.

Comparisons between B and D/E are essential to isolate any computational advantage specifically attributable to univalence.

Keep execution strategies, representation choices and optimization budgets comparable wherever possible.

### 6.4 Investigate minimal workloads

Begin with mathematical constructions whose equivalences are well understood:

- Unary and binary natural numbers.
- Alternative encodings of finite types.
- Products and structurally equivalent nested products.
- Alternative representations of finite maps.
- Lists and length-indexed vectors, under appropriate equivalences.
- Alternative representations of finite algebraic structures.
- Symbolic expressions with certified algebraic transformations.

Include examples involving nontrivial automorphisms and higher paths.

Investigate cases where different equivalences between the same types induce different transports.

Do not assume that a canonical representative of a type equivalence class is sufficient to preserve computational meaning.

### 6.5 Investigate equivalence-aware execution

Explore computational mechanisms for:

- Certified transport of results.
- Equivalence-aware caching.
- Computational sharing across representations.
- Cost-based representative selection.
- Certified representation switching.
- Typed equality saturation.
- Proof-producing symbolic rewriting.
- Reuse of validated normalization results.

Investigate whether equivalences themselves should be represented as first-class computational objects.

Such objects may need to carry:

- Source and target types.
- Forward and inverse transformations.
- Evidence of equivalence.
- Computational costs.
- Composition information.
- Coherence obligations.
- Provenance.
- Applicable transport operations.

This is an exploratory design space, not a mandated architecture.

### 6.6 Investigate computational geometry

For each experimental calculus and execution strategy, characterize the computational dependency graph induced by evaluation and verification.

Measure:

- Total computational work.
- Critical-path length.
- Average and maximum frontier width.
- Computational duplication.
- Available sharing.
- Reduction dependencies.
- Operation homogeneity.
- Memory locality.
- Allocation pressure.
- Transport-induced dependencies.

Determine whether equivalence-aware computation reduces work, shortens the critical path, exposes parallelism or merely redistributes computational complexity.

Coordinate with KC-BSP where appropriate.

## 7. Computational cost model

Use the work–span model as an initial abstraction:

\[
T_P \geq \max\left(\frac{W}{P},D\right)
\]

Where:

- \(W\) is total computational work.
- \(P\) is the available processing capacity.
- \(D\) is the critical dependency path.

For equivalence-aware execution, explicitly account for:

\[
W_{\mathrm{total}} =
W_{\mathrm{eval}} +
W_{\mathrm{equiv}} +
W_{\mathrm{transport}} +
W_{\mathrm{coherence}} +
W_{\mathrm{validation}} +
W_{\mathrm{management}}
\]

The cost of discovering, establishing, storing and validating equivalences must not be hidden.

Distinguish:

- One-time costs.
- Recurring costs.
- Amortized costs.
- Runtime costs.
- Verification costs.
- Memory costs.
- Trusted implementation complexity.

A reduction in evaluation work does not establish a computational advantage if the displaced work reappears elsewhere.

## 8. Mathematical obligations

For every proposed optimization or execution model, identify the associated mathematical obligations.

At minimum, investigate:

- Type preservation.
- Soundness preservation.
- Semantic preservation.
- Correctness of transport.
- Coherence of composed transformations.
- Preservation of observational behavior.
- Normalization properties.
- Decidability of required judgments.
- Schedule independence where applicable.
- Failure containment.

For a suitable equivalence \(e:A\simeq B\), a dependent construction \(F\), and the path induced by computational univalence, investigate the correctness and computational cost of:

\[
\operatorname{transport}_{F}(\operatorname{ua}(e),x)
\]

The existence of a transport operation does not establish that it is computationally preferable to recomputation.

The research must establish when transport is correct, available and advantageous.

Do not treat differential testing as a substitute for mathematical proof.

Where formal proofs are unavailable, explicitly document the outstanding obligations.

## 9. Trusted computing base

Every experiment must identify its trust boundary.

Document:

- Trusted logical rules.
- Trusted evaluation rules.
- Trusted representation transformations.
- Trusted equivalence-checking mechanisms.
- Trusted transport operations.
- Trusted runtime assumptions.
- Trusted external libraries.
- Unverified mathematical assumptions.

Prefer architectures in which expensive optimization, equivalence discovery and representation selection remain outside the trusted computing base.

Investigate whether these components can produce independently checkable certificates.

A failure in an untrusted optimization component must not permit an invalid mathematical judgment to be accepted.

Measure both trusted code size and conceptual complexity.

A smaller implementation is not necessarily more auditable if it relies on substantially more sophisticated mathematics.

## 10. Experimental metrics

Every benchmark should report, where applicable:

| Metric | Purpose |
|---|---|
| Wall-clock execution time | Practical computational performance |
| Total reduction steps | Abstract computational work |
| Critical-path length | Sequential dependency constraints |
| Available parallelism | Potential hardware scalability |
| Cache hit rate | Computational reuse |
| Transport cost | Cost of exploiting equivalence |
| Equivalence establishment cost | Foundational overhead |
| Coherence cost | Higher-dimensional bookkeeping |
| Memory consumption | Resource efficiency |
| Certificate size | Verification overhead |
| Certificate-checking time | Cost of independent validation |
| Trusted code size | Trust surface |
| Trusted rule count | Semantic complexity |
| Outstanding proof obligations | Unresolved correctness assumptions |

Compare both cold-cache and warm-cache execution.

Investigate workload sizes at which equivalence-aware execution breaks even with conventional computation.

Report unfavorable results as prominently as favorable ones.

## 11. Relationship to KC-BSP

This research and KC-BSP investigate complementary questions.

KC-BSP investigates whether symbolic computations can be executed concurrently.

This research investigates whether symbolic computations can be avoided, shared or transformed through certified equivalences.

The two research programmes should share infrastructure where appropriate:

- Computational dependency tracing.
- Work–span analysis.
- Benchmarking infrastructure.
- Symbolic representation formats.
- Execution simulators.
- Differential testing.
- Certificate validation.

Do not make either programme dependent on the success of the other.

Do not modify the canonical KC semantics to accommodate speculative research.

Do not require univalence or cubical type theory for KC-BSP.

GPU implementation is not an initial objective of this mandate.

## 12. Relationship to Lean4Lisp

Lean4Lisp remains an independent checker for Lean's existing type theory.

This research must not silently substitute another mathematical foundation for Lean's foundation.

Any proposed translation of Lean judgments into another calculus must explicitly establish the conditions under which acceptance in the target calculus justifies acceptance of the original Lean judgment.

Investigate compatibility issues involving:

- Lean's proof-irrelevant `Prop`.
- Universe hierarchies.
- Inductive and recursive definitions.
- Quotient types.
- Classical axioms.
- Definitional equality.
- Reduction behavior.

A successful experimental cubical checker does not, by itself, constitute a sound Lean checker.

Foundational compatibility is a separate research problem.

## 13. Initial milestones

### M0 — Research foundations

Produce a verified literature review, precise terminology, falsifiable hypotheses and a map of existing implementations.

### M1 — Experimental baseline

Establish minimal comparable calculi and reproducible symbolic workloads.

### M2 — Computational transport

Demonstrate and measure certified transport across known equivalent representations.

Compare against explicit transport in conventional dependent type theory.

### M3 — Equivalence-aware sharing

Investigate whether computational results can be reused across representations at a net computational benefit.

Establish break-even points and counterexamples.

### M4 — Representation selection

Investigate certified selection of computational representations according to an explicit cost model.

### M5 — Computational geometry

Measure the effects of equivalence-aware computation on total work, critical paths and available parallelism.

### M6 — Trust analysis

Characterize the mathematical and implementation complexity introduced by each approach.

Investigate independently checkable certificates.

### M7 — Synthesis

Produce an evidence-based assessment of whether computational univalence offers meaningful and distinctive advantages for symbolic computation and formal verification.

## 14. Research artifacts

Maintain the research within this directory.

Suggested structure:

- `MANDATE.md`
- `HYPOTHESES.md`
- `RELATED-WORK.md`
- `FOUNDATIONS.md`
- `SEMANTICS.md`
- `COST-MODEL.md`
- `PROOF-OBLIGATIONS.md`
- `TRUST.md`
- `EXPERIMENTS.md`
- `RESULTS.md`
- `CONCLUSIONS.md`
- `calculi/`
- `benchmarks/`
- `experiments/`
- `analysis/`

Follow existing repository conventions where they supersede this suggested structure.

Record the source code, configuration, hardware, random seeds and execution commands necessary to reproduce experiments.

Maintain a clear distinction between experimental artifacts and trusted production components.

## 15. Non-goals

- Replacing Lean's mathematical foundation.
- Rewriting the canonical KC kernel.
- Building a general-purpose HoTT proof assistant.
- Implementing a complete cubical language prematurely.
- Demonstrating GPU acceleration before establishing computational benefit.
- Treating all mathematically equivalent representations as computationally interchangeable.
- Developing optimizations whose benefits cannot be isolated experimentally.
- Confirming the research hypotheses at the expense of scientific rigor.

## 16. Initial agent instructions

Before implementing anything:

1. Examine the repository architecture and existing research mandates.
2. Identify reusable infrastructure and potential overlap with KC-BSP.
3. Establish the relevant mathematical distinctions.
4. Conduct the literature review.
5. Identify the smallest experimental calculus capable of testing the central hypotheses.
6. Design controlled experiments that isolate the contribution of computational univalence.
7. Specify the mathematical obligations and trust assumptions.
8. Define reproducible baselines and falsification criteria.

Prefer small, decisive experiments over ambitious implementations.

Do not introduce a foundational mechanism merely because it is mathematically interesting.

Challenge the premise of the research whenever warranted by evidence.

## 17. Success criteria

The research is successful when it produces an empirically and mathematically defensible answer to the following questions:

- Does computational univalence reduce the total work required for symbolic computation?
- Under what conditions does certified transport outperform recomputation?
- Which advantages are genuinely attributable to univalence rather than conventional equivalence-based optimization?
- Does equivalence-aware computation expose additional opportunities for parallel execution?
- What is the corresponding increase in logical and implementation complexity?
- Can these advantages be realized while preserving Lean4Lisp's commitment to auditability?
- Are there identifiable workload classes for which a different mathematical foundation provides a meaningful computational advantage?

A negative answer to any or all of these questions constitutes a legitimate research outcome.

The objective is discovery, not confirmation.

**Do not optimize for the elegance of the foundation. Optimize for the amount of justified mathematical computation obtainable per unit of computational work and trusted complexity.**
