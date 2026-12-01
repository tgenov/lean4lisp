# Research mandate: KC-BSP

## Research question

Can dependent type checking be reformulated as bulk-synchronous symbolic computation, enabling massively parallel verification without proportionally increasing the trusted computing base?

## Context

Lean4Lisp implements an independently auditable Lean proof checker using a minimal computational calculus, KC.

The primary architectural objective is auditability, subject to soundness as a hard constraint. Performance improvements must not compromise these objectives.

We hypothesize that conventional recursive, demand-driven evaluation obscures computational parallelism that could be exploited by an offline verification engine.

## Objective

Establish the empirical and theoretical foundations for an alternative bulk-synchronous execution model for KC.

This is a research project, not a GPU port.

## Constraints

- Preserve the existing canonical KC semantics.
- Do not modify the trusted kernel merely to facilitate instrumentation.
- Keep experimental components outside the canonical trust boundary.
- Do not assume parallelism exists; measure it.
- Distinguish syntactic dependencies, semantic dependencies and incidental evaluation order.
- Distinguish soundness, completeness, termination and performance.
- Do not treat differential testing as a proof of semantic equivalence.
- Retain negative experimental results.
- Make all benchmarks reproducible.

## Initial work

1. Examine the existing KC semantics, interpreter, compiler and kernel architecture.

2. Establish a reproducible performance baseline using representative proof-checking workloads.

3. Design an instrumented execution backend capable of recording computational obligations, their dependencies, operation types and resource consumption.

4. Develop an offline computational graph analyzer that estimates:
   - Total work.
   - Critical-path length.
   - Available parallelism.
   - Frontier-width distributions.
   - Operation homogeneity.
   - Memory pressure.
   - Redundant computations.

5. Investigate the extent to which dependencies observed during sequential execution are inherent to the computation rather than artifacts of its evaluation strategy.

6. Implement an idealized parallel scheduling simulator supporting arbitrary processor counts and configurable synchronization costs.

7. Propose a minimal bulk-synchronous abstract machine for KC. Describe its operational semantics and mathematical proof obligations before implementing it.

8. Establish criteria for determining whether multicore or GPU acceleration is justified by the observed workloads.

## Deliverables

Create an isolated research workspace under `research/kc-bsp/`.

Produce:

- A research specification.
- A literature review.
- Explicit, falsifiable hypotheses.
- An instrumentation design.
- Reproducible baseline benchmarks.
- A computational dependency graph analyzer.
- A parallelism simulator.
- An initial experimental report.

## Non-goals

Do not implement CUDA yet.

Do not redesign dependent type theory.

Do not introduce another general-purpose programming language.

Do not optimize the reference interpreter at the expense of auditability.

## Success criterion

The first milestone is successful when we can make an empirically defensible statement about the amount, distribution and nature of exploitable parallelism in real Lean proof-checking workloads.

A demonstrated absence of sufficient parallelism is an equally legitimate research outcome.

Proceed scientifically. The objective is discovery, not confirmation of the hypothesis.
