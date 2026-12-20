# Lean4Lisp Product & Action Roadmap (`TODO/`)

Created: 2026-12-20.

This folder records the productization tracks emerging from Lean4Lisp's architectural evaluation, the `OP-7` Foundational Census (`no-natop` / `no-k-iota` / `no-proof-irrel` / `no-struct-eta` / `no-unit-eta`), the `OP-9` No-Trusted-Prelude exploit analysis (`/tmp/EXPLOIT-LEAN.md`), and the `OP-1..OP-3` Certified Comprehension suite.

## Tracks in This Folder

1. [**Product Angle #2 (Core): Certified Foundational Badge, Choke-Point & Cross-Assistant Portability Analyzer**](./01-foundational-portability-and-census-product.md)
   - Evolves `lean4lisp census` (`OP-7`) + `opaque-slice` (`OP-1`) from a diagnostic script into an end-to-end **Foundational Footprint & Proof-Portability Product** for HoTT / Univalent Foundations (`research/univalent-symbolic-computation`), Rocq, Cubical Agda, and Dedukti/Lambdapi.
   - Turns "52,666 declarations fail without `K`" into **"shim these exact 7 root chokepoints and seal these 14 opaque boundaries to make the slice 100% HoTT/K-free."**

2. [**Product Angle #2 (Ecosystem & AI-Verifier Wedge): Certified Referee's Microscope & Zero-Trust AI Proof Grader**](./02-referee-microscope-and-ai-verifier-product.md)
   - Packages `build/kc-interp` + `referee-packet` (`OP-2`) + `check-spec` (`OP-3`) + `census` (`OP-7`) + `no-trusted-prelude` (`OP-9`) into a standalone **zero-Lean-dependency C11 audit appliance** for:
     - **AI Formal-Math Benchmark & Contest Graders** (PutnamBench, MiniF2F, FrontierMath, Kimina, SafeVerify) where prelude/replay/definition spoofing breaks stock verifiers, and
     - **Journal Editorial & Mathematical Peer Review** of large AI-assisted formalizations (`grh-lean`-scale proofs).
