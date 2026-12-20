# Lean4Lisp Product & Action Roadmap (`TODO/`)

Created: 2026-12-20.

This folder records the productization tracks emerging from Lean4Lisp's architectural evaluation, the `OP-7` Foundational Census (`no-natop` / `no-k-iota` / `no-proof-irrel` / `no-struct-eta` / `no-unit-eta`), the `OP-9` No-Trusted-Prelude exploit analysis (`/tmp/EXPLOIT-LEAN.md`), and the `OP-1..OP-3` Certified Comprehension suite.

## Tracks in This Folder

0. [**Primary Focus & North Star: Pure-Lisp Self-Bootstrapped KC → Native x86-64 Static ELF Compiler**](./03-self-bootstrapped-kc-x86-compiler.md)
   - Writes the AOT compiler (`compiler/*.kc`) in 100% pure KC-Lisp, bootstrapped from the 433-LOC `kc/ref/interp.lisp`, emitting standalone Linux x86-64 static ELF64 binaries directly (zero C, zero `libc`, zero LLVM, zero Rust/Rattle, zero CakeML/CompCert).
   - Achieves a bit-for-bit self-hosting fixed point (`SHA256(kc-cc-1) == SHA256(kc-cc-2)`), compiles `kernel/*.kc` natively for Arena `⏱️` (`Ginstr / 6.0`), and retires the unverified `kc/ref/interp.c`.

1. [**Product Angle #2 (Core): Certified Foundational Badge, Choke-Point & Cross-Assistant Portability Analyzer**](./01-foundational-portability-and-census-product.md)
   - Evolves `lean4lisp census` (`OP-7`) + `opaque-slice` (`OP-1`) from a diagnostic script into an end-to-end **Foundational Footprint & Proof-Portability Product** for HoTT / Univalent Foundations (`research/univalent-symbolic-computation`), Rocq, Cubical Agda, and Dedukti/Lambdapi.
   - Turns "52,666 declarations fail without `K`" into **"shim these exact 7 root chokepoints and seal these 14 opaque boundaries to make the slice 100% HoTT/K-free."**

2. [**Product Angle #2 (Ecosystem & AI-Verifier Wedge): Certified Referee's Microscope & Zero-Trust AI Proof Grader**](./02-referee-microscope-and-ai-verifier-product.md)
   - Packages `build/kc-interp` + `referee-packet` (`OP-2`) + `check-spec` (`OP-3`) + `census` (`OP-7`) + `no-trusted-prelude` (`OP-9`) into a standalone **zero-Lean-dependency C11 audit appliance** for:
     - **AI Formal-Math Benchmark & Contest Graders** (PutnamBench, MiniF2F, FrontierMath, Kimina, SafeVerify) where prelude/replay/definition spoofing breaks stock verifiers, and
     - **Journal Editorial & Mathematical Peer Review** of large AI-assisted formalizations (`grh-lean`-scale proofs).
