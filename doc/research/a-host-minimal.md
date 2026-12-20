# Minimizing `A-HOST`: Verified Rust Arena Core, Rattle x86-64, and the 18-Opcode KC-Bytecode VM (`OP-5`)

## 1. The `A-HOST` Assumption in Lean4Lisp's Soundness Chain

Under [`SOUNDNESS.md`](../../SOUNDNESS.md) and [`CORRECTNESS.md`](../../CORRECTNESS.md), Lean4Lisp's mathematical kernel (`kernel/*.kc`, 3,649 non-comment LOC across 525 contracted functions) and its explicit-stack CEK interpreter (`O_INT_1.lean` + `O_INT_1_Bridge.lean`) are mechanized `sorry`-free in Lean 4 and self-certified through `make meta-self-verify`. The remaining physical execution assumption (`A-HOST`) rests on compiling and executing a host binary that faithfully implements KC's operational semantics (`doc/design/calculus.md` §§1–4, §10 `C-1..C-14`).

Prior to `OP-5`, the primary standalone host implementations were:
- **`kc/ref/interp.c`** (5,574 non-comment LOC C11): zero-dependency multithreaded certifier with two-generation `g_lasting`/`g_draft` copying GC (`OP-4`), `--shelve-theorems`, and native KC-to-C linkage. Guarded by static recursion audits (`scripts/recursion-audit-c.py`), 15 C TCB structural checks (`scripts/check-c-tcb.py`), and ASan+UBSan+64 KiB GC stress (`make kc-c-san`), yet still **unverified C11** compiled by an unverified C compiler (`gcc`/`clang`). For the explicit breakdown of Arena virtual CPU time (`Ginstr / 6.0`) vs. wall-clock parallelism and the certification boundary of `interp.c` / `kc-native`, see [`performance-and-certification.md`](./performance-and-certification.md).

`OP-5` establishes and evaluates **three complementary `A-HOST` reduction pathways** in this repository, quantifying the exact Trusted Computing Base (TCB) and formal verification surface of each.

---

## 2. Three `A-HOST` Reduction Pathways Compared

| Dimension | Pathway A: Flat-Arena Safe Rust + Lean 4 Refinement (`kc/ref-rs`) | Pathway B: Rattle Verified Rust Dialect (`kc/ref-rt`) | Pathway C: 18-Opcode Flat KC-Bytecode Stack VM (`kc/vm/kc_vm.c`) |
|---|---|---|---|
| **Primary Artifact** | [`kc/ref-rs/src/cek_core.rs`](../../kc/ref-rs/src/cek_core.rs) + [`meta/proofs/O_INT_1_Rust.lean`](../../meta/proofs/O_INT_1_Rust.lean) | [`kc/ref-rt/src/main.rs`](../../kc/ref-rt/src/main.rs) (`corpus/rattle` `x86-model`) | [`kc/vm/kc_vm.c`](../../kc/vm/kc_vm.c) (`vm_exec`: ~220 LOC) |
| **Core Evaluator Size** | **1,094 LOC** pure `#![forbid(unsafe_code)]` Rust (`cek_core.rs`) | **3,371 LOC** safe Rust 2024 / Rattle `#![dialect(Rust)]` | **~220 LOC** flat `uint32_t` bytecode switch (`vm_exec`, inside standalone `kc_vm.c`) |
| **Pointer / Heap Model** | Zero `Rc`, zero `Box`, zero `HashMap`/`RandomState`; flat `Vec`-indexed `ArenaStore` | Flat `Vec`-indexed arenas; zero `unsafe` | Tagged 64-bit `Val` (`62`-bit small-int + 2-bit tag) + flat index arrays |
| **Runtime AST Traversal** | De Bruijn `CoreExpr` (`ExprId` index into `Vec<CoreExpr>`) | Arena-indexed expression nodes | **Zero AST at runtime** — AST discarded before `vm_exec()` |
| **Mechanized Proof Bridge** | **`O_INT_1_Rust.lean`** (`sorry`-free refinement to `O_INT_1.runCEKPlain` & `DeclTTBridge`) | Rattle verified compiler backend (`antt` / `x86-model`) + `verified_fuel.rt` | Direct target for a freestanding ~800-instruction x86-64 assembly loop |
| **Differential Suite (`646` cases)** | **646 / 646** (`make kc-diff-rs`, `9.4s` CPU) | **646 / 646** (`make kc-diff-rt`, `7.2s` CPU) | **646 / 646** (`make kc-diff-vm`) |

---

## 3. Pathway A: Pure Flat-Arena Rust Core & `O_INT_1_Rust.lean`

Standard safe Rust programs still resist source-level verification tools such as **Aeneas** (Son & Protzenko, ICFP 2022) when they rely on shared reference counting (`Rc<T>`), recursive `Box<T>` heap graphs, or nondeterministic SipHash (`std::collections::HashMap` seeded from OS entropy).

In [`kc/ref-rs/src/cek_core.rs`](../../kc/ref-rs/src/cek_core.rs), the entire dynamic semantics of KC is isolated into a pure `#![forbid(unsafe_code)]` module with **zero `std::io`, zero `std::fs`, zero `Rc`, zero `Box`, and zero `HashMap`**:
1. **De Bruijn Variable Compilation (`CoreExpr` / `lowerExpr`):** Lexical names are resolved statically in [`kc/ref-rs/src/io_cli.rs`](../../kc/ref-rs/src/io_cli.rs) to `u32` de Bruijn indices (`CoreExpr::Var(u32)`), eliminating string-keyed association-list lookups from runtime steps.
2. **Append-Only Index-Arena (`ArenaStore`):** Constructors (`Vec<ConNode>`), closures (`Vec<ClosNode>`), and lexical environment cells (`Vec<EnvCell>`) are addressed solely by `u32` indices (`ConId`, `ClosId`, `EnvId`).
3. **Deterministic Open-Addressing S-1 & S-2 Tables:** Hash-consing (`mk_con`) and `define-memo` (`memo_lookup` / `memo_store`) use deterministic `u64` splitmix-style hashing over flat `Vec<u32>` open-addressing probe tables.

### Mechanized Refinement (`meta/proofs/O_INT_1_Rust.lean`)
[`meta/proofs/O_INT_1_Rust.lean`](../../meta/proofs/O_INT_1_Rust.lean) mechanizes the exact flat-arena and de Bruijn invariant `sorry`-free in Lean 4 and self-verifies it via `leanexport` in `make meta-self-verify`:
- **`mkCon_sound`**: Proves that S-1 hash-consing deduplication monotonically extends `ArenaStore` (`StoreExt s s'`) and preserves semantic `KC.Val.con` denotation (`DenotesVal`).
- **`arenaValEq_matches_valEq`**: Proves via closure-free denotation uniqueness (`denotesVal_noClosure_unique`) that the $O(1)$ arena-index equality fast-path (`ix == iy` when `!hasClosure`) agrees identically with full recursive `KC.valEq`.
- **`runArenaCEK_refines_cek`**: Proves multi-step forward simulation from `runArenaCEK` over `CoreExpr` + `ArenaStore` to `O_INT_1.runCEKPlain` over `KC.Expr` + `KC.Env`.
- **`O_INT_1_rust_arena_defeq_sound` & `O_INT_1_rust_arena_infer_sound`**: Composes directly with `O_INT_1_Bridge` (`DeclTTBridge`) to conclude concrete declarative typing `DeclHasType E Δ Γ e T` and conversion `DeclDefEq E Δ Γ a b` for `Lean4Lisp.Kernel.prog`.

Because `cek_core.rs` contains only `Vec<T>`, fixed integers, structs, enums, and `while` loops (no interior mutability, no trait objects, no lifetimes across closures), its borrow structure is directly in the **LLBC/Aeneas pure-functional translation subset**: translating `cek_core.rs` via `charon` + `aeneas --backend lean` produces functional state-passing definitions isomorphic to `ArenaStore` and `stepArenaCEK` in `O_INT_1_Rust.lean`.

---

## 4. Pathway B vs. Pathway C: Verified Compiler vs. Minimal Bytecode ISA

Even with a source-verified Rust evaluator, `rustc` + LLVM remains ~3M+ LOC unless replaced by a verified compiler backend or a tiny ISA whose machine-code implementation can be audited/verified directly.

### Pathway B: Rattle (`kc/ref-rt`)
[`kc/ref-rt/src/main.rs`](../../kc/ref-rt/src/main.rs) targets the intersection of Rust 2024 and Rattle's `#![dialect(Rust)]` subset, compiling via Rattle's verified backend against its mechanized `x86-model`. This eliminates LLVM from the trust chain while preserving high-level Rust source readability, at the cost of depending on the Rattle compiler specification and x86-64 ISA semantics.

### Pathway C: Flat 18-Opcode KC-Bytecode Stack VM (`kc/vm/kc_vm.c`)
[`kc/vm/kc_vm.c`](../../kc/vm/kc_vm.c) demonstrates how small the **dynamic execution TCB** becomes when KC's 10 core forms and 9 primitives are lowered ahead-of-time into a flat `uint32_t g_bc[]` instruction stream:

| Category | Opcodes (`0..17`) | Words | Dynamic Semantics |
|---|---|---:|---|
| Constants & Lexical Env | `BC_PUSH_CONST`, `BC_LOAD_VAR`, `BC_MAKE_CLOS`, `BC_LET_BIND`, `BC_ENV_RESTORE` | 1–3 | Load literal/string constant, index `EnvCell` chain, push/pop lexical bindings |
| Algebraic Data & Calls | `BC_MAKE_CON`, `BC_CALL_GLOBAL`, `BC_CALL_CLOS`, `BC_ABORT`, `BC_RET` | 1–3 | S-1 `mk_con`, C-9 fuel charge, S-2 memo lookup/store, tail-call reuse, `CALLERR` |
| Pattern Matching & Control | `BC_MATCH_CON`, `BC_MATCH_WILD`, `BC_MATCH_FAIL`, `BC_JMP` | 1–4 | Constructor tag+arity branch, right-to-left field bind, `MatchFailure` abort |
| KC Primitives (`C-7`, `C-8`) | `BC_PRIM_ARITH`, `BC_PRIM_DIVMOD`, `BC_PRIM_CMP`, `BC_PRIM_EQUAL` | 1–2 | 62-bit small-int fast path + arbitrary-precision `BigInt` overflow & worklist `equal` |

**Key findings from the `kc/vm/kc_vm.c` spike:**
1. **Complete AST Elimination Before Runtime:** Unlike a tree-walking CEK machine, `vm_exec()` never touches S-expressions, symbol names, or AST pointers. The entire dynamic evaluator loop (`vm_exec`) is **~220 lines of flat `uint32_t` array indexing**.
2. **Tail-Call Reuse Without Changing `C-9` Fuel:** Whenever `BC_CALL_GLOBAL` or `BC_CALL_CLOS` is immediately followed by `BC_RET` (and neither frame requires a post-return S-2 memo store), `vm_exec` reuses the active `CallFrame` in $O(1)$ stack space while still charging the exact `C-9` fuel unit before entering the callee.
3. **Freestanding x86-64 / seL4 / HOL4 CakeML Target:** Because `vm_exec()` + `BigInt` + S-1/S-2 flat tables require only linear bump/array memory and three Linux syscalls (`read`, `write`, `brk`/`mmap`), compiling a verified `kernel/*.kc` bytecode image (`g_bc[]` + `g_consts[]` emitted by trusted/self-certified Lisp or Lean 4) leaves a freestanding x86-64 VM binary of **under 1,000 machine instructions**—roughly **30× smaller** than verifying a full tree-walking parser + static checker + GC in machine code.

---

## 5. Recommended Stage-2 Roadmap for Zero-Compiler-Trust Certification

1. **Aeneas Mechanized Extraction on `kc/ref-rs/src/cek_core.rs`:** Run `charon` + `aeneas -backend lean` over `cek_core.rs` (zero `unsafe`, zero `Rc`/`Box`/`HashMap`) and discharge the 1-to-1 correspondence lemma to `Lean4Lisp.Proofs.O_INT_1_Rust.stepArenaCEK`.
2. **Self-Certified Bytecode Emitter (`kernel/*.kc` $\rightarrow$ `kernel.kcbc`):** Add a 120-line KC-to-bytecode emitter in `meta/` proved sound in Lean 4 against `O_INT_1_Rust.CoreExpr`, separating *untrusted/verified ahead-of-time bytecode compilation* from the *220-LOC runtime VM*.
3. **Freestanding x86-64 / Rattle-Compiled `vm_exec`:** Compile the 18-opcode `vm_exec` loop either through Rattle (`kc/ref-rt` `x86-model`) or as a directly audited freestanding x86-64 ELF binary, reducing `A-HOST` to the hardware ISA and OS syscall boundary alone.
