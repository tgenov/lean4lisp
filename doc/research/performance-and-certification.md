# Performance Metrics vs. Formal Certification Boundaries

Created: 2026-12-20.
Related: [`a-host-minimal.md`](./a-host-minimal.md), [`../proofs/O-INT.md`](../proofs/O-INT.md), [`../../SOUNDNESS.md`](../../SOUNDNESS.md), [`../../CORRECTNESS.md`](../../CORRECTNESS.md).

---

## 1. Arena Virtual CPU Time (`Ginstr / 6.0`) vs. Real-World Wall-Clock Time

When benchmarking Lean 4 checkers, two fundamentally different performance metrics are often conflated:

1. **Lean Kernel Arena Headline Metric (`⏱️`, Virtual CPU Time):**
   - Arena measures **total retired CPU instructions** across the entire process tree on the `mathlib` test case and divides by a fixed rate of **`6.0 Ginstr/s`** (`virtual_cpu_sec = instructions / 6.0e9`).
   - Wall-clock time is only shown in the hover tooltip; parallel speedup across CPU cores **does not improve the `⏱️` column**.
   - In fact, adding threads (`--jobs N --shelve-theorems`) typically **regresses** Arena's `⏱️` metric because:
     - Per-worker memo tables (`infer`, `whnf`, `defeq`) start cold and duplicate work that a single shared warm table would compute once.
     - Mutex/condvar synchronization, job-queue management, and per-worker arena resets add retired instructions that do not exist at `--jobs 1`.
2. **Real-World Developer / CI Wall-Clock Time:**
   - Humans and CI runners pay wall-clock seconds, not retired instruction counts.
   - Multi-threading (`--jobs 16 --shelve-theorems`) gives large wall-clock speedups on theorem-heavy exports (`Init`, `Mathlib`, `grh-main`) and multi-variant sweeps (`ndjson-fast census`, `port-plan`, `badge`).

### Optimization Impact Matrix

| Optimization Category | Arena `⏱️` (`Ginstr / 6.0`) | Wall-Clock Time | Peak RSS |
|---|---:|---:|---:|
| **Parallelism (`--jobs N`, pthreads, work-stealing)** | **Neutral / Worse** *(extra sync + fragmented caches)* | **Much Better** *(scales with cores)* | Worse *(per-worker arenas)* |
| **Algorithmic wins (`proj-congr`, `defeq` fast paths, better memo hit rate)** | **Much Better** | **Much Better** | Better / Neutral |
| **Compiled code vs. tree-walking CEK (`kc-native` / bytecode VM vs. `kc-interp`)** | **Much Better (~10–20× fewer instrs)** | **Much Better** | Better |
| **Dense-array NDJSON reader (`rd_fast`) vs. AVL tree index** | **Much Better** | **Much Better** | Better |
| **Pure C11 CLI tools (`ndjson-fast` vs. Python scripts)** | **Much Better (~50× fewer instrs)** | **Much Better** | Much Better |

### Benchmarking Rule of Thumb

- **Targeting Arena `⏱️`:** Always run with **`--jobs 1`** and measure with hardware instruction counters:
  ```sh
  perf stat -e instructions,cycles,cache-misses ./build/kc-native --check-export FILE.ndjson --jobs 1
  ```
  Do **not** spend time tuning thread-pool scheduling or `--jobs N` to move the Arena `⏱️` column. Note that [`scripts/arena-kc-c.sh`](../../scripts/arena-kc-c.sh) defaults `KC_ARENA_JOBS=4` for wall-clock responsiveness; set `KC_ARENA_JOBS=1` when profiling for Arena's virtual CPU time.
- **Targeting interactive / CI throughput** (`port-plan`, `census`, `badge`, `referee-packet`, GRH slicing): Use `--jobs $(nproc) --shelve-theorems`.

---

## 2. Honest Trust & Certification Status of `kc/ref/interp.c` and `kc-native`

A second crucial distinction is **speed vs. formal certification**. `kc/ref/interp.c` and `kc-native` provide Lean4Lisp's largest instruction-count and wall-clock gains, **but neither is formally certified (mechanized)**:

| Engine / Artifact | LOC (approx.) | Speed Profile | Formal Certification Status | Remaining Unverified TCB |
|---|---:|---|---|---|
| **Kernel specification (`kernel/*.kc`)** | 3,649–4,277 | — *(abstract KC)* | **Mechanized (`sorry`-free in Lean 4)** (`O_CORE`, `O_IND`, `O_NEST_1`, `O_LVL_1_2`, `O_SUB_1_2_3`, `O_LIT_1_2`, `O_QUOT_1`, `O_ENV_1`, `O_DECL_1`, `O_READ_1`, `O_END_TO_END`) | `A-HOST` + Lean 4 checker used to check proofs (self-verified by Lean4Lisp) |
| **`kc/ref/interp.lisp` / `interp.py`** | 433 / 451 | Slow (reference) | **CEK semantics mechanized** (`O_INT_1.lean` + `O_INT_1_Bridge.lean`) | SBCL / CPython runtime (`A-HOST`), manual correspondence to `interp.lisp` |
| **`kc/ref-rs/src/cek_core.rs`** | 1,094 (`#![forbid(unsafe_code)]`) | Moderate | **Flat-arena + de Bruijn refinement mechanized** (`O_INT_1_Rust.lean` $\rightarrow$ `O_INT_1` $\rightarrow$ `DeclTTBridge`) | `rustc` / LLVM + `io_cli.rs` + Aeneas extraction step |
| **`kc/ref-rt/src/main.rs` (Rattle)** | 3,371 | Moderate | **Verified compiler backend** (`Rattle` $\rightarrow$ `x86-model`, removes LLVM) | Rattle compiler spec + x86-64 ISA semantics |
| **`kc/ref/interp.c` (`kc-interp`)** | 5,590 C11 | Fast | **Not mechanized** *(differentially tested: 646/646 `kc-diff`, ASan/UBSan + 64 KiB GC stress `kc-c-san`, `limit-ladder`, `recursion-audit`, `nesting-floor`, `check-c-tcb.py`)* | Full C11 runtime (custom arenas, copying GC, hash-consing, BigInt, pthreads) + `gcc`/`clang` |
| **`kc-native` (`kc-compile-c.lisp` + `interp.c`)** | 5,590 C11 + compiler | **Fastest** *(10–20× fewer instrs than `kc-interp`)* | **Not mechanized** *(differentially tested against `kc-interp` and CL)* | Everything in `interp.c` **plus** unverified KC-to-C compiler (`scripts/kc-compile-c.lisp`) and C fast-path overrides (`rd_fast`, `fast_name_compare`, `fast_tree_lookup`, etc.) |
| **`scripts/ndjson-fast.c`** (`slice`, `port-plan`, `census`, `badge`) | ~5,200 C11 | **Fastest** | **Untrusted proposer (`0 LOC` Soundness TCB)** | None — every emitted slice/verdict is checked by the kernel |

### Practical Consequence: Closing the Gap Between Speed and Certification

1. **Today (Two-Tier Use):** Treat `kc-native` / `kc/ref/interp.c` as the **high-throughput engine** for interactive development, `port-plan` layer peeling, 9-variant `census`, and CI, while relying on the mechanized/audited reference paths (`--certify`, `kc/ref-rs`, `kc/ref-rt`, `kc/ref/interp.lisp`) whenever you want the smallest certified `A-HOST` TCB.
2. **Convergence Path (Low Instruction Count *and* Certified):** To win on Arena's `⏱️` (`Ginstr / 6.0`) **without** sacrificing formal certification, optimize inside a *certifiable* runtime rather than adding more unverified C fast paths to `interp.c`:
   - Compile `kernel/*.kc` via a **Lean-verified bytecode emitter** into the **18-opcode flat VM** (`kc/vm/kc_vm.c`, ~220-LOC `vm_exec` loop) or **Rattle (`kc/ref-rt`)**, eliminating tree-walking AST overhead while keeping the verified execution core small enough to mechanize end-to-end (see [`a-host-minimal.md` §4–§5](./a-host-minimal.md)).
