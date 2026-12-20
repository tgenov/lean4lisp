# Track #3 (Primary Focus): Pure-Lisp Self-Bootstrapped KC $\rightarrow$ Native x86-64 Static ELF Compiler

Created: 2026-12-20.

## North Star

Eliminate **every** foreign compiler, runtime, and C dependency from the Lean4Lisp execution path:
- **Zero C** (retire the 5,590-LOC unverified `kc/ref/interp.c` / `kc-native`),
- **Zero `libc`**, **zero `ld`**, **zero `gcc`/`clang`**, **zero LLVM**, **zero Rust/Rattle**, **zero CakeML**, **zero CompCert**, **zero SBCL at runtime**.

Instead, write a **100% pure KC-Lisp AOT compiler (`compiler/*.kc`)** that compiles KC's 10 core forms directly to **standalone native x86-64 static Linux ELF64 executables** using raw Linux syscalls (`read=0`, `write=1`, `openat=257`, `close=3`, `mmap=9`, `exit=60`).

## Bootstrap Chain (Ken Thompson / Reflections on Trusting Trust Eliminated)

```
Stage 0 (Bootstrap Seed):
  kc/ref/interp.lisp (433 LOC auditable reference interpreter)
    runs compiler/*.kc on compiler/*.kc
      --> emits raw ELF64 bytes --> build/kc-cc-1

Stage 1 (Self-Hosting Fixed Point):
  ./build/kc-cc-1 compiler/*.kc -o build/kc-cc-2
  Verify: SHA256(build/kc-cc-1) == SHA256(build/kc-cc-2)
  (100% bit-for-bit reproducible, pure-Lisp self-hosted native compiler!)

Stage 2 (Compile the Lean 4 Proof Kernel):
  ./build/kc-cc-2 kernel/*.kc -o build/lean4lisp-kernel
  Verify:
    - 646/646 kc-diff conformance
    - Arena benchmark (perf stat -e instructions, --jobs 1, Ginstr / 6.0)
    - init-prelude, O_LVL_2 (4,274 decls), full Init (58,547 decls)
    - Retire kc/ref/interp.c
```

## Why KC Makes This Tractable (and Fast)

1. **Tiny Source Language:** KC has only **10 core forms** (`int`, `var`, `con`, `lam`, `let`, `match`, `call`/`global`, `prim`, `abort`, `define`/`define-memo`), **9 primitives** (`+`, `-`, `*`, `div`, `mod`, `<`, `=`, `equal`, `int?`), **zero mutation**, and literally **1 lambda** in all of `kernel/*.kc`.
2. **Direct Arena `⏱️` Speedup:** Arena's headline `⏱️` metric is `retired_instructions / 6.0e9` (single-threaded). Eliminating the CEK tree-walking interpreter loop via AOT x86-64 native codegen delivers the ~10–20× instruction-count reduction needed to compete with C++/Rust checkers—while staying 100% pure Lisp.
3. **Byte-Exact Pure-KC Output:** KC strings are `(List Int)` and KC integers are arbitrary-precision `ℤ`. A pure KC function `(compile-program src-bytes)` returns `(List Int)` of exact ELF64 bytes (`0..255`), so Stage 0 needs only a ~25-line Common Lisp I/O wrapper (`scripts/kc-bootstrap-stage0.lisp`) to read `.kc` bytes and write the resulting executable.

## Architecture (`compiler/*.kc`)

| Module | Responsibility |
|---|---|
| `compiler/bytes.kc` | Little-endian byte list utilities (`u8`, `u16-le`, `u32-le`, `u64-le`, `i32-le`, `bytes-append`, `bytes-len`, `bytes-concat`) using KC `div`/`mod` on `256`. |
| `compiler/elf.kc` | Minimal valid Linux x86-64 static ELF64 emitter: 64-byte `Elf64_Ehdr` + 56-byte single `PT_LOAD` (`PF_R\|PF_W\|PF_X`) `Elf64_Phdr` = 120 bytes total header, `vaddr = 0x400000`, `_start = 0x400078`. |
| `compiler/x86.kc` | Pure-KC x86-64 machine-code encoder (`mov`, `add`, `sub`, `imul`, `idiv`, `cqo`, `cmp`, `setl`/`sete`, `movzx`, `shl`/`sar`/`and`/`or`/`test`, `push`/`pop`, `jmp`/`je`/`jne`/`jl`/`jge`, `call rel32`, `ret`, `syscall`) with 2-pass label/function relocation. |
| `compiler/parse.kc` | Pure-KC S-expression lexer, parser, and desugarer (`if`, `and`, `or`, `let*`, `cond`, `list`, `"str"`) reading `(List Int)` UTF-8 bytes into KC AST nodes. |
| `compiler/runtime.kc` | Emits the native x86-64 runtime stubs at the start of `.text`: tagged 64-bit `Val` (`fixnum` tag `00`, `ConObj` tag `01`, `ClosureObj` tag `10`, `BigInt` tag `11`), bump-arena `mmap` allocator (`r15`), fuel counter (`r14`), `rt_print_val` (exact `calculus.md §11` format via `write(1)`), `rt_equal`, `rt_div`/`rt_mod` (floor division), `rt_exit`. |
| `compiler/codegen.kc` | Lowers KC `define` / `data` ASTs to x86-64 instructions, handles abort propagation (`rdx = 0` normal / `rdx = 1` abort with `rax` tag + `rcx` payload), emits `_start` + runtime + compiled functions + constructor name table, and wraps into an ELF64 byte list via `compiler/elf.kc`. |

## Milestones

- **M1 — Minimal Pure-KC $\rightarrow$ Native x86-64 ELF64 Compiler (`DONE`, 2026-12-20)**
  - Implemented `compiler/{bytes,elf,x86,parse,runtime,codegen}.kc` + `scripts/kc-bootstrap-stage0.lisp` + `scripts/kc-self-test.lisp` (`make kc-self-test`).
  - **83/83** tests passing across `arith.kc`, `match.kc`, `abort.kc`, `closures.kc`, `sugar.kc`, `equal.kc`, `fuel.kc`, `lists.kc` (emitting ~3.7–9.9 KB static Linux x86-64 ELF64 binaries verified byte-for-byte against `kc/ref/interp.lisp`).
- **M2 — Self-Hosting Fixed Point (`kc-cc-1 == kc-cc-2`) (`DONE`, 2026-12-20)**
  - Added $O(\log N)$ binary radix trie label table in `compiler/x86.kc`, self-tail-call optimization (TCO) in `compiler/codegen.kc`, pure `stdin`/`stdout` Linux syscall runtime (`emit-start-cli`) in `compiler/runtime.kc`, and pure-KC CLI driver `compiler/driver.kc` (`make kc-bootstrap`).
  - **Stage 0 (`kc/ref/interp.lisp`):** compiled 78,666 bytes of `compiler/*.kc` $\rightarrow$ `541,031`-byte static x86-64 ELF64 `build/kc-cc-1` in `7.73s`.
  - **Stage 1 (`./build/kc-cc-1`):** self-compiled `compiler/*.kc` $\rightarrow$ `build/kc-cc-2` in **`0.107s` user / `0.251s` wall** (**72× faster** than `interp.lisp`).
  - **Fixed Point Verified:** `cmp build/kc-cc-1 build/kc-cc-2` = exit 0 (`SHA256 = 89ea5acbaf7919b7acfb3e65fbe906e28f04d80dc3369a9736f2943330cc004d`).
  - **Stage 2 (`./build/kc-cc-2`):** compiles and runs `kc/test/programs/*.kc` natively with zero SBCL, zero C, zero libc.
- **M3 — Native Self-Compiled Lean 4 Kernel & `interp.c` Retirement (Next)**
  - Add BigInt (`tag 11`), UTF-8 string literal decoding, `define-memo` hash-consing/memo table, copying GC (semi-space collector), and NDJSON streaming reader (`kc-json-lines`) in `compiler/runtime.kc`.
  - Compile full `kernel/*.kc` (525 functions) via `./build/kc-cc-2` $\rightarrow$ `build/lean4lisp-kernel`.
  - Pass `646/646` `kc-diff`, Arena test suite, `init-prelude`, `O_LVL_2`, and `Init` (`58,547` decls).
  - Benchmark Arena `⏱️` (`perf stat -e instructions -- ./build/lean4lisp-kernel ...` with `--jobs 1`, `Ginstr / 6.0`) and retire `kc/ref/interp.c`.
