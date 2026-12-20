#!/usr/bin/env python3
"""Narrowed-counter & overflow-guard tests for kc/ref/interp.c (IP-3 / R-KC-10).

Inspired by AnTT K2: compiles kc/ref/interp.c with narrowed counter limits
(-DKC_TEST_SMALL_LIMITS, -DMAX_SYMS=..., -DMAX_LIMBS=...) and ASan/UBSan,
verifying that:
1. Tight cache/GC caps (HC_CAP=64, MEMO_LIMIT=64, GC_THRESHOLD=64KiB) still
   produce exact verdicts with 0 sanitizer findings.
2. Exceeding MAX_SYMS cleanly exits 3 (never wraps uint32_t, never accepts).
3. Exceeding MAX_LIMBS in BigInt mul/add/dec cleanly exits 3 (never wraps
   uint32_t, never accepts).
"""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTERP_C = os.path.join(ROOT, "kc", "ref", "interp.c")
KFILES = [
    os.path.join(ROOT, "kernel", f"{m}.kc")
    for m in [
        "level", "name", "expr", "subst", "context", "env", "reduce",
        "defeq", "infer", "decl", "literal", "inductive", "nested", "quot", "export",
    ]
]
CC = os.environ.get("CC", "cc")


def compile_bin(out_path: str, extra_flags: list[str], use_san: bool = True) -> None:
    cmd = [
        CC, "-std=c11", "-O1", "-g", "-pthread",
        "-Wall", "-Wextra", "-Werror",
        "-D_POSIX_C_SOURCE=200809L",
    ]
    if use_san:
        cmd += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-DKC_SAN_CHECKS"]
    cmd += extra_flags + [INTERP_C, "-o", out_path]
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        print(f"COMPILE FAILED ({' '.join(extra_flags)}):\n{r.stderr}", file=sys.stderr)
        sys.exit(1)


def main() -> int:
    use_san = "--no-san" not in sys.argv
    run_env = dict(os.environ)
    if use_san:
        run_env.setdefault("ASAN_OPTIONS", "detect_leaks=0")
    with tempfile.TemporaryDirectory(prefix="l4l-small-limits-") as tmp:
        # 1. KC_TEST_SMALL_LIMITS: tight HC_CAP=64, MEMO_LIMIT=64, GC_THRESHOLD=64KiB, MAX_LIMBS=64
        bin_small = os.path.join(tmp, "kc-small")
        compile_bin(bin_small, ["-DKC_TEST_SMALL_LIMITS"], use_san=use_san)

        export_ok = os.path.join(ROOT, "test", "data", "export", "poly-id.ndjson")
        r = subprocess.run(
            [bin_small, "--check-export", export_ok] + KFILES,
            cwd=ROOT, env=run_env, capture_output=True, text=True, timeout=120,
        )
        if r.returncode != 0 or "RESULT ACCEPTED" not in r.stdout:
            print(f"FAIL small-limits valid export: rc={r.returncode}\nout={r.stdout}\nerr={r.stderr}")
            return 1

        # 2. Narrow MAX_SYMS=64 -> must cleanly exit 3 with "symbol table limit exceeded"
        bin_syms = os.path.join(tmp, "kc-syms")
        compile_bin(bin_syms, ["-DMAX_SYMS=64"], use_san=use_san)
        r = subprocess.run(
            [bin_syms, "--check-export", export_ok] + KFILES,
            cwd=ROOT, env=run_env, capture_output=True, text=True, timeout=60,
        )
        if r.returncode != 3 or "symbol table limit exceeded" not in r.stderr:
            print(f"FAIL MAX_SYMS=64: expected rc=3 + msg, got rc={r.returncode}\nerr={r.stderr}")
            return 1

        # 3. Narrow MAX_LIMBS=3 -> BigInt mul (2^64 * 2^64 = 5 limbs) must cleanly exit 3
        bin_limbs = os.path.join(tmp, "kc-limbs")
        compile_bin(bin_limbs, ["-DMAX_LIMBS=3"], use_san=use_san)
        prog_mul = os.path.join(tmp, "mul.kc")
        with open(prog_mul, "w", encoding="utf-8") as f:
            f.write("(define (main) (* 18446744073709551616 18446744073709551616))\n")
        r = subprocess.run(
            [bin_limbs, prog_mul, "--call", "main"],
            cwd=ROOT, env=run_env, capture_output=True, text=True, timeout=60,
        )
        if r.returncode != 3 or "bigint mul limb overflow" not in r.stderr:
            print(f"FAIL MAX_LIMBS=3 mul: expected rc=3 + mul msg, got rc={r.returncode}\nerr={r.stderr}")
            return 1

        # 4. Narrow MAX_LIMBS=3 -> BigInt add (3-limb + 3-limb) must cleanly exit 3
        prog_add = os.path.join(tmp, "add.kc")
        with open(prog_add, "w", encoding="utf-8") as f:
            # 2^80 = 1208925819614629174706176 (3 limbs)
            f.write("(define (main) (+ 1208925819614629174706176 1208925819614629174706176))\n")
        r = subprocess.run(
            [bin_limbs, prog_add, "--call", "main"],
            cwd=ROOT, env=run_env, capture_output=True, text=True, timeout=60,
        )
        if r.returncode != 3 or "bigint add limb overflow" not in r.stderr:
            print(f"FAIL MAX_LIMBS=3 add: expected rc=3 + add msg, got rc={r.returncode}\nerr={r.stderr}")
            return 1

        # 5. Narrow MAX_LIMBS=3 -> BigInt decimal literal (4 limbs) must cleanly exit 3
        prog_dec = os.path.join(tmp, "dec.kc")
        with open(prog_dec, "w", encoding="utf-8") as f:
            f.write("(define (main) 340282366920938463463374607431768211456)\n")  # 2^128 = 5 limbs
        r = subprocess.run(
            [bin_limbs, prog_dec, "--call", "main"],
            cwd=ROOT, env=run_env, capture_output=True, text=True, timeout=60,
        )
        if r.returncode != 3 or "bigint decimal limb limit exceeded" not in r.stderr:
            print(f"FAIL MAX_LIMBS=3 dec: expected rc=3 + dec msg, got rc={r.returncode}\nerr={r.stderr}")
            return 1

    mode = "ASan+UBSan" if use_san else "no-san"
    print(f"Narrowed-counter tests PASS ({mode}): 5/5 checks passed (small-limits export, MAX_SYMS, mul/add/dec MAX_LIMBS)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
