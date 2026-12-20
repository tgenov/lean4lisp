#!/usr/bin/env python3
"""Static TCB audit for kc/ref/interp.c (IP-3 / R-KC-10).

Verifies:
1. No <assert.h> include and no assert(...) calls (soundness checks must never
   be elidable by -DNDEBUG; use the permanent CHECK(cond, msg) macro).
2. Permanent CHECK(cond, msg) macro is defined unconditionally.
3. Audited 32-bit/size_t overflow guards are present at every critical site.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTERP_C = os.path.join(ROOT, "kc", "ref", "interp.c")


def strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    src = re.sub(r"//[^\n]*", "", src)
    return src


def main() -> int:
    with open(INTERP_C, encoding="utf-8") as f:
        raw = f.read()
    code = strip_comments(raw)

    errors = []

    if re.search(r"#\s*include\s*<assert\.h>", code):
        errors.append("kc/ref/interp.c must not include <assert.h> (use permanent CHECK)")

    if re.search(r"\bassert\s*\(", code):
        errors.append("kc/ref/interp.c contains assert(...) which is elidable by -DNDEBUG")

    if re.search(r"\bNDEBUG\b", code):
        errors.append("kc/ref/interp.c references NDEBUG; soundness checks must be unconditional")

    if "#define CHECK(cond, msg)" not in code:
        errors.append("permanent CHECK(cond, msg) macro not found")

    required_guards = [
        ("arena alloc size overflow", "arena_alloc alignment overflow guard"),
        ("arena chunk size overflow", "arena_alloc_slow chunk overflow guard"),
        ("symbol hash table overflow", "intern_n hash table capacity guard"),
        ("symbol table limit exceeded", "intern_n g_nsyms < MAX_SYMS guard"),
        ("symbol array capacity overflow", "intern_n g_syms_cap growth guard"),
        ("bigint limb limit exceeded", "val_from_limbs MAX_LIMBS guard"),
        ("bigint add limb overflow", "u_add m < MAX_LIMBS guard"),
        ("bigint mul limb overflow", "u_mul al + bl <= MAX_LIMBS guard"),
        ("bigint divmod limb overflow", "u_divmod al < MAX_LIMBS guard"),
        ("bigint decimal limb limit exceeded", "val_from_dec MAX_LIMBS guard"),
        ("constructor arity limit exceeded", "mk_con MAX_CON_ARITY guard"),
        ("memo table capacity overflow", "memo_grow old_cap guard"),
        ("lasting->draft pointer violation", "gc_collect_promote pointer-direction check"),
        ("read_lasting->draft pointer violation", "gc_promote_read_state pointer-direction check"),
        ("hc_lasting pad != 1", "g_hc_lasting pad invariant check"),
    ]
    for needle, desc in required_guards:
        if needle not in raw:
            errors.append(f"missing required guard: {desc} ({needle!r})")

    if errors:
        print("C TCB AUDIT FAILED:")
        for e in errors:
            print(f"  - {e}")
        return 1

    print(f"C TCB audit PASS: {INTERP_C} (0 assert(), 0 NDEBUG, {len(required_guards)}/{len(required_guards)} overflow/invariant guards verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
