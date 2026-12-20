#!/usr/bin/env python3
"""Nesting-depth floor test for CL and standalone C11 KC interpreter (IP-5).

Generates a valid deeply nested export (depth D nested lambdas/pis) and verifies
that both `./build/lean4lisp check --engine cl` and `./build/kc-interp --check-export`
accept at the committed floor depth D without crashing or hitting UNKNOWN [resource].

Includes two mandatory controls:
  Control 1: shallow valid depth 100 must exit 0 (ACCEPTED).
  Control 2: shallow ill-typed depth 100 must exit 1 (REJECTED).
"""
import argparse
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
L4L_BIN = os.path.join(ROOT, "build", "lean4lisp")
KC_C_BIN = os.path.join(ROOT, "build", "kc-interp")
KFILES = [
    os.path.join(ROOT, "kernel", f"{m}.kc")
    for m in [
        "level", "name", "expr", "subst", "context", "env", "reduce",
        "defeq", "infer", "decl", "literal", "inductive", "nested", "quot", "export",
    ]
]
DEFAULT_FLOOR = 1500


def write_nested_export(path: str, depth: int, bad: bool = False) -> None:
    """Write NDJSON with theorem `deep : P -> P -> ... -> P` (depth nested binders)."""
    lines = [
        '{"meta":{"exporter":{"name":"nesting-floor","version":"0.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"none","version":"4.36.0"}}}',
        '{"in":1,"str":{"pre":0,"str":"P"}}',
        '{"in":2,"str":{"pre":0,"str":"x"}}',
        '{"in":3,"str":{"pre":0,"str":"deep"}}',
        '{"in":4,"str":{"pre":0,"str":"Q"}}',
        '{"ie":0,"sort":0}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}',
        '{"const":{"name":1,"us":[]},"ie":1}',  # P
        '{"const":{"name":4,"us":[]},"ie":2}',  # Q
        '{"bvar":0,"ie":3}',                    # bvar 0
    ]
    # Build Pi chain of depth D: P -> P -> ... -> (Q if bad else P)
    cur_pi = 2 if bad else 1
    next_ie = 4
    for _ in range(depth):
        lines.append(
            f'{{"forallE":{{"binderInfo":"default","body":{cur_pi},"name":2,"type":1}},"ie":{next_ie}}}'
        )
        cur_pi = next_ie
        next_ie += 1
    # Build Lam chain of depth D: fun (x : P) => ... => x (which has type P -> ... -> P)
    cur_lam = 3  # bvar 0
    for _ in range(depth):
        lines.append(
            f'{{"ie":{next_ie},"lam":{{"binderInfo":"default","body":{cur_lam},"name":2,"type":1}}}}'
        )
        cur_lam = next_ie
        next_ie += 1
    lines.append(
        f'{{"thm":{{"all":[3],"levelParams":[],"name":3,"type":{cur_pi},"value":{cur_lam}}}}}'
    )
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def run_engine(engine: str, path: str, timeout: int = 120) -> int:
    if engine == "cl":
        cmd = [L4L_BIN, "check", "--engine", "cl", "--quiet", path]
    else:
        cmd = [KC_C_BIN, "--check-export", path] + KFILES
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return r.returncode


def main() -> int:
    ap = argparse.ArgumentParser(description="Lean4Lisp nesting-depth floor test (IP-5)")
    ap.add_argument("--floor", type=int, default=DEFAULT_FLOOR, help="Committed nesting depth floor")
    args = ap.parse_args()

    if not os.path.exists(L4L_BIN) or not os.path.exists(KC_C_BIN):
        print(f"COULD NOT RUN: missing {L4L_BIN} or {KC_C_BIN} (run `make exe`)", file=sys.stderr)
        return 3

    with tempfile.TemporaryDirectory(prefix="l4l-nestfloor-") as tmp:
        c1_path = os.path.join(tmp, "ctrl_ok_100.ndjson")
        c2_path = os.path.join(tmp, "ctrl_bad_100.ndjson")
        fl_path = os.path.join(tmp, f"floor_{args.floor}.ndjson")
        write_nested_export(c1_path, 100, bad=False)
        write_nested_export(c2_path, 100, bad=True)
        write_nested_export(fl_path, args.floor, bad=False)

        for eng in ("cl", "kc-interp"):
            rc1 = run_engine(eng, c1_path)
            if rc1 != 0:
                print(f"FAULT [{eng}] Control 1 (depth 100 valid) exited {rc1}, expected 0", file=sys.stderr)
                return 3
            rc2 = run_engine(eng, c2_path)
            if rc2 != 1:
                print(f"FAULT [{eng}] Control 2 (depth 100 ill-typed) exited {rc2}, expected 1", file=sys.stderr)
                return 3
            rcf = run_engine(eng, fl_path)
            if rcf != 0:
                print(f"FAIL [{eng}] floor depth {args.floor} exited {rcf}, expected 0", file=sys.stderr)
                return 1
            print(f"PASS  nesting-floor [{eng}]: depth={args.floor} ACCEPTED (controls 100-ok=0, 100-bad=1)")

    print(f"NESTING-FLOOR CLEAN (depth {args.floor})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
