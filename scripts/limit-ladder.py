#!/usr/bin/env python3
"""Limit-ladder monotonicity harness for Lean4Lisp (IP-2, SPEC §9, R-T-1, R-RES-1..2).

Proves that tightening resource limits (fuel, recursion depth) never flips an
ACCEPTED verdict to REJECTED (exit 1) or internal error/crash (exit 3), and
never alters the reported axiom/extension sets of declarations that remain
ACCEPTED.

Built-in self-controls (exit 3 / FAULT if any control fails):
  Control 1 (positive rejection): deliberately ill-typed fixture must exit 1.
  Control 2 (ladder actually bites): every swept dimension must trigger >= 1
            UNKNOWN (exit 2) outcome; a 100%-exit-0 sweep is rejected as vacuous.
  Control 3 (clean baseline): every corpus input must exit 0 at default limits.

Usage:
  python3 scripts/limit-ladder.py [--self-test] [--files FILE ...]
"""
import argparse
import glob
import os
import re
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

DEFAULT_CL_FUEL_RUNGS = [1, 2, 5, 10, 25, 50, 100, 500, 2000]
DEFAULT_CL_DEPTH_RUNGS = [1, 2, 3, 5, 10, 20]
DEFAULT_KC_FUEL_RUNGS = [1, 10, 50, 200, 1000, 5000, 20000]
DEFAULT_KC_C_FUEL_RUNGS = [1, 10, 100, 500, 2000, 10000, 50000]

DECL_RE = re.compile(r"^(ACCEPTED|REJECTED|UNKNOWN)\s+(\S+)")
KC_C_SUMMARY_RE = re.compile(r"\((\d+)\s+accepted,\s+(\d+)\s+rejected,\s+(\d+)\s+unknown\)")


def parse_l4l_output(stdout: str):
    """Return dict: name -> (status, axioms_str, extensions_str)."""
    decls = {}
    cur = None
    for line in stdout.splitlines():
        m = DECL_RE.match(line)
        if m:
            status, name = m.group(1), m.group(2)
            decls[name] = [status, "", ""]
            cur = name
        elif cur is not None:
            s = line.strip()
            if s.startswith("axioms:"):
                decls[cur][1] = s
            elif s.startswith("extensions:"):
                decls[cur][2] = s
    return {k: tuple(v) for k, v in decls.items()}


def parse_kc_c_output(stdout: str):
    """Return (axioms_line, accepted_cnt, rejected_cnt, unknown_cnt)."""
    axioms = ""
    acc = rej = unk = 0
    for line in stdout.splitlines():
        if line.startswith("AXIOMS:"):
            axioms = line.strip()
        m = KC_C_SUMMARY_RE.search(line)
        if m:
            acc, rej, unk = int(m.group(1)), int(m.group(2)), int(m.group(3))
    return axioms, acc, rej, unk


def run_cmd(cmd, timeout=120):
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout, r.stderr


def check_l4l_dimension(bin_path, engine, flag, rungs, inputs, bad_fixture, verbose=False):
    """Sweep one dimension (e.g. engine='cl', flag='--fuel').

    Returns (status, message) where status in {'OK', 'VIOLATION', 'FAULT'}.
    """
    label = f"lean4lisp --engine {engine} {flag}"

    # Control 1: deliberately ill-typed fixture must exit 1 (REJECTED).
    rc, out, err = run_cmd([bin_path, "check", "--engine", engine, bad_fixture])
    if rc != 1:
        return "FAULT", f"[{label}] Control 1 FAILED: ill-typed fixture {bad_fixture} exited {rc} (expected 1)\n{out}\n{err}"

    bites = 0
    total_rungs = 0

    for path in inputs:
        # Control 3: baseline must exit 0 (ACCEPTED).
        b_rc, b_out, b_err = run_cmd([bin_path, "check", "--engine", engine, path])
        if b_rc != 0:
            return "FAULT", f"[{label}] Control 3 FAILED: baseline {path} exited {b_rc} (expected 0)\n{b_out}\n{b_err}"
        base_decls = parse_l4l_output(b_out)
        if not base_decls:
            return "FAULT", f"[{label}] Control 3 FAILED: baseline {path} emitted 0 parsed declarations"

        for rung in rungs:
            total_rungs += 1
            rc, out, err = run_cmd([bin_path, "check", "--engine", engine, flag, str(rung), path])
            if rc not in (0, 2):
                return (
                    "VIOLATION",
                    f"[{label}={rung}] {path}: exited {rc} (must be 0 or 2)\nstdout:\n{out}\nstderr:\n{err}",
                )
            if rc == 2:
                bites += 1
            r_decls = parse_l4l_output(out)
            for name, (status, ax, ext) in r_decls.items():
                if status == "REJECTED":
                    return "VIOLATION", f"[{label}={rung}] {path}: decl {name} flipped to REJECTED"
                if status == "ACCEPTED" and name in base_decls:
                    _, b_ax, b_ext = base_decls[name]
                    if ax != b_ax or ext != b_ext:
                        return (
                            "VIOLATION",
                            f"[{label}={rung}] {path}: decl {name} assumption mismatch: "
                            f"got ({ax!r}, {ext!r}) vs baseline ({b_ax!r}, {b_ext!r})",
                        )
            if verbose:
                print(f"  {label}={rung} {os.path.relpath(path, ROOT)} -> exit {rc}")

    # Control 2: ladder must actually bite (>= 1 exit 2).
    if bites == 0:
        return "FAULT", f"[{label}] Control 2 FAILED: 0/{total_rungs} rungs returned UNKNOWN (exit 2); ladder did not bite"

    return "OK", f"{label}: {len(inputs)} inputs x {len(rungs)} rungs ({total_rungs} runs, {bites} UNKNOWN bites, 0 violations)"


def check_kc_c_dimension(bin_path, kfiles, rungs, ndjson_inputs, bad_ndjson, verbose=False):
    """Sweep standalone kc-interp --check-export --fuel."""
    label = "kc-interp --check-export --fuel"

    # Control 1: ill-typed NDJSON must exit 1.
    rc, out, err = run_cmd([bin_path, "--check-export", bad_ndjson] + kfiles)
    if rc != 1:
        return "FAULT", f"[{label}] Control 1 FAILED: ill-typed {bad_ndjson} exited {rc} (expected 1)\n{out}\n{err}"

    bites = 0
    total_rungs = 0

    for path in ndjson_inputs:
        # Control 3: baseline must exit 0.
        b_rc, b_out, b_err = run_cmd([bin_path, "--check-export", path] + kfiles)
        if b_rc != 0:
            return "FAULT", f"[{label}] Control 3 FAILED: baseline {path} exited {b_rc} (expected 0)\n{b_out}\n{b_err}"
        b_ax, b_acc, b_rej, b_unk = parse_kc_c_output(b_out)
        if b_rej != 0 or b_unk != 0:
            return "FAULT", f"[{label}] Control 3 FAILED: baseline {path} had rej={b_rej}, unk={b_unk}"

        for rung in rungs:
            total_rungs += 1
            rc, out, err = run_cmd([bin_path, "--check-export", path, "--fuel", str(rung)] + kfiles)
            if rc not in (0, 2):
                return (
                    "VIOLATION",
                    f"[{label}={rung}] {path}: exited {rc} (must be 0 or 2)\nstdout:\n{out}\nstderr:\n{err}",
                )
            ax, acc, rej, unk = parse_kc_c_output(out)
            if rej != 0:
                return "VIOLATION", f"[{label}={rung}] {path}: {rej} declarations flipped to REJECTED"
            if rc == 2:
                bites += 1
            elif ax != b_ax:
                return "VIOLATION", f"[{label}={rung}] {path}: AXIOMS mismatch: {ax!r} vs baseline {b_ax!r}"
            if verbose:
                print(f"  {label}={rung} {os.path.relpath(path, ROOT)} -> exit {rc}")

    # Control 2: ladder must actually bite.
    if bites == 0:
        return "FAULT", f"[{label}] Control 2 FAILED: 0/{total_rungs} rungs returned UNKNOWN (exit 2); ladder did not bite"

    return "OK", f"{label}: {len(ndjson_inputs)} inputs x {len(rungs)} rungs ({total_rungs} runs, {bites} UNKNOWN bites, 0 violations)"


def collect_default_inputs():
    l4l_inputs = sorted(glob.glob(os.path.join(ROOT, "examples", "accept-*.l4l")))
    ndjson_inputs = []
    for rel in [
        "test/data/export/poly-id.ndjson",
        "test/data/export/arena/level-index-out-of-order.ndjson",
        "test/data/export/arena/sparse-name-index.ndjson",
    ]:
        p = os.path.join(ROOT, rel)
        if os.path.exists(p):
            ndjson_inputs.append(p)
    # Include Arena tutorial/ and init-prelude if present locally.
    arena_tut = sorted(glob.glob(os.path.join(ROOT, "corpus", "arena", "tutorial", "accept", "*.ndjson")))
    ndjson_inputs.extend(arena_tut[:6])
    return l4l_inputs, ndjson_inputs


def run_self_test() -> int:
    """Verify all 3 self-controls and both violation detectors using mock binaries."""
    with tempfile.TemporaryDirectory(prefix="l4l-ladder-selftest-") as tmp:
        good_in = os.path.join(tmp, "good.l4l")
        bad_in = os.path.join(tmp, "bad.l4l")
        open(good_in, "w").write("; good\n")
        open(bad_in, "w").write("; bad\n")

        def make_mock(name, body):
            p = os.path.join(tmp, name)
            with open(p, "w", encoding="utf-8") as f:
                f.write("#!/usr/bin/env python3\nimport sys\n" + body)
            os.chmod(p, 0o755)
            return p

        # 1. Clean mock: rejects bad.l4l, exits 2 when fuel <= 5, exits 0 otherwise.
        m_ok = make_mock("m_ok.py", """
args = sys.argv[1:]
fuel = 1000
if "--fuel" in args:
    fuel = int(args[args.index("--fuel") + 1])
f = args[-1]
if f.endswith("bad.l4l"):
    print("REJECTED bad")
    sys.exit(1)
if fuel <= 5:
    print("UNKNOWN d1")
    sys.exit(2)
print("ACCEPTED d1")
print("  axioms: A")
sys.exit(0)
""")
        st, msg = check_l4l_dimension(m_ok, "cl", "--fuel", [1, 5, 10], [good_in], bad_in)
        assert st == "OK", f"expected OK for good mock, got {st}: {msg}"

        # 2. Control 1: mock accepts bad.l4l -> must FAULT.
        m_c1 = make_mock("m_c1.py", """
print("ACCEPTED d1")
sys.exit(0)
""")
        st, msg = check_l4l_dimension(m_c1, "cl", "--fuel", [1, 10], [good_in], bad_in)
        assert st == "FAULT" and "Control 1" in msg, f"Control 1 missed: {st}: {msg}"

        # 3. Control 2: mock ignores --fuel (never returns 2) -> must FAULT.
        m_c2 = make_mock("m_c2.py", """
if sys.argv[-1].endswith("bad.l4l"):
    sys.exit(1)
print("ACCEPTED d1")
sys.exit(0)
""")
        st, msg = check_l4l_dimension(m_c2, "cl", "--fuel", [1, 10], [good_in], bad_in)
        assert st == "FAULT" and "Control 2" in msg, f"Control 2 missed: {st}: {msg}"

        # 4. Control 3: mock fails baseline on good.l4l -> must FAULT.
        m_c3 = make_mock("m_c3.py", """
sys.exit(1)
""")
        st, msg = check_l4l_dimension(m_c3, "cl", "--fuel", [1, 10], [good_in], bad_in)
        assert st == "FAULT" and "Control 3" in msg, f"Control 3 missed: {st}: {msg}"

        # 5. Violation: mock flips ACCEPTED -> REJECTED at tight fuel -> must VIOLATION.
        m_flip = make_mock("m_flip.py", """
args = sys.argv[1:]
if args[-1].endswith("bad.l4l"):
    sys.exit(1)
if "--fuel" in args and int(args[args.index("--fuel") + 1]) <= 5:
    print("REJECTED d1")
    sys.exit(1)
print("ACCEPTED d1")
sys.exit(0)
""")
        st, msg = check_l4l_dimension(m_flip, "cl", "--fuel", [1, 10], [good_in], bad_in)
        assert st == "VIOLATION", f"Monotonicity flip missed: {st}: {msg}"

        # 6. Violation: mock alters axiom set on tight rung -> must VIOLATION.
        m_ax = make_mock("m_ax.py", """
args = sys.argv[1:]
if args[-1].endswith("bad.l4l"):
    sys.exit(1)
if "--fuel" in args:
    fuel = int(args[args.index("--fuel") + 1])
    if fuel <= 2:
        print("UNKNOWN d1")
        sys.exit(2)
    print("ACCEPTED d1")
    print("  axioms: A, B")
    sys.exit(0)
print("ACCEPTED d1")
print("  axioms: A")
sys.exit(0)
""")
        st, msg = check_l4l_dimension(m_ax, "cl", "--fuel", [1, 10], [good_in], bad_in)
        assert st == "VIOLATION" and "assumption mismatch" in msg, f"Axiom mismatch missed: {st}: {msg}"

    print("limit-ladder --self-test PASS: 6/6 self-tests verified (good, Control 1..3, flip, axiom mismatch)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Lean4Lisp limit-ladder monotonicity harness (IP-2)")
    ap.add_argument("--self-test", action="store_true", help="Run fast mock self-tests and exit")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--files", nargs="*", help="Override corpus files")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()

    if not os.path.exists(L4L_BIN) or not os.path.exists(KC_C_BIN):
        print(f"COULD NOT RUN: missing {L4L_BIN} or {KC_C_BIN} (run `make exe`)", file=sys.stderr)
        return 3

    l4l_inputs, ndjson_inputs = collect_default_inputs()
    if args.files:
        l4l_inputs = [f for f in args.files if f.endswith(".l4l")]
        ndjson_inputs = [f for f in args.files if f.endswith(".ndjson")]

    all_l4l = l4l_inputs + ndjson_inputs
    bad_l4l = os.path.join(ROOT, "examples", "reject-mismatch.l4l")
    bad_ndjson = os.path.join(ROOT, "test", "data", "export", "poly-id-bad.ndjson")

    checks = [
        check_l4l_dimension(L4L_BIN, "cl", "--fuel", DEFAULT_CL_FUEL_RUNGS, all_l4l, bad_l4l, args.verbose),
        check_l4l_dimension(L4L_BIN, "cl", "--max-depth", DEFAULT_CL_DEPTH_RUNGS, all_l4l, bad_l4l, args.verbose),
        check_l4l_dimension(L4L_BIN, "kc", "--fuel", DEFAULT_KC_FUEL_RUNGS, all_l4l, bad_l4l, args.verbose),
        check_kc_c_dimension(KC_C_BIN, KFILES, DEFAULT_KC_C_FUEL_RUNGS, ndjson_inputs, bad_ndjson, args.verbose),
    ]

    had_fault = False
    had_violation = False
    for st, msg in checks:
        if st == "OK":
            print(f"PASS  {msg}")
        elif st == "FAULT":
            print(f"FAULT {msg}", file=sys.stderr)
            had_fault = True
        else:
            print(f"FAIL  {msg}", file=sys.stderr)
            had_violation = True

    if had_violation:
        print("LIMIT-LADDER VIOLATION", file=sys.stderr)
        return 1
    if had_fault:
        print("COULD NOT RUN (control fault)", file=sys.stderr)
        return 3
    print("LIMIT-LADDER CLEAN")
    return 0


if __name__ == "__main__":
    sys.exit(main())
