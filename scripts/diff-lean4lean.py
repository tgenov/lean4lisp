#!/usr/bin/env python3
"""Differential oracle: compare lean4lisp against lean4lean --import on an NDJSON corpus.

Untrusted bug-finder only (SOUNDNESS.md §2.4): reports any decided semantic
disagreement (one accepts, the other rejects) between lean4lisp and lean4lean.
Note: lean4lean emits exit code 1 on deterministic timeout / maxRecDepth; those
are classified as resource limits rather than semantic rejections.

Usage:
  python3 scripts/diff-lean4lean.py [CORPUS_DIR] [--lean4lean PATH]
                                    [--engine cl|kc|kc-c] [--timeout 30] [--jobs 4]
"""

import argparse
import concurrent.futures
import glob
import os
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KERNEL_FILES = [
    os.path.join(ROOT, "kernel", f + ".kc")
    for f in ["level", "name", "expr", "subst", "context", "env", "reduce",
              "defeq", "infer", "decl", "literal", "inductive", "nested", "quot", "export"]
]


def classify_l4l(rc):
    if rc == 0:
        return "accept"
    if rc == 1:
        return "reject"
    if rc == 2:
        return "unknown"
    return f"error({rc})"


def classify_l4lean(rc, out):
    if rc == 0:
        return "accept"
    if rc == 1:
        if "deterministic timeout" in out or "maximum recursion depth" in out or "maxRecDepth" in out:
            return "resource"
        return "reject"
    return f"error({rc})"


def run_one(path, lean4lean_bin, engine, timeout):
    if engine == "kc-c":
        l4l_cmd = [os.path.join(ROOT, "build", "kc-interp"), "--check-export", path] + KERNEL_FILES
    else:
        l4l_cmd = [os.path.join(ROOT, "build", "lean4lisp"), "check", "--engine", engine, path]
    try:
        r1 = subprocess.run(l4l_cmd, capture_output=True, text=True, timeout=timeout)
        v1 = classify_l4l(r1.returncode)
    except subprocess.TimeoutExpired:
        v1 = "timeout"

    try:
        r2 = subprocess.run([lean4lean_bin, "--import", path], capture_output=True, text=True, timeout=timeout)
        v2 = classify_l4lean(r2.returncode, (r2.stdout or "") + (r2.stderr or ""))
    except subprocess.TimeoutExpired:
        v2 = "timeout"

    disagree = (v1 == "accept" and v2 == "reject") or (v1 == "reject" and v2 == "accept")
    return path, v1, v2, disagree


def main(argv):
    ap = argparse.ArgumentParser(description="Differential oracle: lean4lisp vs lean4lean --import")
    ap.add_argument("corpus", nargs="?", default=os.path.join(ROOT, "corpus", "arena"),
                    help="Directory of .ndjson files (default: corpus/arena)")
    ap.add_argument("--lean4lean", default=shutil.which("lean4lean") or "",
                    help="Path to lean4lean binary (default: search PATH)")
    ap.add_argument("--engine", choices=["cl", "kc", "kc-c"], default="cl",
                    help="Lean4Lisp engine to compare (default: cl)")
    ap.add_argument("--timeout", type=int, default=30, help="Per-file timeout in seconds (default: 30)")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel workers (default: 4)")
    args = ap.parse_args(argv)

    if not args.lean4lean or not os.path.exists(args.lean4lean):
        print("diff-lean4lean: lean4lean binary not found (pass --lean4lean PATH or add to PATH)", file=sys.stderr)
        return 2

    files = sorted(glob.glob(os.path.join(args.corpus, "**", "*.ndjson"), recursive=True))
    if not files:
        print(f"diff-lean4lean: no .ndjson files under {args.corpus}", file=sys.stderr)
        return 2

    t0 = time.time()
    disagreements = []
    agree_acc = agree_rej = other = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        futs = [ex.submit(run_one, f, args.lean4lean, args.engine, args.timeout) for f in files]
        for fut in concurrent.futures.as_completed(futs):
            path, v1, v2, disagree = fut.result()
            rel = os.path.relpath(path, args.corpus)
            if disagree:
                disagreements.append((rel, v1, v2))
                print(f"DISAGREE  l4l={v1:<8} l4lean={v2:<8} {rel}", flush=True)
            elif v1 == "accept" and v2 == "accept":
                agree_acc += 1
            elif v1 == "reject" and v2 == "reject":
                agree_rej += 1
            else:
                other += 1

    dt = time.time() - t0
    print(f"diff-lean4lean ({args.engine}, {len(files)} files, {dt:.1f}s): "
          f"agree accept={agree_acc}, agree reject={agree_rej}, undecided/other={other}, "
          f"DISAGREEMENTS={len(disagreements)}")
    return 1 if disagreements else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
