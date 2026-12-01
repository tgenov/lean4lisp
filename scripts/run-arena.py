#!/usr/bin/env -S python3 -I
"""run-arena.py -- run a kernel checker over the Lean Kernel Arena corpus.

Usage:
  python3 -I scripts/run-arena.py [options] [FILTER ...]

Each test is corpus/arena/{good,bad}/<name>.ndjson. good/ means the expected
outcome is accept; bad/ means reject. (The tarball has no 'either' tests.)

For each test, the script runs the checker command with /bin/sh -c, in the
repository root. The test file is on stdin and its absolute path is in $IN,
as in the arena. So both of these work:

  --checker './build/lean4lisp check --format ndjson -'          (stdin)
  --checker 'elan run leanprover/lean4:v4.36.0 leanchecker --from-export "$IN"'

Exit code to status (arena contract):
  0 accepted, 1 rejected, 2 declined, other (or a signal) error,
  no exit before --timeout: timeout.

Result classes: correct accept, correct reject, WRONG ACCEPT (a soundness
failure: the checker accepted a bad/ test), wrong reject, declined, error,
timeout.

The script writes all results to --output (default build/arena-results.json)
and exits 1 if there is a wrong accept, else 0.

A FILTER is a substring of the test name (for example 'tutorial/' or
'bugs/nat'). A test is selected if it contains any FILTER.
"""
import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import signal
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_CHECKER = "./build/lean4lisp check --format ndjson -"
OUTPUT_CAP = 4000  # characters of stdout/stderr kept per test

CLASSES = ["WRONG ACCEPT", "correct accept", "correct reject", "wrong reject",
           "declined", "error", "timeout"]


def discover(corpus):
    tests = []
    for bucket, outcome in (("good", "accept"), ("bad", "reject")):
        base = corpus / bucket
        for p in sorted(base.glob("**/*.ndjson")):
            name = str(p.relative_to(base).with_suffix(""))
            tests.append({"name": name, "path": p, "expected": outcome,
                          "category": name.split("/")[0] if "/" in name else name,
                          "size": p.stat().st_size})
    return tests


def status_of(code):
    if code == 0:
        return "accepted"
    if code == 1:
        return "rejected"
    if code == 2:
        return "declined"
    return "error"


def classify(expected, status):
    if status in ("declined", "error", "timeout"):
        return status
    if expected == "accept":
        return "correct accept" if status == "accepted" else "wrong reject"
    return "correct reject" if status == "rejected" else "WRONG ACCEPT"


def run_one(test, checker, timeout):
    env = dict(os.environ, IN=str(test["path"]))
    start = time.monotonic()
    with open(test["path"], "rb") as stdin:
        proc = subprocess.Popen(["/bin/sh", "-c", checker], cwd=ROOT, env=env,
                                stdin=stdin, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, start_new_session=True)
        try:
            out, err = proc.communicate(timeout=timeout)
            code = proc.returncode
            status = status_of(code)
        except subprocess.TimeoutExpired:
            # macOS gives EPERM for killpg when the group holds a zombie;
            # then kill what can be killed and stop waiting after 10 s.
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                subprocess.run(["pkill", "-KILL", "-g", str(proc.pid)],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                out, err = proc.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
                out, err = b"", b""
            code, status = None, "timeout"
    wall = time.monotonic() - start
    return {"test": test["name"], "category": test["category"],
            "expected": test["expected"], "size": test["size"],
            "status": status, "exit_code": code,
            "class": classify(test["expected"], status),
            "wall_time": round(wall, 3),
            "stdout": out.decode("utf-8", "replace")[-OUTPUT_CAP:],
            "stderr": err.decode("utf-8", "replace")[-OUTPUT_CAP:]}


def official_rows(corpus):
    """Status of the 'official' checker per test, from results.json."""
    path = corpus / "results.json"
    if not path.exists():
        return {}
    data = json.loads(path.read_text())
    return {r["test"]: r["status"] for r in data.get("results", [])
            if r.get("checker") == "official"}


def table(rows, header):
    widths = [max(len(str(r[i])) for r in [header] + rows) for i in range(len(header))]
    line = lambda r: "  ".join(str(c).rjust(w) if i else str(c).ljust(w)
                               for i, (c, w) in enumerate(zip(r, widths)))
    print(line(header))
    print("  ".join("-" * w for w in widths))
    for r in rows:
        print(line(r))


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("filters", nargs="*", help="test-name substrings")
    ap.add_argument("--checker", default=DEFAULT_CHECKER,
                    help=f"shell command; $IN is the test path, stdin is the test "
                         f"(default: {DEFAULT_CHECKER!r})")
    ap.add_argument("--corpus", default=str(ROOT / "corpus" / "arena"))
    ap.add_argument("--timeout", type=float, default=60.0,
                    help="seconds per test (default 60)")
    ap.add_argument("--arena-timeouts", action="store_true",
                    help="use the per-test 'timeout' from corpus/arena/results.json "
                         "where it is set (the arena's own limits), else --timeout")
    ap.add_argument("--jobs", "-j", type=int, default=1,
                    help="tests to run in parallel (default 1)")
    ap.add_argument("--skip", action="append", default=[],
                    help="skip tests whose name contains this substring (repeatable)")
    ap.add_argument("--max-size", type=int, default=None,
                    help="skip tests larger than this many bytes")
    ap.add_argument("--output", default=str(ROOT / "build" / "arena-results.json"))
    ap.add_argument("--compare-official", action="store_true",
                    help="list tests where the status differs from the 'official' "
                         "checker in corpus/arena/results.json")
    ap.add_argument("--quiet", "-q", action="store_true", help="no per-test lines")
    args = ap.parse_args()

    corpus = pathlib.Path(args.corpus).resolve()
    if not (corpus / "good").is_dir():
        sys.exit(f"run-arena: no corpus at {corpus}; run scripts/fetch-arena.sh")

    selected, skipped = [], []
    for t in discover(corpus):
        if args.filters and not any(f in t["name"] for f in args.filters):
            continue
        if any(s in t["name"] for s in args.skip) or \
                (args.max_size is not None and t["size"] > args.max_size):
            skipped.append(t)
            continue
        selected.append(t)

    limits = {}
    if args.arena_timeouts:
        data = json.loads((corpus / "results.json").read_text())
        limits = {t["name"]: float(t["timeout"]) for t in data["tests"] if t.get("timeout")}

    print(f"run-arena: checker: {args.checker}")
    print(f"run-arena: {len(selected)} tests, {len(skipped)} skipped, "
          f"timeout {args.timeout:g}s{' (arena limits where set)' if limits else ''}, "
          f"jobs {args.jobs}")
    start = time.monotonic()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = {pool.submit(run_one, t, args.checker,
                            limits.get(t["name"], args.timeout)): t for t in selected}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            if not args.quiet:
                print(f"  {r['class']:<15} {r['status']:<9} {r['wall_time']:8.2f}s  {r['test']}",
                      flush=True)
    total = time.monotonic() - start
    results.sort(key=lambda r: r["test"])

    counts = collections.Counter(r["class"] for r in results)
    wrong = [r for r in results if r["class"] == "WRONG ACCEPT"]

    print()
    if wrong:
        bar = "!" * 72
        print(bar)
        print(f"!!! SOUNDNESS FAILURE: {len(wrong)} WRONG ACCEPT(S) "
              f"(checker accepted a bad/ test)")
        for r in wrong:
            print(f"!!!   {r['test']}")
        print(bar)
        print()

    print("Summary")
    table([[c, counts.get(c, 0)] for c in CLASSES] + [["total", len(results)]],
          ["class", "tests"])

    print("\nPer category")
    cats = sorted({r["category"] for r in results})
    short = ["WRONG ACC", "ok acc", "ok rej", "wrong rej", "declined", "error", "timeout"]
    rows = []
    for c in cats:
        cc = collections.Counter(r["class"] for r in results if r["category"] == c)
        tsum = sum(r["wall_time"] for r in results if r["category"] == c)
        rows.append([c] + [cc.get(k, 0) for k in CLASSES] + [f"{tsum:.1f}"])
    table(rows, ["category"] + short + ["time s"])

    others = [r for r in results if r["class"] in ("wrong reject", "error", "timeout")]
    if others:
        print("\nWrong rejects, errors and timeouts")
        for r in others:
            print(f"  {r['class']:<13} exit={r['exit_code']}  {r['test']}")

    if skipped:
        print("\nSkipped")
        for t in skipped:
            print(f"  {t['size']:>12} bytes  {t['name']}")

    diffs = []
    if args.compare_official:
        off = official_rows(corpus)
        diffs = [(r["test"], r["status"], off.get(r["test"])) for r in results
                 if off.get(r["test"]) != r["status"]]
        print(f"\nDifferences from 'official' in results.json: {len(diffs)}")
        for name, ours, theirs in diffs:
            print(f"  {name}: this run {ours}, results.json {theirs}")

    print(f"\nTotal wall time: {total:.1f}s "
          f"(sum of per-test times {sum(r['wall_time'] for r in results):.1f}s)")

    out = pathlib.Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({
        "checker": args.checker, "timeout": args.timeout,
        "arena_timeouts": bool(limits), "corpus": str(corpus),
        "date": time.strftime("%Y-%m-%d %H:%M:%S %Z"), "total_wall_time": round(total, 3),
        "counts": {c: counts.get(c, 0) for c in CLASSES},
        "skipped": [t["name"] for t in skipped],
        "official_differences": [dict(test=a, status=b, official=c) for a, b, c in diffs],
        "results": results}, indent=1))
    print(f"run-arena: wrote {out}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
