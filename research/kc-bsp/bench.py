"""Reproduce the KC-BSP pilot from the pinned Arena archive."""
import argparse
import hashlib
import json
import os
import platform
import resource
import subprocess
import sys
import tarfile
import tempfile
import time
from collections import Counter
from pathlib import Path

from graph import analyze, predecessors, summary
from trace_kc import ROOT, NodeLimit, Trace, kc, run

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / "corpus.json").read_text())
# Keep this ordering consistent with kc-bridge.lisp. The offline reader
# checks constructor/function declarations on every run.
KERNEL = "level name expr subst context env reduce defeq infer decl inductive quot"
PROCS, BARRIERS = [1, 8, 32, 256], [0, 0.1, 1]
ENTRY = "check-declaration"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def constant(program, text):
    """Read an encoded value without consuming Python stack on deep exports."""
    forms = kc.read_source(text)
    if len(forms) != 1:
        raise ValueError("expected exactly one encoded KC value")
    pending, done = [(forms[0], False)], []
    while pending:
        obj, ready = pending.pop()
        if type(obj) is int:
            done.append(obj)
        elif ready:
            arity = len(obj) - 1
            start = len(done) - arity
            done[start:] = [(str(obj[0]), *done[start:])]
        else:
            if (not isinstance(obj, list) or not obj or not kc.is_sym(obj[0])
                    or program.get(obj[0]) != ("ctor", len(obj) - 1)):
                raise ValueError("malformed encoded KC constructor")
            pending.append((obj, True))
            pending.extend((field, False) for field in reversed(obj[1:]))
    return done[0]


def names(encoded):
    while encoded != ("Nil",):
        tag, name, encoded = encoded
        if tag != "Cons":
            raise ValueError("malformed name list")
        out = []
        kc.show_value(name, out)
        yield "".join(out)


def read_items(path, program):
    with path.open() as stream:
        for line in stream:
            codepoints, = kc.read_source(line)
            label = "".join(map(chr, codepoints))
            owned = list(names(constant(program, next(stream))))
            refs = list(names(constant(program, next(stream))))
            yield label, owned, refs, constant(program, next(stream))


def reset():
    kc.INFO.clear()
    kc.HC.clear()
    kc.memo_clear()


def classification(result):
    if result[0] == "value":
        if result[1][0] != "Ok":
            raise ValueError("invalid check-declaration result")
        return "Ok"
    return result[1][0]


def equivalent(left, right):
    if len(left) != len(right) or left[0] != right[0]:
        return False
    for a, b in zip(left[1:], right[1:]):
        if kc.has_closure(a) or kc.has_closure(b):
            raise ValueError("closure-containing output cannot be compared with KC equality")
        if not kc.kc_equal(a, b):
            return False
    return True


def baseline(program, items, fuel):
    reset()
    env, counts = ("Leaf",), Counter()
    real, cpu = time.perf_counter(), time.process_time()
    for _, _, _, item in items:
        result = kc.run(program, ENTRY, [env, item], fuel=fuel)
        status = classification(result)
        counts[status] += 1
        if status == "Ok":
            env = result[1][1]
    return {"wall_s": time.perf_counter() - real, "cpu_s": time.process_time() - cpu,
            "outcomes": dict(counts)}


def capture(program, items, fuel, stride, limit, target, save_traces):
    reset()
    env, rows = ("Leaf",), []
    for i, (name, owned, refs, item) in enumerate(items):
        if i % stride == 0:
            trace = Trace(limit)
            real, cpu = time.perf_counter(), time.process_time()
            try:
                observed = run(program, ENTRY, [env, item], fuel, trace)
                censored = False
            except NodeLimit:
                censored = True
            timing = {"trace_wall_s": time.perf_counter() - real,
                      "trace_cpu_s": time.process_time() - cpu}
        if i % stride == 0:
            reference_start = time.process_time()
        canonical = kc.run(program, ENTRY, [env, item], fuel=fuel)
        if i % stride == 0:
            timing["paired_reference_cpu_s"] = time.process_time() - reference_start
        status = classification(canonical)
        if i % stride == 0:
            row = {"index": i, "name": name, "outcome": status, "censored": censored,
                   "recorded_nodes": len(trace.nodes), **timing}
            if not censored:
                row["agrees"] = equivalent(observed, canonical)
                row["peak_cek_frames"] = trace.peak_stack
                row["repetition"] = dict(trace.repeated)
                expected = set(refs) - set(owned)
                probes = trace.environment_probes - set(owned)
                row["environment_probes"] = {
                    "both": len(expected & probes),
                    "static_only": len(expected - probes),
                    "probe_only": len(probes - expected),
                }
                row["graphs"] = summary(trace.nodes, PROCS, BARRIERS)
            rows.append(row)
            if save_traces:
                target.mkdir(exist_ok=True, parents=True)
                with (target / f"{i:05}.json").open("w") as stream:
                    json.dump({"schema": 1, "name": name, "outcome": status,
                               "censored": censored, "nodes": trace.nodes}, stream)
        if status == "Ok":
            env = canonical[1][1]
    return rows


def syntactic_graph(items):
    owners, nodes, deps = {}, [], []
    external = 0
    for i, (_, owned, refs, item) in enumerate(items):
        parents = set()
        for ref in set(refs) - set(owned):
            if ref in owners:
                parents.add(owners[ref])
            else:
                external += 1
        deps.append(parents)
        nodes.append((item[0], -1, (), -1, 0))
        for name in owned:
            owners.setdefault(name, i)
    return dict(analyze(nodes, deps), unresolved_references=external)


def workload(archive, spec, args, scratch, program):
    member = spec["path"]
    source, encoded = scratch / "input.ndjson", scratch / "encoded"
    entry = archive.getmember(member)
    if not entry.isfile():
        raise ValueError(f"expected a regular archive member: {member}")
    source.write_bytes(archive.extractfile(entry).read())
    subprocess.run([args.sbcl, "--dynamic-space-size", "4096", "--script",
                    str(HERE / "encode.lisp"), str(source), str(encoded)], check=True)
    items = list(read_items(encoded, program))
    print(f"{member}: {len(items)} inputs, timing reference", file=sys.stderr, flush=True)
    baselines = [baseline(program, items, args.fuel) for _ in range(args.repeats)]
    print(f"{member}: tracing", file=sys.stderr, flush=True)
    rows = capture(program, items, args.fuel, spec["stride"], args.node_limit,
                   args.output / Path(member).with_suffix(""), args.save_traces)
    return {**spec, "sha256": digest(source), "declarations": len(items),
            "baseline": baselines, "syntax": syntactic_graph(items), "traces": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--sbcl", default=os.getenv("SBCL", "sbcl"))
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--fuel", type=int, default=100_000)
    parser.add_argument("--node-limit", type=int, default=100_000)
    parser.add_argument("--save-traces", action="store_true")
    parser.add_argument("--match", default="", help="only run manifest paths containing this string")
    args = parser.parse_args()
    if min(args.repeats, args.fuel, args.node_limit) < 1:
        parser.error("repeats, fuel and node limit must be positive")
    selected = [spec for spec in MANIFEST["workloads"] if args.match in spec["path"]]
    if not selected:
        parser.error("no matching workload")
    if digest(args.archive) != MANIFEST["sha256"]:
        parser.error("archive SHA-256 does not match corpus.json")
    args.output.mkdir(parents=True, exist_ok=True)
    paths = [ROOT / "kernel" / f"{name}.kc" for name in KERNEL.split()]
    program = kc.load_program(paths)
    inputs = paths + sorted((ROOT / "src").rglob("*.lisp")) + [
        ROOT / relative for relative in (
            "lean4lisp.asd", "kc/ref/interp.lisp", "kc/compile.lisp", "scripts/sbcl-env.lisp")
    ] + [Path(kc.__file__)] + [
        HERE / name for name in ("encode.lisp", "bench.py", "graph.py", "trace_kc.py", "corpus.json")
    ]
    result = {
        "schema": 1, "archive_sha256": MANIFEST["sha256"], "fuel": args.fuel,
        "node_limit": args.node_limit, "repeats": args.repeats,
        "host": platform.platform(), "python": platform.python_version(),
        "hash_seed": os.getenv("PYTHONHASHSEED"),
        "sbcl": subprocess.check_output([args.sbcl, "--version"], text=True).strip(),
        "core_revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "source_sha256": {str(p.relative_to(ROOT)): digest(p) for p in inputs},
        "workloads": [],
    }
    with tempfile.TemporaryDirectory() as tmp, tarfile.open(args.archive, "r:gz") as archive:
        for spec in selected:
            result["workloads"].append(workload(archive, spec, args, Path(tmp), program))
            usage = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
            result["harness_peak_rss_bytes"] = usage if sys.platform == "darwin" else usage * 1024
            (args.output / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    return int(any(row.get("agrees") is False for case in result["workloads"] for row in case["traces"]))


if __name__ == "__main__":
    sys.exit(main())
