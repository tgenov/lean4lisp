#!/usr/bin/env python3
"""Static C recursion audit for kc/ref/interp.c (IP-5).

Builds the static call graph of kc/ref/interp.c via `cc -O0 -fcallgraph-info`,
finds all recursive strongly connected components (Tarjan SCC), and verifies:
  - 0 unexcused recursive cycles (every cycle is listed in kc/ref/recursion-allowed.txt)
  - 0 stale entries in kc/ref/recursion-allowed.txt
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTERP_C = os.path.join(ROOT, "kc", "ref", "interp.c")
ALLOW_FILE = os.path.join(ROOT, "kc", "ref", "recursion-allowed.txt")
CC = os.environ.get("CC", "cc")


def parse_allowlist(path: str) -> dict[str, str]:
    allowed = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            if ":" not in s:
                raise ValueError(f"bad allowlist line: {s!r}")
            fns, reason = s.split(":", 1)
            key = ",".join(sorted(x.strip() for x in fns.split(",") if x.strip()))
            allowed[key] = reason.strip()
    return allowed


def extract_sccs(ci_path: str):
    adj = defaultdict(set)
    nodes = set()
    node_re = re.compile(r'node: \{ title: "[^"]*:([^"]+)"')
    edge_re = re.compile(r'edge: \{ sourcename: "[^"]*:([^"]+)" targetname: "[^"]*:([^"]+)"')
    with open(ci_path, encoding="utf-8") as f:
        for line in f:
            m = node_re.match(line)
            if m:
                nodes.add(m.group(1))
                continue
            m = edge_re.match(line)
            if m:
                adj[m.group(1)].add(m.group(2))

    idx_counter = [0]
    stack, on_stack, low, idx, sccs = [], set(), {}, {}, []

    def strongconnect(v):
        idx[v] = low[v] = idx_counter[0]
        idx_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(adj[v]):
            if w not in nodes:
                continue
            if w not in idx:
                strongconnect(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            if len(comp) > 1 or (len(comp) == 1 and comp[0] in adj[comp[0]]):
                sccs.append(",".join(sorted(comp)))

    for n in sorted(nodes):
        if n not in idx:
            strongconnect(n)
    return len(nodes), sorted(sccs)


def main() -> int:
    allowed = parse_allowlist(ALLOW_FILE)
    with tempfile.TemporaryDirectory(prefix="l4l-recaudit-") as tmp:
        obj = os.path.join(tmp, "interp.o")
        ci = os.path.join(tmp, "interp.ci")
        r = subprocess.run(
            [CC, "-std=c11", "-O0", "-fcallgraph-info", "-c",
             "-D_POSIX_C_SOURCE=200809L", INTERP_C, "-o", obj],
            cwd=ROOT, capture_output=True, text=True,
        )
        if r.returncode != 0 or not os.path.exists(ci):
            print(f"recursion-audit FAILED to build callgraph:\n{r.stderr}", file=sys.stderr)
            return 1
        nfuncs, sccs = extract_sccs(ci)

    scc_set = set(sccs)
    allow_set = set(allowed.keys())
    unexcused = sorted(scc_set - allow_set)
    stale = sorted(allow_set - scc_set)

    if unexcused or stale:
        print("RECURSION-AUDIT FAILED:", file=sys.stderr)
        for u in unexcused:
            print(f"  UNEXCUSED cycle: {u}", file=sys.stderr)
        for st in stale:
            print(f"  STALE allowlist entry: {st}", file=sys.stderr)
        return 1

    print(f"recursion-audit PASS: {nfuncs} functions, {len(sccs)} documented cycles, 0 unexcused cycles, 0 stale entries")
    return 0


if __name__ == "__main__":
    sys.exit(main())
