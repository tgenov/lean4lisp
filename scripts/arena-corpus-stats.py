#!/usr/bin/env -S python3 -I
"""arena-corpus-stats.py -- summarise the Lean Kernel Arena corpus.

Usage: python3 -I scripts/arena-corpus-stats.py [corpus/arena] [--json OUT]

Reads corpus/arena/{good,bad}/**/*.ndjson and corpus/arena/results.json as
data (never executes them) and prints Markdown tables: counts per category
and outcome, the largest files, declaration and expression kinds, export
header versions, unknown record keys, and the tests that use only
axiom/def/thm declarations with no proj or literal expressions.
"""
import collections
import json
import pathlib
import sys

DECL_KINDS = {"axiom", "def", "thm", "opaque", "quot", "inductive"}
NAME_KINDS = {"str", "num"}
LEVEL_KINDS = {"succ", "max", "imax", "param"}
EXPR_KINDS = {"bvar", "sort", "const", "app", "lam", "forallE", "letE",
              "proj", "natVal", "strVal", "mdata"}
INDEX_KEYS = {"in", "il", "ie"}
# Expression kinds outside the M1 kernel (README: no proj, no literals).
NON_CORE_EXPRS = {"proj", "natVal", "strVal", "mdata"}
CORE_DECLS = {"axiom", "def", "thm"}


def test_name(dest, path):
    rel = path.relative_to(dest)
    return rel.parts[0], str(rel.relative_to(rel.parts[0]).with_suffix(""))


def category(name):
    return name.split("/")[0] if "/" in name else name


def scan(path):
    decls = collections.Counter()
    exprs = collections.Counter()
    unknown = collections.Counter()
    header = None
    with path.open("rb") as fh:
        for lineno, raw in enumerate(fh, 1):
            raw = raw.strip()
            if not raw:
                continue
            rec = json.loads(raw)
            if lineno == 1 and "meta" in rec:
                header = rec["meta"]
                continue
            keys = set(rec) - INDEX_KEYS
            if "ie" in rec:
                for k in keys:
                    (exprs if k in EXPR_KINDS else unknown)[k if k in EXPR_KINDS else "ie:" + k] += 1
            elif "il" in rec:
                for k in keys - LEVEL_KINDS:
                    unknown["il:" + k] += 1
            elif "in" in rec:
                for k in keys - NAME_KINDS:
                    unknown["in:" + k] += 1
            else:
                for k in keys:
                    if k in DECL_KINDS:
                        decls[k] += 1
                    else:
                        unknown["decl:" + k] += 1
    return header, decls, exprs, unknown


def main(argv):
    args = [a for a in argv if not a.startswith("--")]
    out_json = None
    if "--json" in argv:
        out_json = argv[argv.index("--json") + 1]
        args = [a for a in args if a != out_json]
    dest = pathlib.Path(args[0] if args else "corpus/arena")
    meta = json.loads((dest / "results.json").read_text())
    rtests = {t["name"]: t for t in meta["tests"]}

    rows = []
    for p in sorted(dest.glob("*/**/*.ndjson")):
        bucket, name = test_name(dest, p)
        header, decls, exprs, unknown = scan(p)
        lean = (header or {}).get("lean", {}).get("version", "?")
        exporter = (header or {}).get("exporter", {}).get("name", "?")
        fmt = (header or {}).get("format", {}).get("version", "?")
        core = (set(decls) <= CORE_DECLS and not (set(exprs) & NON_CORE_EXPRS)
                and not unknown)
        rows.append(dict(name=name, bucket=bucket, category=category(name),
                         outcome={"good": "accept", "bad": "reject"}[bucket],
                         size=p.stat().st_size, lean=lean, exporter=exporter,
                         format=fmt, decls=dict(decls), exprs=dict(exprs),
                         unknown=dict(unknown), core_only=core))

    pr = print
    pr("## Counts per category and outcome\n")
    pr("| Category | accept (good/) | reject (bad/) | Total | Bytes |")
    pr("|---|---:|---:|---:|---:|")
    cats = collections.defaultdict(lambda: collections.Counter())
    for r in rows:
        cats[r["category"]][r["outcome"]] += 1
        cats[r["category"]]["bytes"] += r["size"]
    for c in sorted(cats):
        v = cats[c]
        pr(f"| {c} | {v['accept']} | {v['reject']} | {v['accept'] + v['reject']} | {v['bytes']} |")
    tot = collections.Counter(r["outcome"] for r in rows)
    pr(f"| **total** | {tot['accept']} | {tot['reject']} | {len(rows)} | {sum(r['size'] for r in rows)} |")

    pr("\n## Tests in results.json that are not in the tarball\n")
    pr("| Test | Outcome | Bytes | Lines |")
    pr("|---|---|---:|---:|")
    have = {r["name"] for r in rows}
    for t in sorted(rtests.values(), key=lambda t: (t.get("outcome") or "", t["name"])):
        if t["name"] not in have:
            pr(f"| {t['name']} | {t.get('outcome')} | {t.get('size', '?')} | {t.get('lines', '?')} |")

    pr("\n## Largest files\n")
    pr("| Test | Outcome | Bytes |")
    pr("|---|---|---:|")
    for r in sorted(rows, key=lambda r: -r["size"])[:15]:
        pr(f"| {r['name']} | {r['outcome']} | {r['size']} |")

    pr("\n## Export headers\n")
    hdr = collections.Counter((r["exporter"], r["format"], r["lean"]) for r in rows)
    pr("| Exporter | Format | Lean | Tests |")
    pr("|---|---|---|---:|")
    for (e, f, l), n in hdr.most_common():
        pr(f"| {e} | {f} | {l} | {n} |")

    pr("\n## Declaration and expression kinds (number of tests that use each)\n")
    use = collections.Counter()
    for r in rows:
        for k in r["decls"]:
            use["decl " + k] += 1
        for k in r["exprs"]:
            use["expr " + k] += 1
    pr("| Kind | Tests |")
    pr("|---|---:|")
    for k, n in sorted(use.items()):
        pr(f"| {k} | {n} |")

    unk = collections.Counter()
    for r in rows:
        unk.update(r["unknown"])
    pr("\n## Unknown record keys\n")
    pr(", ".join(f"`{k}` ({n})" for k, n in unk.most_common()) if unk else "None.")

    core = [r for r in rows if r["core_only"]]
    pr("\n## Tests with only axiom/def/thm and no proj/natVal/strVal/mdata\n")
    pr(f"{len(core)} tests: "
       f"{sum(r['outcome'] == 'accept' for r in core)} accept, "
       f"{sum(r['outcome'] == 'reject' for r in core)} reject.\n")
    pr("| Test | Outcome | Bytes | Declarations |")
    pr("|---|---|---:|---|")
    for r in sorted(core, key=lambda r: (r["category"], r["outcome"], r["name"])):
        d = ", ".join(f"{k} {v}" for k, v in sorted(r["decls"].items()))
        pr(f"| {r['name']} | {r['outcome']} | {r['size']} | {d} |")

    if out_json:
        pathlib.Path(out_json).write_text(json.dumps(rows, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
