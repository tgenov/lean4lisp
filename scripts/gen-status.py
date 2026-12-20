#!/usr/bin/env python3
"""scripts/gen-status.py -- generate live TCB, traceability, proof, and mutant
metrics in README.md from repository sources and `scripts/tcb-size.sh`.

Never edit the generated block in README.md by hand; regenerate with:
    python3 scripts/gen-status.py
CI checks `git diff --exit-code README.md` so hand-typed numbers cannot drift.
"""
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
START_MARKER = "<!-- GENERATED:STATUS:START (do not edit by hand; run `python3 scripts/gen-status.py`) -->"
END_MARKER = "<!-- GENERATED:STATUS:END -->"


def parse_tcb_size():
    out = subprocess.check_output(["sh", "scripts/tcb-size.sh"], cwd=ROOT, text=True)
    metrics = {}
    kernel_cl = 0
    for line in out.splitlines():
        m = re.match(r"^(.*?)\s+(\d+)\s*$", line)
        if not m:
            continue
        key, val = m.group(1).strip(), int(m.group(2))
        metrics[key] = val
        if key.startswith("src/kernel/") and key.endswith(".lisp"):
            kernel_cl += val
    metrics["src/kernel/*.lisp"] = kernel_cl
    return metrics


def count_kc_contracts():
    total = 0
    files = sorted(glob.glob(os.path.join(ROOT, "kernel", "*.kc")))
    for f in files:
        for line in open(f, encoding="utf-8"):
            if line.startswith(";; CONTRACT  "):
                total += 1
    return len(files), total


def count_traceability():
    path = os.path.join(ROOT, "doc", "TRACEABILITY.md")
    text = open(path, encoding="utf-8").read()
    in_decltt = False
    cl_rules = 0
    decltt_rules = 0
    for line in text.splitlines():
        if line.startswith("## Declarative type theory"):
            in_decltt = True
            continue
        if line.startswith("| `"):
            if in_decltt:
                decltt_rules += 1
            else:
                cl_rules += 1
    return cl_rules, decltt_rules


def count_mutants():
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import mutants as m
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "mutate_decltt", os.path.join(ROOT, "scripts", "mutate-decltt.py")
    )
    md = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(md)
    return len(m.MUTANTS), len(m.EQUIVALENT), len(md.SPEC_MUTANTS)


def strip_lean_comments(text):
    # Strip nested /- ... -/ block comments and -- ... line comments.
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def count_lean_proofs():
    files = sorted(glob.glob(os.path.join(ROOT, "meta", "proofs", "*.lean")))
    core = [f for f in files if os.path.basename(f).startswith(("O_", "DeclTT"))]
    sorries = 0
    for f in core:
        code = strip_lean_comments(open(f, encoding="utf-8").read())
        sorries += len(re.findall(r"\bsorry\b", code))
    return len(core), sorries


def build_block():
    tcb = parse_tcb_size()
    kc_files, kc_contracts = count_kc_contracts()
    cl_rules, decltt_rules = count_traceability()
    n_mut, n_eq, n_spec_mut = count_mutants()
    lean_mods, lean_sorries = count_lean_proofs()

    lines = [
        START_MARKER,
        "### Generated Metrics (live from source)",
        "",
        "| Metric | Value | Source |",
        "|---|---:|---|",
        f"| **KC kernel (`kernel/*.kc`, {kc_files} files)** | **{tcb['TOTAL kernel/*.kc']:,} LOC** ({kc_contracts} `;; CONTRACT` functions) | `scripts/tcb-size.sh` |",
        f"| **Minimal certified path (`kernel/*.kc` + `interp.lisp`)** | **{tcb['TOTAL with interp.lisp']:,} LOC** (`interp.lisp`: {tcb['kc/ref/interp.lisp']:,} LOC; +{tcb['TOTAL CL dependencies']:,} CL driver/verdict = **{tcb['TOTAL certified (interp.lisp)']:,} LOC**) | `scripts/tcb-size.sh` |",
        f"| **Python reference path (`kernel/*.kc` + `interp.py`)** | **{tcb['TOTAL with interp.py']:,} LOC** (`interp.py`: {tcb['kc/ref/interp.py']:,} LOC) | `scripts/tcb-size.sh` |",
        f"| **Standalone C11 path (`kernel/*.kc` + `interp.c`, zero CL)** | **{tcb['TOTAL with interp.c (no CL)']:,} LOC** (`interp.c`: {tcb['kc/ref/interp.c']:,} LOC) | `scripts/tcb-size.sh` |",
        f"| **CL prototype TCB (`src/kernel/` + verdict/reader)** | **{tcb['TOTAL (trusted)']:,} LOC** (`src/kernel/`: {tcb['src/kernel/*.lisp']:,} LOC) | `scripts/tcb-size.sh` |",
        f"| **Spec-to-code traceability** | **{cl_rules} kernel rules**, **{decltt_rules} `DeclTT` constructors** | [doc/TRACEABILITY.md](doc/TRACEABILITY.md) |",
        f"| **Mechanised Lean 4 proofs (`meta/proofs/`)** | **{lean_mods} modules**, **{lean_sorries} `sorry`** | `meta/proofs/O_*.lean`, `DeclTT*.lean` |",
        f"| **Curated kernel & spec mutants** | **{n_mut} kernel** (+{n_eq} equiv), **{n_spec_mut} `DeclTT` spec** | `scripts/mutants.py`, `scripts/mutate-decltt.py` |",
        END_MARKER,
    ]
    return "\n".join(lines)


def main():
    readme_path = os.path.join(ROOT, "README.md")
    text = open(readme_path, encoding="utf-8").read()
    block = build_block()
    if START_MARKER in text and END_MARKER in text:
        new_text = re.sub(
            re.escape(START_MARKER) + r".*?" + re.escape(END_MARKER),
            lambda _: block,
            text,
            count=1,
            flags=re.DOTALL,
        )
    else:
        anchor = "### No-trusted-prelude guarantee"
        if anchor not in text:
            print(f"error: anchor {anchor!r} not found in README.md", file=sys.stderr)
            sys.exit(1)
        new_text = text.replace(anchor, block + "\n\n" + anchor, 1)
    open(readme_path, "w", encoding="utf-8").write(new_text)
    print("updated README.md generated status block")


if __name__ == "__main__":
    main()
