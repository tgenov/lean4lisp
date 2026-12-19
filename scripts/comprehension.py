#!/usr/bin/env python3
"""Certified comprehension tools for Lean4Lisp (COMPREHENSION-PLAN.md CP-2..CP-6).

Architectural invariant: Untrusted Proposer, Certified Kernel Verifier.
Every structural claim (backward slice, opacity boundary, milestone DAG,
axiom stratum) is emitted as a standalone NDJSON 3.1.0 artifact and discharged
by the untouched certified KC kernel (build/kc-interp + kernel/*.kc).

Zero external dependencies (Python 3 standard library only).
"""

import argparse
import collections
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

STANDARD_AXIOMS = ("propext", "Quot.sound", "Classical.choice")
KC_KERNEL_ORDER = [
    "name", "level", "expr", "subst", "context", "env",
    "reduce", "defeq", "literal", "infer", "decl",
    "inductive", "nested", "quot", "export",
]


def repo_root():
    return os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def find_kc_interp(fast=False):
    root = repo_root()
    env_key = "L4L_KC_C_NATIVE" if fast else "L4L_KC_C_INTERP"
    name = "kc-native" if fast else "kc-interp"
    candidates = [
        os.environ.get(env_key),
        os.path.join(root, "build", name),
        os.path.join("build", name),
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise RuntimeError(f"cannot find executable build/{name}; run 'make kc-c kc-native'")


def kc_kernel_files():
    root = repo_root()
    files = [os.path.join(root, "kernel", f"{k}.kc") for k in KC_KERNEL_ORDER]
    for f in files:
        if not os.path.isfile(f):
            raise RuntimeError(f"missing KC kernel file: {f}")
    return files


def run_kc_check(ndjson_path, *, fast=False, jobs=1, fuel=None,
                 no_axioms=False, allow_standard_axioms=False, allow_axioms=None,
                 show_name=None, hashes=False, strict_names=False):
    exe = find_kc_interp(fast=fast)
    cmd = [exe]
    if not fast:
        cmd.extend(kc_kernel_files())
    cmd.extend(["--check-export", ndjson_path])
    if jobs and jobs > 1:
        cmd.extend(["--jobs", str(jobs)])
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    if no_axioms:
        cmd.append("--no-axioms")
    elif allow_standard_axioms:
        cmd.append("--allow-standard-axioms")
    elif allow_axioms is not None:
        if len(allow_axioms) == 0:
            cmd.append("--no-axioms")
        else:
            cmd.extend(["--allow-axioms", ",".join(allow_axioms)])
    if show_name:
        cmd.extend(["--show", show_name])
        if hashes:
            cmd.append("--hashes")
        if strict_names:
            cmd.append("--strict-names")
    proc = subprocess.run(cmd, capture_output=True, text=True)
    return proc.returncode, proc.stdout, proc.stderr


# ---------------------------------------------------------------------
# NDJSON 3.1.0 parser, dependency extractor, and compact re-indexing writer
# ---------------------------------------------------------------------

class DeclRecord:
    __slots__ = ("idx", "kind", "raw", "names", "primary_name")

    def __init__(self, idx, kind, raw, names, primary_name):
        self.idx = idx
        self.kind = kind
        self.raw = raw
        self.names = names
        self.primary_name = primary_name


class ExportFile:
    def __init__(self, path):
        self.path = path
        self.meta = None
        self.names = {0: None}       # id -> ("str", pre, s) | ("num", pre, i) | None
        self.levels = {0: ("zero",)} # id -> raw dict without "il"
        self.exprs = {}              # id -> raw dict without "ie"
        self.decls = []              # list of DeclRecord in file order
        self.name_to_str = {0: "[anonymous]"}
        self.decl_by_name = {}       # canonical display str -> DeclRecord
        self._expr_deps_cache = {}   # expr_id -> (frozenset(name_ids), has_natlit, has_strlit)
        self._load(path)

    def _resolve_name(self, nid):
        if nid in self.name_to_str:
            return self.name_to_str[nid]
        stack = []
        cur = nid
        while cur not in self.name_to_str:
            entry = self.names[cur]
            stack.append((cur, entry))
            cur = entry[1]
        for cid, entry in reversed(stack):
            kind, pre, val = entry
            pstr = self.name_to_str[pre]
            if pre == 0:
                s = str(val)
            else:
                s = f"{pstr}.{val}"
            self.name_to_str[cid] = s
        return self.name_to_str[nid]

    def _load(self, path):
        with open(path, "r", encoding="utf-8") as f:
            for line_no, line in enumerate(f, 1):
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                if line_no == 1 and "meta" in obj:
                    self.meta = obj
                    continue
                if "in" in obj:
                    nid = obj["in"]
                    if "str" in obj:
                        self.names[nid] = ("str", obj["str"]["pre"], obj["str"]["str"])
                    elif "num" in obj:
                        self.names[nid] = ("num", obj["num"]["pre"], obj["num"]["i"])
                    continue
                if "il" in obj:
                    lid = obj["il"]
                    d = {k: v for k, v in obj.items() if k != "il"}
                    self.levels[lid] = d
                    continue
                if "ie" in obj:
                    eid = obj["ie"]
                    d = {k: v for k, v in obj.items() if k != "ie"}
                    self.exprs[eid] = d
                    continue
                for kind in ("axiom", "def", "thm", "opaque", "inductive", "quot"):
                    if kind in obj:
                        body = obj[kind]
                        if kind == "inductive":
                            nids = []
                            for t in body.get("types", []):
                                nids.append(t["name"])
                            for c in body.get("ctors", []):
                                nids.append(c["name"])
                            for r in body.get("recs", []):
                                nids.append(r["name"])
                            strs = [self._resolve_name(n) for n in nids]
                            primary = strs[0] if strs else "?"
                        else:
                            nid = body["name"]
                            primary = self._resolve_name(nid)
                            strs = [primary]
                        rec = DeclRecord(len(self.decls), kind, obj, strs, primary)
                        self.decls.append(rec)
                        for s in strs:
                            self.decl_by_name[s] = rec
                        break

    def expr_deps(self, eid):
        """Return (frozenset of referenced name_ids, has_natlit, has_strlit)."""
        if eid in self._expr_deps_cache:
            return self._expr_deps_cache[eid]
        # Iterative post-order traversal to avoid Python recursion limits on deep terms.
        stack = [(eid, False)]
        while stack:
            cur, done = stack.pop()
            if cur in self._expr_deps_cache:
                continue
            node = self.exprs[cur]
            if not done:
                children = []
                if "app" in node:
                    children.extend([node["app"]["fn"], node["app"]["arg"]])
                elif "lam" in node:
                    children.extend([node["lam"]["type"], node["lam"]["body"]])
                elif "forallE" in node:
                    children.extend([node["forallE"]["type"], node["forallE"]["body"]])
                elif "letE" in node:
                    children.extend([node["letE"]["type"], node["letE"]["value"], node["letE"]["body"]])
                elif "proj" in node:
                    children.append(node["proj"]["struct"])
                elif "mdata" in node:
                    children.append(node["mdata"]["expr"])
                unseen = [c for c in children if c not in self._expr_deps_cache]
                if unseen:
                    stack.append((cur, True))
                    for c in unseen:
                        stack.append((c, False))
                    continue
            names = set()
            has_nat = False
            has_str = False
            if "const" in node:
                names.add(node["const"]["name"])
            elif "proj" in node:
                names.add(node["proj"]["typeName"])
                cn, hn, hs = self._expr_deps_cache[node["proj"]["struct"]]
                names.update(cn); has_nat |= hn; has_str |= hs
            elif "natVal" in node:
                has_nat = True
            elif "strVal" in node:
                has_str = True
            elif "app" in node:
                for c in (node["app"]["fn"], node["app"]["arg"]):
                    cn, hn, hs = self._expr_deps_cache[c]
                    names.update(cn); has_nat |= hn; has_str |= hs
            elif "lam" in node:
                for c in (node["lam"]["type"], node["lam"]["body"]):
                    cn, hn, hs = self._expr_deps_cache[c]
                    names.update(cn); has_nat |= hn; has_str |= hs
            elif "forallE" in node:
                for c in (node["forallE"]["type"], node["forallE"]["body"]):
                    cn, hn, hs = self._expr_deps_cache[c]
                    names.update(cn); has_nat |= hn; has_str |= hs
            elif "letE" in node:
                for c in (node["letE"]["type"], node["letE"]["value"], node["letE"]["body"]):
                    cn, hn, hs = self._expr_deps_cache[c]
                    names.update(cn); has_nat |= hn; has_str |= hs
            elif "mdata" in node:
                cn, hn, hs = self._expr_deps_cache[node["mdata"]["expr"]]
                names.update(cn); has_nat |= hn; has_str |= hs
            self._expr_deps_cache[cur] = (frozenset(names), has_nat, has_str)
        return self._expr_deps_cache[eid]

    def decl_expr_ids(self, rec, type_only=False):
        kind = rec.kind
        body = rec.raw[kind]
        eids = []
        if kind == "axiom" or kind == "quot":
            eids.append(body["type"])
        elif kind in ("def", "thm", "opaque"):
            eids.append(body["type"])
            if not type_only:
                eids.append(body["value"])
        elif kind == "inductive":
            for t in body.get("types", []):
                eids.append(t["type"])
            for c in body.get("ctors", []):
                eids.append(c["type"])
            for r in body.get("recs", []):
                eids.append(r["type"])
                for rule in r.get("rules", []):
                    eids.append(rule["rhs"])
        return eids

    def decl_direct_deps(self, rec, type_only=False):
        """Return set of declaration primary_names directly referenced by REC."""
        deps = set()
        has_nat = False
        has_str = False
        for eid in self.decl_expr_ids(rec, type_only=type_only):
            nids, hn, hs = self.expr_deps(eid)
            has_nat |= hn
            has_str |= hs
            for nid in nids:
                s = self._resolve_name(nid)
                d = self.decl_by_name.get(s)
                if d is not None and d.idx != rec.idx:
                    deps.add(d.primary_name)
        if has_nat:
            for req in ("Nat", "Bool"):
                d = self.decl_by_name.get(req)
                if d is not None and d.idx != rec.idx:
                    deps.add(d.primary_name)
        if has_str:
            for req in ("String", "Char", "List", "Nat", "UInt32", "Fin", "LT", "Nat.le"):
                d = self.decl_by_name.get(req)
                if d is not None and d.idx != rec.idx:
                    deps.add(d.primary_name)
        if rec.kind == "quot":
            for req in ("Eq", "Quot", "Quot.mk"):
                d = self.decl_by_name.get(req)
                if d is not None and d.idx != rec.idx:
                    deps.add(d.primary_name)
        return deps

    def backward_slice(self, target_names, stop_at_axioms=None):
        """Return sorted list of DeclRecords needed for TARGET_NAMES.
        Declarations whose primary_name is in STOP_AT_AXIOMS have only their
        type dependencies followed (their proof bodies are dropped)."""
        stop_at_axioms = set(stop_at_axioms or ())
        visited = set()
        queue = collections.deque()
        for t in target_names:
            d = self.decl_by_name.get(t)
            if d is None:
                raise KeyError(f"declaration {t!r} not found in {self.path}")
            if d.idx not in visited:
                visited.add(d.idx)
                queue.append(d)
        while queue:
            cur = queue.popleft()
            type_only = (cur.primary_name in stop_at_axioms)
            for dep_name in self.decl_direct_deps(cur, type_only=type_only):
                dep = self.decl_by_name[dep_name]
                if dep.idx not in visited:
                    visited.add(dep.idx)
                    queue.append(dep)
        return [self.decls[i] for i in sorted(visited)]

    def write_slice(self, out_path, selected_decls, *, axiom_overrides=None, opaque_overrides=None):
        """Write SELECTED_DECLS to OUT_PATH as a compact, re-indexed NDJSON 3.1.0 file."""
        axiom_overrides = set(axiom_overrides or ())
        opaque_overrides = set(opaque_overrides or ())

        name_map = {0: 0}
        level_map = {0: 0}
        expr_map = {}
        out_lines = []

        meta = self.meta or {"meta": {"format": {"version": "3.1.0"},
                                      "exporter": {"name": "lean4lisp-slice", "version": "0.1.0"}}}
        out_lines.append(json.dumps(meta, separators=(",", ":")))

        def emit_name(nid):
            if nid in name_map:
                return name_map[nid]
            stack = []
            cur = nid
            while cur not in name_map:
                entry = self.names[cur]
                stack.append((cur, entry))
                cur = entry[1]
            for cid, entry in reversed(stack):
                if cid in name_map:
                    continue
                new_id = len(name_map)
                name_map[cid] = new_id
                kind, pre, val = entry
                if kind == "str":
                    rec = {"in": new_id, "str": {"pre": name_map[pre], "str": val}}
                else:
                    rec = {"in": new_id, "num": {"pre": name_map[pre], "i": val}}
                out_lines.append(json.dumps(rec, separators=(",", ":")))
            return name_map[nid]

        def emit_level(lid):
            if lid in level_map:
                return level_map[lid]
            stack = [(lid, False)]
            while stack:
                cur, done = stack.pop()
                if cur in level_map:
                    continue
                node = self.levels[cur]
                if not done:
                    children = []
                    if "succ" in node:
                        children.append(node["succ"])
                    elif "max" in node:
                        children.extend(node["max"])
                    elif "imax" in node:
                        children.extend(node["imax"])
                    unseen = [c for c in children if c not in level_map]
                    if unseen:
                        stack.append((cur, True))
                        for c in unseen:
                            stack.append((c, False))
                        continue
                new_id = len(level_map)
                level_map[cur] = new_id
                if "succ" in node:
                    rec = {"il": new_id, "succ": level_map[node["succ"]]}
                elif "max" in node:
                    rec = {"il": new_id, "max": [level_map[node["max"][0]], level_map[node["max"][1]]]}
                elif "imax" in node:
                    rec = {"il": new_id, "imax": [level_map[node["imax"][0]], level_map[node["imax"][1]]]}
                elif "param" in node:
                    rec = {"il": new_id, "param": emit_name(node["param"])}
                else:
                    raise ValueError(f"unknown level node: {node}")
                out_lines.append(json.dumps(rec, separators=(",", ":")))
            return level_map[lid]

        def emit_expr(eid):
            if eid in expr_map:
                return expr_map[eid]
            stack = [(eid, False)]
            while stack:
                cur, done = stack.pop()
                if cur in expr_map:
                    continue
                node = self.exprs[cur]
                if not done:
                    children = []
                    if "app" in node:
                        children.extend([node["app"]["fn"], node["app"]["arg"]])
                    elif "lam" in node:
                        children.extend([node["lam"]["type"], node["lam"]["body"]])
                    elif "forallE" in node:
                        children.extend([node["forallE"]["type"], node["forallE"]["body"]])
                    elif "letE" in node:
                        children.extend([node["letE"]["type"], node["letE"]["value"], node["letE"]["body"]])
                    elif "proj" in node:
                        children.append(node["proj"]["struct"])
                    elif "mdata" in node:
                        children.append(node["mdata"]["expr"])
                    unseen = [c for c in children if c not in expr_map]
                    if unseen:
                        stack.append((cur, True))
                        for c in unseen:
                            stack.append((c, False))
                        continue
                new_id = len(expr_map)
                expr_map[cur] = new_id
                if "bvar" in node:
                    rec = {"ie": new_id, "bvar": node["bvar"]}
                elif "sort" in node:
                    rec = {"ie": new_id, "sort": emit_level(node["sort"])}
                elif "const" in node:
                    rec = {"ie": new_id, "const": {
                        "name": emit_name(node["const"]["name"]),
                        "us": [emit_level(u) for u in node["const"]["us"]],
                    }}
                elif "app" in node:
                    rec = {"ie": new_id, "app": {
                        "fn": expr_map[node["app"]["fn"]],
                        "arg": expr_map[node["app"]["arg"]],
                    }}
                elif "lam" in node:
                    rec = {"ie": new_id, "lam": {
                        "name": emit_name(node["lam"]["name"]),
                        "type": expr_map[node["lam"]["type"]],
                        "body": expr_map[node["lam"]["body"]],
                        "binderInfo": node["lam"]["binderInfo"],
                    }}
                elif "forallE" in node:
                    rec = {"ie": new_id, "forallE": {
                        "name": emit_name(node["forallE"]["name"]),
                        "type": expr_map[node["forallE"]["type"]],
                        "body": expr_map[node["forallE"]["body"]],
                        "binderInfo": node["forallE"]["binderInfo"],
                    }}
                elif "letE" in node:
                    rec = {"ie": new_id, "letE": {
                        "name": emit_name(node["letE"]["name"]),
                        "type": expr_map[node["letE"]["type"]],
                        "value": expr_map[node["letE"]["value"]],
                        "body": expr_map[node["letE"]["body"]],
                        "nondep": node["letE"].get("nondep", False),
                    }}
                elif "proj" in node:
                    rec = {"ie": new_id, "proj": {
                        "typeName": emit_name(node["proj"]["typeName"]),
                        "idx": node["proj"]["idx"],
                        "struct": expr_map[node["proj"]["struct"]],
                    }}
                elif "natVal" in node:
                    rec = {"ie": new_id, "natVal": node["natVal"]}
                elif "strVal" in node:
                    rec = {"ie": new_id, "strVal": node["strVal"]}
                elif "mdata" in node:
                    rec = {"ie": new_id, "mdata": {
                        "expr": expr_map[node["mdata"]["expr"]],
                        "data": node["mdata"]["data"],
                    }}
                else:
                    raise ValueError(f"unknown expr node: {node}")
                out_lines.append(json.dumps(rec, separators=(",", ":")))
            return expr_map[eid]

        for d in selected_decls:
            kind = d.kind
            body = d.raw[kind]
            if d.primary_name in axiom_overrides and kind in ("thm", "def", "opaque", "axiom"):
                rec = {"axiom": {
                    "name": emit_name(body["name"]),
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "isUnsafe": False,
                }}
            elif d.primary_name in opaque_overrides and kind == "def":
                new_name = emit_name(body["name"])
                rec = {"opaque": {
                    "name": new_name,
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "value": emit_expr(body["value"]),
                    "isUnsafe": False,
                    "all": [new_name],
                }}
            elif kind == "axiom":
                rec = {"axiom": {
                    "name": emit_name(body["name"]),
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "isUnsafe": body.get("isUnsafe", False),
                }}
            elif kind == "def":
                new_name = emit_name(body["name"])
                rec = {"def": {
                    "name": new_name,
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "value": emit_expr(body["value"]),
                    "hints": body["hints"],
                    "safety": body.get("safety", "safe"),
                    "all": [emit_name(a) for a in body.get("all", [body["name"]])],
                }}
            elif kind == "thm":
                new_name = emit_name(body["name"])
                rec = {"thm": {
                    "name": new_name,
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "value": emit_expr(body["value"]),
                    "all": [emit_name(a) for a in body.get("all", [body["name"]])],
                }}
            elif kind == "opaque":
                new_name = emit_name(body["name"])
                rec = {"opaque": {
                    "name": new_name,
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "value": emit_expr(body["value"]),
                    "isUnsafe": body.get("isUnsafe", False),
                    "all": [emit_name(a) for a in body.get("all", [body["name"]])],
                }}
            elif kind == "quot":
                rec = {"quot": {
                    "name": emit_name(body["name"]),
                    "levelParams": [emit_name(u) for u in body["levelParams"]],
                    "type": emit_expr(body["type"]),
                    "kind": body["kind"],
                }}
            elif kind == "inductive":
                types = []
                for t in body.get("types", []):
                    types.append({
                        "name": emit_name(t["name"]),
                        "levelParams": [emit_name(u) for u in t["levelParams"]],
                        "type": emit_expr(t["type"]),
                        "numParams": t["numParams"],
                        "numIndices": t["numIndices"],
                        "all": [emit_name(a) for a in t["all"]],
                        "ctors": [emit_name(c) for c in t["ctors"]],
                        "numNested": t["numNested"],
                        "isRec": t["isRec"],
                        "isReflexive": t["isReflexive"],
                        "isUnsafe": t.get("isUnsafe", False),
                    })
                ctors = []
                for c in body.get("ctors", []):
                    ctors.append({
                        "name": emit_name(c["name"]),
                        "levelParams": [emit_name(u) for u in c["levelParams"]],
                        "type": emit_expr(c["type"]),
                        "induct": emit_name(c["induct"]),
                        "cidx": c["cidx"],
                        "numParams": c["numParams"],
                        "numFields": c["numFields"],
                        "isUnsafe": c.get("isUnsafe", False),
                    })
                recs = []
                for r in body.get("recs", []):
                    rules = []
                    for rl in r.get("rules", []):
                        rules.append({
                            "ctor": emit_name(rl["ctor"]),
                            "nfields": rl["nfields"],
                            "rhs": emit_expr(rl["rhs"]),
                        })
                    recs.append({
                        "name": emit_name(r["name"]),
                        "levelParams": [emit_name(u) for u in r["levelParams"]],
                        "type": emit_expr(r["type"]),
                        "all": [emit_name(a) for a in r["all"]],
                        "numParams": r["numParams"],
                        "numIndices": r["numIndices"],
                        "numMotives": r["numMotives"],
                        "numMinors": r["numMinors"],
                        "rules": rules,
                        "k": r["k"],
                        "isUnsafe": r.get("isUnsafe", False),
                    })
                rec = {"inductive": {"types": types, "ctors": ctors, "recs": recs}}
            else:
                raise ValueError(f"unsupported declaration kind: {kind}")
            out_lines.append(json.dumps(rec, separators=(",", ":")))

        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            for line in out_lines:
                f.write(line)
                f.write("\n")


# ---------------------------------------------------------------------
# Helpers for parsing certified `build/kc-interp --show --hashes` output
# ---------------------------------------------------------------------

def parse_show_output(stdout):
    """Parse certified --show --hashes output into target sig, axioms map, and STATEMENT_SHA256."""
    section = None
    target_line = None
    target_hash = None
    axioms = {}   # name -> (sig_without_kind, sha256)
    stmt_hash = None
    last_axiom_name = None
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("=== CLOSURE"):
            section = "closure"
        elif line == "=== TARGET ===":
            section = "target"
        elif line.startswith("=== AXIOMS"):
            section = "axioms"
        elif line.startswith("STATEMENT_SHA256: "):
            stmt_hash = line.split(": ", 1)[1].strip()
        elif line.startswith("sha256: "):
            h = line.split(": ", 1)[1].strip()
            if section == "target" and target_hash is None:
                target_hash = h
            elif section == "axioms" and last_axiom_name is not None:
                sig, _ = axioms[last_axiom_name]
                axioms[last_axiom_name] = (sig, h)
        elif section == "target" and target_line is None and line:
            target_line = line
        elif section == "axioms" and line.startswith("axiom "):
            # Strip trailing " [standard]" / " [non-standard]"
            body = re.sub(r" \[(?:non-)?standard\]$", "", line)
            sig = body[len("axiom "):]
            aname = sig.split(" ", 1)[0]
            axioms[aname] = (sig, None)
            last_axiom_name = aname
    target_sig = None
    if target_line and " " in target_line:
        target_sig = target_line.split(" ", 1)[1]
    return {
        "target_line": target_line,
        "target_sig": target_sig,
        "target_hash": target_hash,
        "axioms": axioms,
        "statement_sha256": stmt_hash,
    }


def sig_sha256(sig):
    return hashlib.sha256(sig.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------
# S-expression parser for outline.sexp (CP-4)
# ---------------------------------------------------------------------

def parse_sexps(text):
    tokens = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == '"':
            i += 1
            buf = []
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    i += 1
                buf.append(text[i])
                i += 1
            if i >= n:
                raise ValueError("unterminated string in outline.sexp")
            i += 1
            tokens.append(("str", "".join(buf)))
        else:
            j = i
            while j < n and text[j] not in " \t\r\n();\"":
                j += 1
            tokens.append(("sym", text[i:j]))
            i = j

    pos = 0
    def read_one():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            lst = []
            while pos < len(tokens) and tokens[pos] != ")":
                lst.append(read_one())
            if pos >= len(tokens):
                raise ValueError("unclosed '(' in outline.sexp")
            pos += 1
            return lst
        elif tok == ")":
            raise ValueError("unexpected ')' in outline.sexp")
        else:
            return tok[1]

    forms = []
    while pos < len(tokens):
        forms.append(read_one())
    return forms


def parse_outline(path):
    with open(path, "r", encoding="utf-8") as f:
        forms = parse_sexps(f.read())
    milestones = []
    by_name = {}
    for form in forms:
        if not isinstance(form, list) or not form or form[0] != "defmilestone":
            raise ValueError(f"expected (defmilestone ...), got: {form}")
        name = form[1]
        doc = ""
        exports = []
        depends = []
        opaque = []
        i = 2
        while i < len(form):
            key = form[i]
            val = form[i + 1]
            if key == ":doc":
                doc = val
            elif key == ":exports":
                exports = list(val)
            elif key == ":depends":
                depends = list(val)
            elif key == ":opaque":
                opaque = list(val)
            else:
                raise ValueError(f"unknown milestone key {key!r} in {name}")
            i += 2
        m = {"name": name, "doc": doc, "exports": exports, "depends": depends, "opaque": opaque}
        if name in by_name:
            raise ValueError(f"duplicate milestone {name!r}")
        by_name[name] = m
        milestones.append(m)

    # Topological sort + acyclicity check
    state = {}  # 0=unvisited, 1=visiting, 2=done
    order = []
    def dfs(mname):
        st = state.get(mname, 0)
        if st == 1:
            raise ValueError(f"cycle detected in outline.sexp involving milestone {mname!r}")
        if st == 2:
            return
        state[mname] = 1
        m = by_name.get(mname)
        if m is None:
            raise ValueError(f"unknown dependency milestone {mname!r}")
        for dep in m["depends"]:
            dfs(dep)
        state[mname] = 2
        order.append(m)

    for m in milestones:
        dfs(m["name"])
    return order, by_name


# ---------------------------------------------------------------------
# CP-2: Certified backward slicer
# ---------------------------------------------------------------------

def cmd_slice(args):
    exp = ExportFile(args.file)
    sliced = exp.backward_slice(args.targets)
    exp.write_slice(args.output, sliced)
    print(f"SLICE: {len(exp.decls)} -> {len(sliced)} declarations written to {args.output}")
    if args.no_certify:
        return 0
    allow_axioms = args.allow_axioms.split(",") if args.allow_axioms else None
    rc, out, err = run_kc_check(
        args.output,
        fast=args.fast,
        jobs=args.jobs,
        fuel=args.fuel,
        no_axioms=args.no_axioms,
        allow_standard_axioms=args.allow_standard_axioms,
        allow_axioms=allow_axioms,
        show_name=args.targets[0],
        hashes=True,
    )
    if err:
        sys.stderr.write(err)
    if rc != 0:
        sys.stdout.write(out)
        print(f"CERTIFICATION FAILED (exit {rc})", file=sys.stderr)
        return rc
    parsed = parse_show_output(out)
    print(f"CERTIFIED ({'kc-native' if args.fast else 'kc-interp'}, {len(sliced)} decls)")
    if parsed["statement_sha256"]:
        print(f"STATEMENT_SHA256 ({args.targets[0]}): {parsed['statement_sha256']}")
    return 0


# ---------------------------------------------------------------------
# CP-3: Certified opacity-boundary discovery
# ---------------------------------------------------------------------

def cmd_opaque_probe(args):
    exp = ExportFile(args.file)
    sliced = exp.backward_slice([args.target])
    target_rec = exp.decl_by_name[args.target]
    if args.defs:
        candidates = [d.strip() for d in args.defs.split(",") if d.strip()]
    else:
        # Auto mode: all `def` declarations in the slice (excluding the target itself)
        candidates = [d.primary_name for d in sliced if d.kind == "def" and d.idx != target_rec.idx]
        if args.prefix:
            candidates = [c for c in candidates if c.startswith(args.prefix)]

    print(f"OPAQUE-PROBE: target={args.target}, slice={len(sliced)} decls, candidates={len(candidates)}")

    with tempfile.TemporaryDirectory(prefix="l4l-opaque-") as tmpdir:
        probe_path = os.path.join(tmpdir, "probe.ndjson")

        def test_opaque_set(op_set, *, certify=False):
            exp.write_slice(probe_path, sliced, opaque_overrides=op_set)
            rc, _, _ = run_kc_check(
                probe_path,
                fast=(not certify),
                jobs=args.jobs,
                fuel=args.fuel,
            )
            return rc == 0

        # Recursive group bisection to find a maximal opaque-able subset in O(k log N) checks
        confirmed_opaque = set()
        required_transparent = []

        def probe_group(group):
            if not group:
                return
            trial = confirmed_opaque | set(group)
            if test_opaque_set(trial, certify=False):
                confirmed_opaque.update(group)
                return
            if len(group) == 1:
                required_transparent.append(group[0])
                return
            mid = len(group) // 2
            probe_group(group[:mid])
            probe_group(group[mid:])

        probe_group(candidates)

        out_path = args.output or probe_path
        exp.write_slice(out_path, sliced, opaque_overrides=confirmed_opaque)
        # Always certify the final result on the untouched C11 reference interpreter (build/kc-interp)
        rc, out, err = run_kc_check(
            out_path,
            fast=False,
            jobs=args.jobs,
            fuel=args.fuel,
            show_name=args.target,
            hashes=True,
        )
        if err:
            sys.stderr.write(err)
        if rc != 0:
            print(f"FINAL CERTIFICATION FAILED (exit {rc})", file=sys.stderr)
            return rc

        print(f"CERTIFIED OPAQUE ({len(confirmed_opaque)}/{len(candidates)} defs):")
        for d in sorted(confirmed_opaque):
            print(f"  opaque: {d}")
        print(f"REQUIRED TRANSPARENT ({len(required_transparent)}/{len(candidates)} defs):")
        for d in sorted(required_transparent):
            print(f"  transparent: {d}")
        if args.output:
            print(f"Wrote certified opaque-interface slice to {args.output}")
        return 0


# ---------------------------------------------------------------------
# CP-4: Certified milestone DAG & modular slice verifier
# ---------------------------------------------------------------------

def cmd_check_outline(args):
    exp = ExportFile(args.file)
    order, by_name = parse_outline(args.outline)
    out_dir = args.out_dir or tempfile.mkdtemp(prefix="l4l-outline-")
    os.makedirs(out_dir, exist_ok=True)

    proved_sigs = {}  # export_name -> (milestone_name, canonical_sig, sha256)
    export_owner = {}
    for m in order:
        for ex in m["exports"]:
            export_owner[ex] = m["name"]
    all_ok = True

    print(f"CHECK-OUTLINE: {len(order)} milestones from {args.outline}")
    for m in order:
        mname = m["name"]
        dep_exports = []
        dep_set = set(m["depends"])
        for dep_m in m["depends"]:
            dep_exports.extend(by_name[dep_m]["exports"])
        stop_set = set(dep_exports)
        sliced = exp.backward_slice(m["exports"], stop_at_axioms=stop_set)

        # Cross-milestone boundary check: no milestone may silently pull in another
        # milestone's exported theorem without listing that milestone in :depends.
        undeclared = []
        own_exports = set(m["exports"])
        for d in sliced:
            owner = export_owner.get(d.primary_name)
            if owner and owner != mname and owner not in dep_set and d.primary_name not in own_exports:
                undeclared.append((d.primary_name, owner))
        if undeclared:
            for dn, owner in undeclared:
                print(f"  FAIL {mname}: references {dn} (owned by {owner}) not listed in :depends")
            all_ok = False
            continue
        slice_path = os.path.join(out_dir, f"{mname}.ndjson")
        exp.write_slice(
            slice_path,
            sliced,
            axiom_overrides=stop_set,
            opaque_overrides=set(m["opaque"]),
        )
        allowed = list(STANDARD_AXIOMS) + list(dep_exports)

        # Certify the milestone slice on build/kc-interp and inspect every export
        milestone_ok = True
        for ex in m["exports"]:
            rc, out, err = run_kc_check(
                slice_path,
                fast=args.fast,
                jobs=args.jobs,
                fuel=args.fuel,
                allow_axioms=allowed,
                show_name=ex,
                hashes=True,
            )
            if err:
                sys.stderr.write(err)
            if rc != 0:
                print(f"  FAIL {mname} ({ex}): certified kernel rejected slice (exit {rc})")
                milestone_ok = False
                all_ok = False
                break
            parsed = parse_show_output(out)
            if not parsed["target_sig"]:
                print(f"  FAIL {mname} ({ex}): missing target signature in --show output")
                milestone_ok = False
                all_ok = False
                break

            # Verify every non-standard assumed axiom matches the proved signature from :depends
            for aname, (asig, _) in parsed["axioms"].items():
                if aname in STANDARD_AXIOMS:
                    continue
                if aname not in proved_sigs:
                    print(f"  FAIL {mname} ({ex}): uses unproved interface axiom {aname}")
                    milestone_ok = False
                    all_ok = False
                    break
                dep_mname, dep_sig, _ = proved_sigs[aname]
                if asig != dep_sig:
                    print(f"  FAIL {mname} ({ex}): interface signature mismatch for {aname} (vs {dep_mname})")
                    milestone_ok = False
                    all_ok = False
                    break

            proved_sigs[ex] = (mname, parsed["target_sig"], sig_sha256(parsed["target_sig"]))

        if milestone_ok:
            print(f"  CERTIFIED {mname}: {len(sliced)} decls, {len(m['exports'])} exports, "
                  f"{len(dep_exports)} assumed interfaces ({slice_path})")

    if all_ok:
        print(f"OUTLINE CERTIFIED ({len(order)} milestones, {len(proved_sigs)} verified interfaces)")
        return 0
    print("OUTLINE CERTIFICATION FAILED", file=sys.stderr)
    return 1


# ---------------------------------------------------------------------
# CP-5: Certified axiom-footprint & constructive-core slicing
# ---------------------------------------------------------------------

def cmd_axiom_strata(args):
    exp = ExportFile(args.file)
    sliced = exp.backward_slice([args.target])

    # Compute syntactic transitive axiom footprint per decl in the slice
    ax_map = {}
    for d in sliced:
        if d.kind == "axiom":
            ax_map[d.primary_name] = frozenset([d.primary_name])
        else:
            acc = set()
            for dep in exp.decl_direct_deps(d):
                acc.update(ax_map.get(dep, ()))
            ax_map[d.primary_name] = frozenset(acc)

    strata_defs = [
        ("constructive", []),
        ("propext-only", ["propext"]),
        ("propext+quot", ["propext", "Quot.sound"]),
        ("standard-axioms", list(STANDARD_AXIOMS)),
    ]

    out_dir = args.out_dir or tempfile.mkdtemp(prefix="l4l-strata-")
    os.makedirs(out_dir, exist_ok=True)
    print(f"AXIOM-STRATA: target={args.target}, slice={len(sliced)} decls")

    for label, allowed in strata_defs:
        allowed_set = set(allowed)
        members = [d for d in sliced if ax_map[d.primary_name].issubset(allowed_set)]
        if not members:
            print(f"  {label:16s}: 0 decls")
            continue
        spath = os.path.join(out_dir, f"stratum-{label}.ndjson")
        exp.write_slice(spath, members)
        rc, _, err = run_kc_check(
            spath,
            fast=args.fast,
            jobs=args.jobs,
            fuel=args.fuel,
            no_axioms=(len(allowed) == 0),
            allow_axioms=(allowed if len(allowed) > 0 else None),
        )
        if err:
            sys.stderr.write(err)
        status = "CERTIFIED" if rc == 0 else f"FAILED (exit {rc})"
        print(f"  {label:16s}: {len(members):5d}/{len(sliced)} decls  [{status}]  ({spath})")
        if rc != 0:
            return rc
    return 0


# ---------------------------------------------------------------------
# CP-6: Bottleneck discovery & starter outline generation
# ---------------------------------------------------------------------

def cmd_bottlenecks(args):
    exp = ExportFile(args.file)
    sliced = exp.backward_slice([args.target])
    target_rec = exp.decl_by_name[args.target]
    in_slice = {d.primary_name for d in sliced}

    # Build directed dependency graph: u -> v means u depends on v (root = target)
    adj = {}
    rev = collections.defaultdict(set)
    for d in sliced:
        deps = [dep for dep in exp.decl_direct_deps(d) if dep in in_slice]
        adj[d.primary_name] = deps
        for dep in deps:
            rev[dep].add(d.primary_name)

    # Reverse post-order from target for Cooper-Harvey-Kennedy dominator tree
    rpo = []
    seen = set()
    stack = [(args.target, iter(adj[args.target]))]
    seen.add(args.target)
    while stack:
        u, it = stack[-1]
        try:
            v = next(it)
            if v not in seen:
                seen.add(v)
                stack.append((v, iter(adj[v])))
        except StopIteration:
            stack.pop()
            rpo.append(u)
    rpo.reverse()
    rpo_idx = {u: i for i, u in enumerate(rpo)}

    # Dominators: nodes that EVERY path from target to some downstream set must pass through
    idom = {args.target: args.target}
    def intersect(b1, b2):
        f1, f2 = b1, b2
        while f1 != f2:
            while rpo_idx[f1] > rpo_idx[f2]:
                f1 = idom[f1]
            while rpo_idx[f2] > rpo_idx[f1]:
                f2 = idom[f2]
        return f1

    changed = True
    while changed:
        changed = False
        for b in rpo[1:]:
            preds = [p for p in rev[b] if p in idom]
            if not preds:
                continue
            new_idom = preds[0]
            for p in preds[1:]:
                new_idom = intersect(p, new_idom)
            if idom.get(b) != new_idom:
                idom[b] = new_idom
                changed = True

    # Dominated subtree size = how many declarations are exclusively below this node
    dom_children = collections.defaultdict(list)
    for u, p in idom.items():
        if u != p:
            dom_children[p].append(u)
    dom_size = {}
    for u in reversed(rpo):
        dom_size[u] = 1 + sum(dom_size.get(c, 0) for c in dom_children[u])

    # Score candidate intermediate theorems/defs by dominated-subtree size & fan-in
    scored = []
    for d in sliced:
        u = d.primary_name
        if u == args.target or d.kind not in ("thm", "def"):
            continue
        if args.prefix and not u.startswith(args.prefix):
            continue
        dsize = dom_size.get(u, 1)
        fan_in = len(rev[u])
        fan_out = len(adj[u])
        scored.append((dsize, fan_in, fan_out, d.kind, u))

    scored.sort(key=lambda x: (-x[0], -x[1], x[4]))
    top = scored[:args.top]
    print(f"BOTTLENECKS: target={args.target}, slice={len(sliced)} decls")
    print(f"{'DOM_SUBTREE':>11s}  {'FAN_IN':>6s}  {'FAN_OUT':>7s}  {'KIND':6s}  NAME")
    for dsize, fi, fo, kind, name in top:
        print(f"{dsize:11d}  {fi:6d}  {fo:7d}  {kind:6s}  {name}")

    if args.emit_outline:
        # Emit a clean starter DAG outline.sexp with true inter-milestone :depends edges
        picks = [x for x in top if x[3] == "thm" and x[0] >= 2][:5]
        pick_names = [x[4] for x in picks]
        pick_to_m = {name: f"M-{idx}" for idx, name in enumerate(pick_names, 1)}

        def reachable_picks(start):
            vis = set()
            q = collections.deque(adj.get(start, ()))
            found = set()
            while q:
                cur = q.popleft()
                if cur in vis:
                    continue
                vis.add(cur)
                if cur in pick_to_m and cur != start:
                    found.add(pick_to_m[cur])
                    continue  # stop at intermediate milestone boundary
                for nxt in adj.get(cur, ()):
                    if nxt not in vis:
                        q.append(nxt)
            return sorted(found)

        lines = [
            f";; Auto-proposed starter outline for {args.target}",
            ";; Certify with: lean4lisp check-outline <FILE.ndjson> <THIS.sexp>",
            "",
        ]
        for idx, (dsize, _, _, _, name) in enumerate(picks, 1):
            mname = f"M-{idx}"
            deps = reachable_picks(name)
            lines.append(f"(defmilestone {mname}")
            lines.append(f'  :doc "Candidate bottleneck ({dsize} dominated decls): {name}"')
            lines.append(f"  :exports ({name})")
            lines.append(f"  :depends ({' '.join(deps)}))")
            lines.append("")
        target_deps = reachable_picks(args.target)
        lines.append("(defmilestone M-TARGET")
        lines.append(f'  :doc "Final target theorem: {args.target}"')
        lines.append(f"  :exports ({args.target})")
        lines.append(f"  :depends ({' '.join(target_deps)}))")
        lines.append("")
        with open(args.emit_outline, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        print(f"Wrote starter outline to {args.emit_outline}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(prog="comprehension.py",
                                 description="Certified comprehension tools for Lean4Lisp.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_slice = sub.add_parser("slice", help="CP-2: certified backward slice of target declaration(s)")
    p_slice.add_argument("file")
    p_slice.add_argument("targets", nargs="+")
    p_slice.add_argument("-o", "--output", required=True)
    p_slice.add_argument("--no-certify", action="store_true")
    p_slice.add_argument("--fast", action="store_true", help="use build/kc-native instead of build/kc-interp")
    p_slice.add_argument("--no-axioms", action="store_true")
    p_slice.add_argument("--allow-standard-axioms", action="store_true")
    p_slice.add_argument("--allow-axioms", default=None)
    p_slice.add_argument("--jobs", type=int, default=1)
    p_slice.add_argument("--fuel", type=int, default=None)
    p_slice.set_defaults(func=cmd_slice)

    p_op = sub.add_parser("opaque-probe", help="CP-3: certified opacity-boundary discovery")
    p_op.add_argument("file")
    p_op.add_argument("target")
    p_op.add_argument("--defs", default=None, help="comma-separated candidate def names")
    p_op.add_argument("--prefix", default=None, help="only probe defs with this name prefix")
    p_op.add_argument("-o", "--output", default=None)
    p_op.add_argument("--jobs", type=int, default=1)
    p_op.add_argument("--fuel", type=int, default=None)
    p_op.set_defaults(func=cmd_opaque_probe)

    p_out = sub.add_parser("check-outline", help="CP-4: certify milestone DAG outline.sexp")
    p_out.add_argument("file")
    p_out.add_argument("outline")
    p_out.add_argument("--out-dir", default=None)
    p_out.add_argument("--fast", action="store_true")
    p_out.add_argument("--jobs", type=int, default=1)
    p_out.add_argument("--fuel", type=int, default=None)
    p_out.set_defaults(func=cmd_check_outline)

    p_ax = sub.add_parser("axiom-strata", help="CP-5: certified axiom-footprint strata")
    p_ax.add_argument("file")
    p_ax.add_argument("target")
    p_ax.add_argument("--out-dir", default=None)
    p_ax.add_argument("--fast", action="store_true")
    p_ax.add_argument("--jobs", type=int, default=1)
    p_ax.add_argument("--fuel", type=int, default=None)
    p_ax.set_defaults(func=cmd_axiom_strata)

    p_bn = sub.add_parser("bottlenecks", help="CP-6: dominator-tree bottleneck discovery")
    p_bn.add_argument("file")
    p_bn.add_argument("target")
    p_bn.add_argument("--top", type=int, default=20)
    p_bn.add_argument("--prefix", default=None)
    p_bn.add_argument("--emit-outline", default=None)
    p_bn.set_defaults(func=cmd_bottlenecks)

    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
