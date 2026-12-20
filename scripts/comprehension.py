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
import shutil
import stat
import subprocess
import sys
import tempfile
import time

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
        os.path.join(root, "bin", name),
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
                 shelve_theorems=False,
                 no_axioms=False, allow_standard_axioms=False, allow_axioms=None,
                 show_name=None, hashes=False, strict_names=False):
    exe = find_kc_interp(fast=fast)
    cmd = [exe]
    if not fast:
        cmd.extend(kc_kernel_files())
    cmd.extend(["--check-export", ndjson_path])
    if jobs and jobs > 1:
        cmd.extend(["--jobs", str(jobs)])
    if shelve_theorems:
        cmd.append("--shelve-theorems")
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


def find_optional_tool(name, env_key=None):
    root = repo_root()
    candidates = [
        os.environ.get(env_key) if env_key else None,
        os.path.join(root, "build", name),
        os.path.join(root, "bin", name),
        os.path.join("build", name),
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    return None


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

def strip_def_value_from_sig(sig):
    """Given a canonical --show signature without its leading kind keyword, e.g.
    'MyDef [u] : (Sort (param u)) := (Sort 0)', strip any trailing ' := <val>'
    so a proved `def` signature can be compared byte-for-byte against an
    abstract interface `axiom` or `opaque` signature 'MyDef [u] : (Sort (param u))'."""
    if not sig:
        return sig
    i = 0
    n = len(sig)
    in_guil = False
    colon_pos = -1
    while i < n:
        ch = sig[i]
        if ch == "\u00ab":
            in_guil = True
        elif ch == "\u00bb":
            in_guil = False
        elif not in_guil and sig.startswith(" : ", i):
            colon_pos = i + 3
            break
        i += 1
    if colon_pos < 0 or colon_pos >= n:
        return sig
    pos = colon_pos
    if sig[pos] == "(":
        depth = 0
        in_str = False
        while pos < n:
            c = sig[pos]
            if c == '"':
                in_str = not in_str
            elif not in_str:
                if c == "(":
                    depth += 1
                elif c == ")":
                    depth -= 1
                    if depth == 0:
                        pos += 1
                        break
            pos += 1
    else:
        while pos < n and sig[pos] != " ":
            pos += 1
    if sig[pos:].startswith(" := "):
        return sig[:pos]
    return sig


def _split_canon_head_name(sig):
    """Extract the leading canonical name token from SIG, respecting «...» guillemets."""
    if not sig:
        return ""
    in_guil = False
    for i, ch in enumerate(sig):
        if ch == "\u00ab":
            in_guil = True
        elif ch == "\u00bb":
            in_guil = False
        elif ch == " " and not in_guil:
            return sig[:i]
    return sig


def compute_closure_sha256(closure_list, target_type_sig):
    """Canonical SHA-256 over the ordered transitive statement-definition closure + target type signature."""
    chunks = [entry["canonical"] for entry in closure_list]
    if target_type_sig:
        chunks.append(target_type_sig)
    payload = ("\n".join(chunks) + "\n") if chunks else ""
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def parse_show_output(stdout):
    """Parse certified --show --hashes output into target sig, closure map/list, axioms map, and hashes."""
    section = None
    target_line = None
    target_hash = None
    closure = {}       # name -> (kind, sig_without_kind, type_only_sig, sha256)
    closure_list = []  # ordered list of {"name", "kind", "canonical", "type_sig", "sha256"}
    axioms = {}        # name -> (sig_without_kind, sha256)
    stmt_hash = None
    last_axiom_name = None
    last_closure_name = None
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
            if section == "closure" and last_closure_name is not None:
                ck, csig, ctsig, _ = closure[last_closure_name]
                closure[last_closure_name] = (ck, csig, ctsig, h)
                if closure_list and closure_list[-1]["name"] == last_closure_name:
                    closure_list[-1]["sha256"] = h
            elif section == "target" and target_hash is None:
                target_hash = h
            elif section == "axioms" and last_axiom_name is not None:
                sig, _ = axioms[last_axiom_name]
                axioms[last_axiom_name] = (sig, h)
        elif section == "closure" and line and " " in line:
            ck, csig = line.split(" ", 1)
            cname = _split_canon_head_name(csig)
            ctsig = strip_def_value_from_sig(csig)
            closure[cname] = (ck, csig, ctsig, None)
            closure_list.append({
                "name": cname,
                "kind": ck,
                "canonical": line,
                "type_sig": ctsig,
                "sha256": None,
            })
            last_closure_name = cname
        elif section == "target" and target_line is None and line:
            target_line = line
        elif section == "axioms" and line.startswith("axiom "):
            # Strip trailing " [standard]" / " [non-standard]"
            body = re.sub(r" \[(?:non-)?standard\]$", "", line)
            sig = body[len("axiom "):]
            aname = _split_canon_head_name(sig)
            axioms[aname] = (sig, None)
            last_axiom_name = aname
    target_kind = None
    target_sig = None
    target_type_sig = None
    if target_line and " " in target_line:
        target_kind, target_sig = target_line.split(" ", 1)
        target_type_sig = strip_def_value_from_sig(target_sig)
    return {
        "target_kind": target_kind,
        "target_line": target_line,
        "target_sig": target_sig,
        "target_type_sig": target_type_sig,
        "target_hash": target_hash,
        "closure": closure,
        "closure_list": closure_list,
        "closure_sha256": compute_closure_sha256(closure_list, target_type_sig),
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
    proposer = getattr(args, "proposer", "auto")
    fast_tool = find_optional_tool("ndjson-fast", "L4L_NDJSON_FAST")
    use_c = (proposer == "c") or (
        proposer == "auto" and fast_tool is not None and os.path.getsize(args.file) >= (20 << 20)
    )
    if proposer == "c" and fast_tool is None:
        print("ERROR: --proposer c requested, but build/ndjson-fast is not built (run 'make ndjson-fast')",
              file=sys.stderr)
        return 1
    if use_c and fast_tool is not None:
        os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
        p = subprocess.run(
            [fast_tool, "slice", args.file, ",".join(args.targets), args.output],
            capture_output=True, text=True,
        )
        if p.returncode != 0:
            sys.stderr.write(p.stderr)
            return p.returncode
        sys.stdout.write(p.stdout)
        sliced_count = None
        m = re.search(r"->\s*(\d+)\s+decls", p.stdout)
        if m:
            sliced_count = int(m.group(1))
    else:
        exp = ExportFile(args.file)
        sliced = exp.backward_slice(args.targets)
        exp.write_slice(args.output, sliced)
        sliced_count = len(sliced)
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
    print(f"CERTIFIED ({'kc-native' if args.fast else 'kc-interp'}, {sliced_count} decls)")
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

            tsig = parsed["target_type_sig"] or parsed["target_sig"]
            proved_sigs[ex] = (mname, tsig, sig_sha256(tsig))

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
    proposer = getattr(args, "proposer", "auto")
    fast_tool = find_optional_tool("ndjson-fast", "L4L_NDJSON_FAST")
    use_c = (proposer == "c") or (
        proposer == "auto" and fast_tool is not None and os.path.getsize(args.file) >= (20 << 20)
    )
    if proposer == "c" and fast_tool is None:
        print("ERROR: --proposer c requested, but build/ndjson-fast is not built (run 'make ndjson-fast')",
              file=sys.stderr)
        return 1
    if use_c and fast_tool is not None:
        cmd = [fast_tool, "bottlenecks", args.file, args.target, "--top", str(args.top)]
        if args.prefix:
            cmd.extend(["--prefix", args.prefix])
        if args.emit_outline:
            cmd.extend(["--emit-outline", args.emit_outline])
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.stderr:
            sys.stderr.write(p.stderr)
        sys.stdout.write(p.stdout)
        return p.returncode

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


# ---------------------------------------------------------------------
# M2: Automated Outline Discovery (propose-outline)
# ---------------------------------------------------------------------

_INTERNAL_NAME_SUBS = (
    "._proof_", "._f", "._auto", "._simp_", "._unary", "._mutual",
    ".match_", ".brecOn", ".casesOn", ".recOn", ".noConfusion", ".injEq", ".sizeOf",
)


def _is_internal_decl_name(nm):
    if not nm or nm.startswith("_"):
        return True
    return any(s in nm for s in _INTERNAL_NAME_SUBS)


def _format_milestone_id(idx1, nm):
    parts = nm.split(".")
    tail = ".".join(parts[-2:]) if len(parts) >= 2 else nm
    slug_chars = []
    prev_dash = True
    for ch in tail:
        if ("A" <= ch <= "Z") or ("0" <= ch <= "9"):
            slug_chars.append(ch)
            prev_dash = False
        elif "a" <= ch <= "z":
            slug_chars.append(ch.upper())
            prev_dash = False
        elif not prev_dash and len(slug_chars) < 27:
            slug_chars.append("-")
            prev_dash = True
        if len(slug_chars) >= 28:
            break
    slug = "".join(slug_chars).strip("-") or "STEP"
    return f"M-{idx1:02d}-{slug}"


def _match_any_prefix_py(nm, prefix_csv):
    if not prefix_csv:
        return True
    prefixes = [p.strip() for p in prefix_csv.split(",") if p.strip()]
    return (not prefixes) or any(nm.startswith(p) for p in prefixes)


def cmd_propose_outline(args):
    proposer = getattr(args, "proposer", "auto")
    fast_tool = find_optional_tool("ndjson-fast", "L4L_NDJSON_FAST")
    use_c = (proposer == "c") or (
        proposer == "auto" and fast_tool is not None and os.path.getsize(args.file) >= (10 << 20)
    )
    if proposer == "c" and fast_tool is None:
        print("ERROR: --proposer c requested, but build/ndjson-fast is not built (run 'make ndjson-fast')",
              file=sys.stderr)
        return 1

    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)

    if use_c and fast_tool is not None:
        cmd = [
            fast_tool, "propose-outline", args.file, ",".join(args.targets), args.output,
            "--milestones", str(args.milestones),
            "--max-fan-in", str(args.max_fan_in),
            "--min-dom", str(args.min_dom),
        ]
        if args.prefix:
            cmd.extend(["--prefix", args.prefix])
        if args.include_defs:
            cmd.append("--include-defs")
        if args.allow_internal:
            cmd.append("--allow-internal")
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.stderr:
            sys.stderr.write(p.stderr)
        sys.stdout.write(p.stdout)
        if p.returncode != 0:
            return p.returncode
    else:
        t0 = time.monotonic()
        exp = ExportFile(args.file)
        for t in args.targets:
            if t not in exp.decl_by_name:
                print(f"ERROR: target declaration {t!r} not found in {args.file}", file=sys.stderr)
                return 1
        sliced = exp.backward_slice(args.targets)
        slice_cnt = len(sliced)
        in_slice = {d.primary_name for d in sliced}
        target_set = set(args.targets)

        vroot = "\x00__VROOT__"
        adj = {vroot: list(args.targets)}
        type_adj = {vroot: list(args.targets)}
        rev = collections.defaultdict(list)
        for t in args.targets:
            rev[t].append(vroot)
        for d in sliced:
            u = d.primary_name
            deps = [dep for dep in exp.decl_direct_deps(d, type_only=False) if dep in in_slice]
            tdeps = [dep for dep in exp.decl_direct_deps(d, type_only=True) if dep in in_slice]
            adj[u] = deps
            type_adj[u] = tdeps
            for dep in deps:
                rev[dep].append(u)

        # Iterative DFS post-order from vroot
        rpo = []
        seen = {vroot}
        stack = [(vroot, iter(adj[vroot]))]
        while stack:
            u, it = stack[-1]
            try:
                v = next(it)
                if v not in seen:
                    seen.add(v)
                    stack.append((v, iter(adj.get(v, ()))))
            except StopIteration:
                stack.pop()
                rpo.append(u)
        rpo.reverse()
        rpo_idx = {u: i for i, u in enumerate(rpo)}

        idom = {vroot: vroot}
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

        dom_size = collections.defaultdict(int)
        for u in reversed(rpo):
            dom_size[u] += 1
            if u != vroot and u in idom:
                dom_size[idom[u]] += dom_size[u]

        max_m = max(1, args.milestones)
        max_picks = max(0, max_m - 1)
        eff_min_dom = args.min_dom if args.min_dom > 0 else max(2, slice_cnt // 500)
        min_layer = max(1, args.min_dom // 2) if args.min_dom > 0 else (slice_cnt // 300 if slice_cnt >= 600 else 1)

        elig = []
        for d in sliced:
            u = d.primary_name
            if u not in idom or u in target_set:
                continue
            if d.kind != "thm" and not (args.include_defs and d.kind == "def"):
                continue
            fi = len(rev[u])
            if fi < 1 or fi > args.max_fan_in:
                continue
            if dom_size[u] < eff_min_dom:
                continue
            if not args.allow_internal and _is_internal_decl_name(u):
                continue
            if not _match_any_prefix_py(u, args.prefix):
                continue
            elig.append(u)

        selected = {vroot}
        raw_picks = []
        for _ in range(max_picks):
            near_sel = {vroot: vroot}
            for x in rpo[1:]:
                p = idom[x]
                near_sel[x] = p if p in selected else near_sel[p]
            carved = collections.defaultdict(int)
            for s in raw_picks:
                a = idom[s]
                while True:
                    carved[a] += dom_size[s]
                    if a == near_sel[s]:
                        break
                    a = idom[a]

            best_u = None
            best_key = None
            for u in elig:
                if u in selected:
                    continue
                p = near_sel[u]
                sub_p = slice_cnt if p == vroot else dom_size[p]
                if carved[p] >= sub_p or carved[u] >= dom_size[u]:
                    continue
                res_p = sub_p - carved[p]
                eff_u = dom_size[u] - carved[u]
                if eff_u < eff_min_dom or res_p < eff_u + min_layer:
                    continue
                gain = eff_u
                fi = len(rev[u])
                score = (gain * 2) // (1 + fi)
                if score == 0:
                    continue
                key = (-score, -gain, fi, -dom_size[u], u)
                if best_key is None or key < best_key:
                    best_key = key
                    best_u = u
            if best_u is None:
                break
            selected.add(best_u)
            raw_picks.append(best_u)

        np_cnt = len(raw_picks)
        pick_to_idx = {u: i for i, u in enumerate(raw_picks)}
        deps_of = [set() for _ in range(np_cnt + 1)]
        for i in range(np_cnt + 1):
            vis = set()
            q = collections.deque()
            roots = [raw_picks[i]] if i < np_cnt else list(args.targets)
            for r in roots:
                if i == np_cnt:
                    vis.add(r)
                for v in adj.get(r, ()):
                    if v not in vis:
                        vis.add(v)
                        q.append(v)
            while q:
                cur = q.popleft()
                j = pick_to_idx.get(cur)
                if j is not None and (i == np_cnt or j != i):
                    deps_of[i].add(j)
                    continue
                for nxt in adj.get(cur, ()):
                    if nxt not in vis:
                        vis.add(nxt)
                        q.append(nxt)

        rem_deg = [len(deps_of[i]) for i in range(np_cnt)]
        done = [False] * np_cnt
        topo = []
        while len(topo) < np_cnt:
            cands_i = [i for i in range(np_cnt) if not done[i] and rem_deg[i] == 0]
            if not cands_i:
                cands_i = [i for i in range(np_cnt) if not done[i]]
            cands_i.sort(key=lambda i: (len(deps_of[i]), -dom_size[raw_picks[i]], raw_picks[i]))
            bi = cands_i[0]
            done[bi] = True
            topo.append(bi)
            for k in range(np_cnt):
                if not done[k] and bi in deps_of[k] and rem_deg[k] > 0:
                    rem_deg[k] -= 1

        m_ids = {}
        for ti, orig_i in enumerate(topo):
            m_ids[orig_i] = _format_milestone_id(ti + 1, raw_picks[orig_i])
        m_ids[np_cnt] = "M-FINAL"

        def count_mod_slice(roots, stop_names):
            vis = set(roots)
            q = collections.deque(roots)
            while q:
                cur = q.popleft()
                edges_cur = type_adj.get(cur, ()) if cur in stop_names else adj.get(cur, ())
                for nxt in edges_cur:
                    if nxt not in vis:
                        vis.add(nxt)
                        q.append(nxt)
            return len(vis)

        target_csv = ",".join(args.targets)
        lines = [
            f";; Auto-proposed certified milestone outline for {target_csv} ({slice_cnt} reachable decls -> {np_cnt + 1} milestones)",
            ";; Generated by `lean4lisp propose-outline` via balanced Cooper-Harvey-Kennedy dominator partitioning.",
            "",
        ]
        print(f"PROPOSE-OUTLINE: target={target_csv}, monolithic_slice={slice_cnt} decls -> {np_cnt + 1} milestones ({time.monotonic() - t0:.2f}s)")
        print(f"  {'MILESTONE':32s}  {'MOD_SLICE':>10s}  {'DOM_CONES':>10s}  {'FAN_IN':>6s}  EXPORTS")

        max_mod = 0
        for step in range(np_cnt + 1):
            orig_i = topo[step] if step < np_cnt else np_cnt
            stop_names = {raw_picks[j] for j in deps_of[orig_i]}
            roots = [raw_picks[orig_i]] if step < np_cnt else list(args.targets)
            mod_cnt = count_mod_slice(roots, stop_names)
            max_mod = max(max_mod, mod_cnt)
            dep_ids = [m_ids[j] for j in topo if j in deps_of[orig_i]]
            if step < np_cnt:
                unm = raw_picks[orig_i]
                fi = len(rev[unm])
                print(f"  {m_ids[orig_i]:32s}  {mod_cnt:10d}  {dom_size[unm]:10d}  {fi:6d}  {unm}")
                lines.append(f"(defmilestone {m_ids[orig_i]}")
                lines.append(f'  :doc "Narrow-waist bottleneck ({mod_cnt} modular slice decls, {dom_size[unm]} dominated cone, fan-in {fi}): {unm}"')
                lines.append(f"  :exports ({unm})")
            else:
                print(f"  {m_ids[np_cnt]:32s}  {mod_cnt:10d}  {slice_cnt:10d}  {'-':>6s}  {target_csv}")
                lines.append(f"(defmilestone {m_ids[np_cnt]}")
                lines.append(f'  :doc "Final target theorem(s) ({mod_cnt} modular slice decls vs {slice_cnt} monolithic): {target_csv}"')
                lines.append(f"  :exports ({' '.join(args.targets)})")
            lines.append(f"  :depends ({' '.join(dep_ids)}))")
            lines.append("")

        with open(args.output, "w", encoding="utf-8") as of:
            of.write("\n".join(lines) + "\n")
        print(f"OUTLINE WRITTEN: {args.output} (max milestone slice {max_mod} decls vs {slice_cnt} monolithic)")

    if args.certify:
        co_ns = argparse.Namespace(
            file=args.file,
            outline=args.output,
            out_dir=None,
            fast=args.fast,
            jobs=args.jobs,
            fuel=args.fuel,
        )
        return cmd_check_outline(co_ns)
    return 0


# ---------------------------------------------------------------------
# OP-1: Certified opaque-interface pruning (opaque-slice)
# ---------------------------------------------------------------------

LITERAL_PREREQ_DEFS = frozenset(["String.ofList", "Char.ofNat"])


def _rank_opaque_candidates(exp, sliced, targets, stop_set, prefix_csv=None, max_candidates=64):
    """Rank candidate `def` declarations in SLICED by (bfs_distance_from_targets, -dominated_saved)."""
    target_set = set(targets)
    in_slice = {d.primary_name for d in sliced}
    adj = {}
    rev = collections.defaultdict(set)
    for d in sliced:
        u = d.primary_name
        deps = [dep for dep in exp.decl_direct_deps(d, type_only=(u in stop_set)) if dep in in_slice]
        adj[u] = deps
        for v in deps:
            rev[v].add(u)

    # BFS distance from virtual super-root -> targets
    dist = {}
    q = collections.deque()
    for t in targets:
        if t in in_slice and t not in dist:
            dist[t] = 0
            q.append(t)
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj.get(u, ()):
            if v not in dist:
                dist[v] = du
                q.append(v)

    prefixes = [p.strip() for p in prefix_csv.split(",") if p.strip()] if prefix_csv else []
    cands = []
    for d in sliced:
        u = d.primary_name
        if d.kind != "def" or u in target_set or u in stop_set or u in LITERAL_PREREQ_DEFS:
            continue
        if prefixes and not any(u.startswith(p) for p in prefixes):
            continue
        if u not in dist:
            continue
        # Quick measure of body-only dependencies as proxy for pruning leverage
        all_deps = exp.decl_direct_deps(d, type_only=False)
        type_deps = exp.decl_direct_deps(d, type_only=True)
        body_only = len(all_deps - type_deps)
        cands.append((dist[u], -body_only, -len(rev[u]), u))

    cands.sort()
    names = [c[3] for c in cands]
    if max_candidates and max_candidates > 0:
        names = names[:max_candidates]
    return names


def cmd_opaque_slice(args):
    exp = ExportFile(args.file)
    stop_set = set(s.strip() for s in args.stop_axioms.split(",") if s.strip()) if args.stop_axioms else set()
    for t in args.targets:
        if t not in exp.decl_by_name:
            print(f"ERROR: target declaration {t!r} not found in {args.file}", file=sys.stderr)
            return 1
    for s in stop_set:
        if s not in exp.decl_by_name:
            print(f"ERROR: stop-axiom {s!r} not found in {args.file}", file=sys.stderr)
            return 1

    base_slice = exp.backward_slice(args.targets, stop_at_axioms=stop_set)

    # Hard Soundness Check 1: every explicit --defs candidate MUST be an inhabited def/opaque (never axiom/inductive!)
    if args.defs:
        explicit_defs = [d.strip() for d in args.defs.split(",") if d.strip()]
        for dn in explicit_defs:
            rec = exp.decl_by_name.get(dn)
            if rec is None:
                print(f"ERROR: sealed definition {dn!r} not found in {args.file}", file=sys.stderr)
                return 1
            if rec.kind not in ("def", "opaque"):
                print(
                    f"ERROR: cannot seal non-definition {dn!r} (kind={rec.kind}): "
                    f"only inhabited def/opaque declarations have a conservative provider",
                    file=sys.stderr,
                )
                return 1
        candidates = explicit_defs
    else:
        candidates = _rank_opaque_candidates(
            exp, base_slice, args.targets, stop_set,
            prefix_csv=args.prefix, max_candidates=args.max_candidates,
        )

    has_fast_bin = find_optional_tool("kc-native", "L4L_KC_C_NATIVE") is not None
    probe_fast = args.fast or has_fast_bin

    with tempfile.TemporaryDirectory(prefix="l4l-opaque-slice-") as tmpdir:
        probe_path = os.path.join(tmpdir, "probe.ndjson")

        def test_seal_set(seal_set):
            comb_stop = stop_set | seal_set
            sub_decls = exp.backward_slice(args.targets, stop_at_axioms=comb_stop)
            active = [d.primary_name for d in sub_decls if d.primary_name in seal_set]
            exp.write_slice(probe_path, sub_decls, axiom_overrides=comb_stop)
            allowed = list(STANDARD_AXIOMS) + sorted(stop_set) + active
            rc, _, _ = run_kc_check(
                probe_path,
                fast=probe_fast,
                jobs=args.jobs,
                shelve_theorems=args.shelve_theorems,
                fuel=args.fuel,
                allow_axioms=allowed,
            )
            return rc == 0

        if args.defs and not args.probe:
            confirmed_sealed = set(candidates)
            required_transparent = []
        else:
            confirmed_sealed = set()
            required_transparent = []

            def bisect_group(group):
                if not group:
                    return
                if test_seal_set(confirmed_sealed | set(group)):
                    confirmed_sealed.update(group)
                    return
                if len(group) == 1:
                    required_transparent.append(group[0])
                    return
                mid = len(group) // 2
                bisect_group(group[:mid])
                bisect_group(group[mid:])

            bisect_group(candidates)

        # Build & certify the Upper Slice (sealed definitions become axioms, severing their bodies)
        comb_stop = stop_set | confirmed_sealed
        upper_decls = exp.backward_slice(args.targets, stop_at_axioms=comb_stop)
        active_sealed = sorted(d.primary_name for d in upper_decls if d.primary_name in confirmed_sealed)
        exp.write_slice(args.output, upper_decls, axiom_overrides=(stop_set | set(active_sealed)))

        upper_allowed = list(STANDARD_AXIOMS) + sorted(stop_set) + active_sealed
        rc, out_upper, err_upper = run_kc_check(
            args.output,
            fast=args.fast,
            jobs=args.jobs,
            shelve_theorems=args.shelve_theorems,
            fuel=args.fuel,
            allow_axioms=upper_allowed,
            show_name=args.targets[0],
            hashes=True,
            strict_names=True,
        )
        if err_upper:
            sys.stderr.write(err_upper)
        if rc != 0:
            print(f"UPPER SLICE CERTIFICATION FAILED (exit {rc})", file=sys.stderr)
            return rc

        parsed_upper = parse_show_output(out_upper)
        upper_sigs = {}
        for dn in active_sealed:
            if dn in parsed_upper["axioms"]:
                upper_sigs[dn] = parsed_upper["axioms"][dn][0]
            elif dn in parsed_upper["closure"]:
                upper_sigs[dn] = parsed_upper["closure"][dn][2]
            else:
                rc_d, out_d, err_d = run_kc_check(
                    args.output,
                    fast=args.fast,
                    jobs=args.jobs,
                    shelve_theorems=args.shelve_theorems,
                    fuel=args.fuel,
                    allow_axioms=upper_allowed,
                    show_name=dn,
                    hashes=True,
                    strict_names=True,
                )
                if rc_d != 0:
                    if err_d:
                        sys.stderr.write(err_d)
                    print(f"UPPER INTERFACE SHOW FAILED for {dn} (exit {rc_d})", file=sys.stderr)
                    return rc_d
                pd = parse_show_output(out_d)
                upper_sigs[dn] = pd["target_type_sig"]

        # Hard Soundness Check 2: Two-Slice Conservative Provider Verification
        # Every sealed definition D in active_sealed MUST be proved inhabited as a genuine
        # def/opaque (NOT allowed as an axiom!) with byte-for-byte identical type signature!
        provider_path = args.provider_out or (args.output + ".provider.ndjson")
        provider_sigs = {}
        provider_decl_count = 0
        if active_sealed:
            provider_decls = exp.backward_slice(active_sealed, stop_at_axioms=stop_set)
            provider_decl_count = len(provider_decls)
            exp.write_slice(provider_path, provider_decls, axiom_overrides=stop_set)
            provider_allowed = list(STANDARD_AXIOMS) + sorted(stop_set)

            for dn in active_sealed:
                if dn in provider_sigs:
                    continue
                rc_p, out_p, err_p = run_kc_check(
                    provider_path,
                    fast=args.fast,
                    jobs=args.jobs,
                    shelve_theorems=args.shelve_theorems,
                    fuel=args.fuel,
                    allow_axioms=provider_allowed,
                    show_name=dn,
                    hashes=True,
                    strict_names=True,
                )
                if err_p:
                    sys.stderr.write(err_p)
                if rc_p != 0:
                    print(f"PROVIDER SLICE CERTIFICATION FAILED for {dn} (exit {rc_p})", file=sys.stderr)
                    return rc_p
                pp = parse_show_output(out_p)
                if not pp["target_line"] or pp["target_line"].startswith("axiom "):
                    print(f"PROVIDER VIOLATION: {dn} is not an inhabited def/opaque in provider slice", file=sys.stderr)
                    return 1
                provider_sigs[dn] = pp["target_type_sig"]
                for cname, (ck, _, ctsig, _) in pp["closure"].items():
                    if cname in active_sealed and ck in ("def", "opaque"):
                        provider_sigs[cname] = ctsig

            for dn in active_sealed:
                usig = upper_sigs.get(dn)
                psig = provider_sigs.get(dn)
                if not usig or not psig or usig != psig:
                    print(
                        f"PROVIDER TYPE SIGNATURE MISMATCH for {dn}:\n"
                        f"  upper:    {usig}\n"
                        f"  provider: {psig}",
                        file=sys.stderr,
                    )
                    return 1

        manifest_path = args.manifest_out or (args.output + ".opaque.json")
        manifest = {
            "tool": "lean4lisp-opaque-slice",
            "source_file": args.file,
            "targets": args.targets,
            "verifier": "kc-native" if args.fast else "kc-interp",
            "original_decls": len(exp.decls),
            "base_slice_decls": len(base_slice),
            "upper_slice_decls": len(upper_decls),
            "provider_slice_decls": provider_decl_count,
            "stop_axioms": sorted(stop_set),
            "sealed_defs": [
                {
                    "name": dn,
                    "type_signature": upper_sigs[dn],
                    "type_sha256": sig_sha256(upper_sigs[dn]),
                }
                for dn in active_sealed
            ],
            "required_transparent": sorted(required_transparent),
            "statement_sha256": parsed_upper["statement_sha256"],
        }
        with open(manifest_path, "w", encoding="utf-8") as mf:
            json.dump(manifest, mf, indent=2, sort_keys=True)
            mf.write("\n")

        saved = len(base_slice) - len(upper_decls)
        pct = (100.0 * saved / len(base_slice)) if base_slice else 0.0
        print(
            f"OPAQUE-SLICE CERTIFIED ({'kc-native' if args.fast else 'kc-interp'}): "
            f"{len(exp.decls)} -> {len(base_slice)} -> {len(upper_decls)} decls "
            f"(-{saved} decls, -{pct:.1f}% from base slice; {len(active_sealed)} sealed defs provided)"
        )
        if parsed_upper["statement_sha256"]:
            print(f"STATEMENT_SHA256 ({args.targets[0]}): {parsed_upper['statement_sha256']}")
        print(f"MANIFEST: {manifest_path}")
        return 0


# ---------------------------------------------------------------------
# OP-2: Certified Referee Packets for peer review (referee-packet)
# ---------------------------------------------------------------------

def _expr_dag_count(exp, root_eids):
    seen = set()
    stack = [e for e in root_eids if e in exp.exprs]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        node = exp.exprs[cur]
        if "app" in node:
            stack.extend([node["app"]["fn"], node["app"]["arg"]])
        elif "lam" in node:
            stack.extend([node["lam"]["type"], node["lam"]["body"]])
        elif "forallE" in node:
            stack.extend([node["forallE"]["type"], node["forallE"]["body"]])
        elif "letE" in node:
            stack.extend([node["letE"]["type"], node["letE"]["value"], node["letE"]["body"]])
        elif "proj" in node:
            stack.append(node["proj"]["struct"])
        elif "mdata" in node:
            stack.append(node["mdata"]["expr"])
    return len(seen)


def _write_packet_verify_sh(out_dir):
    verify_sh = os.path.join(out_dir, "verify.sh")
    script = """#!/bin/sh
# Standalone zero-SBCL / zero-Lean referee verification script (OP-2).
# Compiles verifier/interp.c with any C11 compiler and re-verifies every
# milestone slice, opaque provider slice, specification probe, and
# cross-milestone SHA-256 interface glue equation.
set -eu
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
CC_BIN="${CC:-cc}"
JOBS="${JOBS:-1}"

echo "[referee-packet] Compiling standalone C11 KC reference interpreter..."
"$CC_BIN" -std=c11 -O2 -pthread -D_POSIX_C_SOURCE=200809L \\
  "$DIR/verifier/interp.c" -o "$DIR/verifier/kc-interp"

python3 -I - "$DIR" "$JOBS" <<'PY'
import hashlib, json, os, re, subprocess, sys

pkt_dir = sys.argv[1]
jobs = int(sys.argv[2])
with open(os.path.join(pkt_dir, "manifest.json"), "r", encoding="utf-8") as f:
    manifest = json.load(f)

kc_bin = os.path.join(pkt_dir, "verifier", "kc-interp")
kc_files = [os.path.join(pkt_dir, "verifier", "kernel", fn) for fn in manifest["kc_kernel_files"]]
STD_AX = ("propext", "Quot.sound", "Classical.choice")

def split_head(sig):
    in_g = False
    for i, ch in enumerate(sig):
        if ch == "\\u00ab": in_g = True
        elif ch == "\\u00bb": in_g = False
        elif ch == " " and not in_g: return sig[:i]
    return sig

def strip_def_val(sig):
    i, n, in_g, cpos = 0, len(sig), False, -1
    while i < n:
        if sig[i] == "\\u00ab": in_g = True
        elif sig[i] == "\\u00bb": in_g = False
        elif not in_g and sig.startswith(" : ", i):
            cpos = i + 3; break
        i += 1
    if cpos < 0 or cpos >= n: return sig
    pos = cpos
    if sig[pos] == "(":
        d, ins = 0, False
        while pos < n:
            c = sig[pos]
            if c == '"': ins = not ins
            elif not ins:
                if c == "(": d += 1
                elif c == ")":
                    d -= 1
                    if d == 0: pos += 1; break
            pos += 1
    else:
        while pos < n and sig[pos] != " ": pos += 1
    return sig[:pos] if sig[pos:].startswith(" := ") else sig

def parse_show(stdout):
    sec, tline, stmt_sha, axioms, closure = None, None, None, {}, {}
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("=== CLOSURE"): sec = "c"
        elif line == "=== TARGET ===": sec = "t"
        elif line.startswith("=== AXIOMS"): sec = "a"
        elif line.startswith("STATEMENT_SHA256: "): stmt_sha = line.split(": ", 1)[1].strip()
        elif sec == "c" and line and not line.startswith("sha256:") and " " in line:
            ck, csig = line.split(" ", 1)
            closure[split_head(csig)] = (ck, strip_def_val(csig))
        elif sec == "t" and tline is None and line and not line.startswith("sha256:"):
            tline = line
        elif sec == "a" and line.startswith("axiom "):
            body = re.sub(r" \\[(?:non-)?standard\\]$", "", line)
            asig = body[len("axiom "):]
            axioms[split_head(asig)] = asig
    return tline, stmt_sha, axioms, closure

def check_sha(path, expected, label):
    with open(path, "rb") as sf:
        actual = hashlib.sha256(sf.read()).hexdigest()
    if actual != expected:
        print(f"FAIL {label}: SHA-256 tampered ({actual} != {expected})", file=sys.stderr)
        sys.exit(1)

proved = {}
n_sealed_verified = 0
for m in manifest["milestones"]:
    mname = m["name"]
    local_sealed = {}
    if m.get("sealed_defs"):
        prov_path = os.path.join(pkt_dir, m["provider_relpath"])
        check_sha(prov_path, m["provider_sha256"], f"{mname}/provider")
        p_allowed = m["provider_allowed_axioms"]
        verified_defs = {}
        for sd in m["sealed_defs"]:
            dname = sd["name"]
            if dname in verified_defs:
                continue
            cmd = [kc_bin] + kc_files + ["--check-export", prov_path, "--show", dname, "--hashes", "--strict-names"]
            if jobs > 1:
                cmd.extend(["--jobs", str(jobs)])
            if len(p_allowed) == 0:
                cmd.append("--no-axioms")
            else:
                cmd.extend(["--allow-axioms", ",".join(p_allowed)])
            p = subprocess.run(cmd, capture_output=True, text=True)
            if p.returncode != 0:
                print(f"FAIL {mname} (provider {dname}): kc-interp exited {p.returncode}\\n{p.stderr}", file=sys.stderr)
                sys.exit(1)
            ptline, _, paxioms, pclosure = parse_show(p.stdout)
            if not ptline or ptline.startswith("axiom "):
                print(f"FAIL {mname}: sealed definition {dname} is not an inhabited def/opaque in provider", file=sys.stderr)
                sys.exit(1)
            for aname, asig in paxioms.items():
                if aname in STD_AX:
                    continue
                asha = hashlib.sha256(asig.encode("utf-8")).hexdigest()
                if aname not in proved or proved[aname] != asha:
                    print(f"FAIL {mname} (provider {dname}): unproved interface axiom {aname}", file=sys.stderr)
                    sys.exit(1)
            verified_defs[dname] = strip_def_val(ptline.split(" ", 1)[1])
            for cname, (ck, ctsig) in pclosure.items():
                if ck in ("def", "opaque"):
                    verified_defs[cname] = ctsig
        for sd in m["sealed_defs"]:
            dname = sd["name"]
            psig = verified_defs.get(dname)
            psha = hashlib.sha256(psig.encode("utf-8")).hexdigest() if psig else ""
            if psha != sd["type_sha256"]:
                print(f"FAIL {mname}: provider type_sha256 mismatch for sealed def {dname}", file=sys.stderr)
                sys.exit(1)
            local_sealed[dname] = psha
            n_sealed_verified += 1

    slice_path = os.path.join(pkt_dir, m["slice_relpath"])
    check_sha(slice_path, m["slice_sha256"], mname)
    allowed = m["allowed_axioms"]
    for ex in m["exports"]:
        ename = ex["name"]
        cmd = [kc_bin] + kc_files + ["--check-export", slice_path, "--show", ename, "--hashes", "--strict-names"]
        if jobs > 1:
            cmd.extend(["--jobs", str(jobs)])
        if len(allowed) == 0:
            cmd.append("--no-axioms")
        else:
            cmd.extend(["--allow-axioms", ",".join(allowed)])
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0:
            print(f"FAIL {mname} ({ename}): kc-interp exited {p.returncode}\\n{p.stderr}", file=sys.stderr)
            sys.exit(1)
        tline, stmt_sha, axioms, _ = parse_show(p.stdout)
        if stmt_sha != ex["statement_sha256"]:
            print(f"FAIL {mname} ({ename}): STATEMENT_SHA256 mismatch ({stmt_sha} != {ex['statement_sha256']})", file=sys.stderr)
            sys.exit(1)
        tsig = strip_def_val(tline.split(" ", 1)[1])
        tsha = hashlib.sha256(tsig.encode("utf-8")).hexdigest()
        if tsha != ex["type_sha256"]:
            print(f"FAIL {mname} ({ename}): target type_sha256 mismatch", file=sys.stderr)
            sys.exit(1)
        for aname, asig in axioms.items():
            if aname in STD_AX:
                continue
            asha = hashlib.sha256(asig.encode("utf-8")).hexdigest()
            if aname in local_sealed:
                if local_sealed[aname] != asha:
                    print(f"FAIL {mname} ({ename}): mismatched sealed def signature for {aname}", file=sys.stderr)
                    sys.exit(1)
            elif aname not in proved or proved[aname] != asha:
                print(f"FAIL {mname} ({ename}): unproved or mismatched interface axiom {aname}", file=sys.stderr)
                sys.exit(1)
        proved[ename] = tsha
    print(f"  VERIFIED {mname}: {m['decl_count']} decls, {len(m['exports'])} exports")

for sp in manifest.get("spec_probes", []):
    sname = sp["name"]
    target = sp["target"]
    expected_tsha = sp["target_type_sha256"]
    if target in proved and proved[target] != expected_tsha:
        print(f"FAIL spec-probe {sname}: target {target} type_sha256 disagrees with milestone export", file=sys.stderr)
        sys.exit(1)
    for pr in sp["probes"]:
        ppath = os.path.join(pkt_dir, pr["relpath"])
        check_sha(ppath, pr["sha256"], f"probe:{sname}:{pr['probe']}")
        cmd = [kc_bin] + kc_files + ["--check-export", ppath]
        if jobs > 1:
            cmd.extend(["--jobs", str(jobs)])
        if pr["kind"] == "non-vacuous":
            cmd.extend(["--allow-standard-axioms", "--show", pr["probe"], "--hashes", "--strict-names"])
        elif pr["kind"] == "consequence":
            cmd.extend(["--allow-axioms", ",".join(list(STD_AX) + [target]), "--show", pr["probe"], "--hashes", "--strict-names"])
        else:
            cmd.extend(["--allow-axioms", ",".join(list(STD_AX) + [target])])
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != pr["expected_exit"]:
            print(f"FAIL spec-probe {sname} [{pr['kind']}] {pr['probe']}: exit {p.returncode} != {pr['expected_exit']}", file=sys.stderr)
            sys.exit(1)
        if pr["kind"] == "consequence":
            _, _, caxs, _ = parse_show(p.stdout)
            if target in caxs:
                asha = hashlib.sha256(caxs[target].encode("utf-8")).hexdigest()
                if asha != expected_tsha:
                    print(f"FAIL spec-probe {sname} [consequence] {pr['probe']}: mismatched assumed target signature", file=sys.stderr)
                    sys.exit(1)
    print(f"  VERIFIED SPEC-PROBES [{sname}]: {len(sp['probes'])} active specification probes")

if n_sealed_verified:
    print(f"  VERIFIED OPAQUE PROVIDERS: {n_sealed_verified} conservatively sealed helper definitions.")
print(f"REFEREE PACKET VERIFIED: {len(manifest['milestones'])} milestones, {len(proved)} cryptographically glued interfaces.")
PY
"""
    with open(verify_sh, "w", encoding="utf-8") as f:
        f.write(script)
    os.chmod(verify_sh, os.stat(verify_sh).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def _write_packet_referee_md(out_dir, manifest):
    md_path = os.path.join(out_dir, "REFEREE.md")
    lines = [
        f"# Certified Referee Packet: `{manifest['source_file']}`",
        "",
        "Generated by **Lean4Lisp Referee's Microscope** (`OP-2` / `l4l-referee`).",
        "Zero SBCL, zero Lean 4 runtime, and zero `elan` required for independent peer verification:",
        "",
        "```sh",
        "sh verify.sh",
        "```",
        "",
        "---",
        "",
        "## 1. Milestone Dependency DAG",
        "",
        "```mermaid",
        "flowchart TD",
    ]
    for m in manifest["milestones"]:
        mname = m["name"]
        ex_lbl = ", ".join(e["name"].split(".")[-1] for e in m["exports"][:2])
        if len(m["exports"]) > 2:
            ex_lbl += f", +{len(m['exports']) - 2}"
        lines.append(f'  {mname}["{mname}: {ex_lbl} ({m["decl_count"]} decls)"]')
        for dep in m["depends"]:
            lines.append(f"  {dep} --> {mname}")
    lines.extend([
        "```",
        "",
        "## 2. Certified Milestone Overview",
        "",
        "| Milestone | Exports | Modular Decls | Sealed Defs | Axiom Stratum | Max Compression |",
        "|---|---|---:|---:|---|---:|",
    ])
    for m in manifest["milestones"]:
        ex_str = ", ".join(f"`{e['name']}`" for e in m["exports"])
        base_n = m.get("unsealed_decl_count", m["decl_count"])
        if base_n > m["decl_count"]:
            decl_col = f"{m['decl_count']} *(was {base_n}, -{base_n - m['decl_count']})*"
        else:
            decl_col = str(m["decl_count"])
        n_sd = len(m.get("sealed_defs", []))
        max_cr = max((e["compression_ratio"] for e in m["exports"]), default=1.0)
        lines.append(f"| `{m['name']}` | {ex_str} | {decl_col} | {n_sd} | `{m['axiom_stratum']}` | {max_cr:.2f}x |")

    has_census = any("foundational_census" in m for m in manifest["milestones"])
    if has_census:
        lines.extend([
            "",
            "## 3. Foundational Census Scorecard (`OP-7`)",
            "",
            "| Milestone | Axiom-Free | Choice-Free | HoTT K-Free | Proof-Irrel-Free | Fun-Eta-Free | Struct-Eta-Free | Unit-Eta-Free | NatOp-Free |",
            "|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|",
        ])
        bkeys = [
            "axiom_free", "choice_free", "hott_k_free", "proof_irrel_free",
            "fun_eta_free", "struct_eta_free", "unit_eta_free", "natop_free",
        ]
        for m in manifest["milestones"]:
            fc = m.get("foundational_census", {})
            b = fc.get("badges", {})
            cells = ["PASS" if b.get(k) else "uses" for k in bkeys]
            lines.append(f"| `{m['name']}` | " + " | ".join(cells) + " |")

    if manifest.get("spec_probes"):
        lines.extend([
            "",
            "## 4. Active Specification & Non-Vacuity Probes (`OP-3`)",
            "",
            "| Spec Suite | Target | Kind | Probe | Expected Verdict |",
            "|---|---|---|---|---|",
        ])
        for sp in manifest["spec_probes"]:
            for pr in sp["probes"]:
                ev = "ACCEPTED (0)" if pr["expected_exit"] == 0 else "REJECTED (1)"
                lines.append(f"| `{sp['name']}` | `{sp['target']}` | `{pr['kind']}` | `{pr['probe']}` | `{ev}` |")

    lines.extend(["", "## 5. Per-Milestone Mathematical Interfaces", ""])
    for m in manifest["milestones"]:
        lines.append(f"### `{m['name']}`")
        if m.get("doc"):
            lines.append(f"> {m['doc']}")
        lines.append("")
        lines.append(f"- **Slice:** `{m['slice_relpath']}` (`{m['decl_count']}` declarations, SHA-256 `{m['slice_sha256'][:16]}…`)")
        lines.append(f"- **Standard Axioms Used:** `{', '.join(m['standard_axioms_used']) or 'none'}` (`{m['axiom_stratum']}`)")
        if m["assumed_interfaces"]:
            assumed_s = ", ".join(f"`{a['name']}` (from `{a['from_milestone']}`)" for a in m["assumed_interfaces"])
            lines.append(f"- **Assumed Milestone Interfaces:** {assumed_s}")
        if m.get("sealed_defs"):
            sealed_s = ", ".join(f"`{s['name']}`" for s in m["sealed_defs"][:12])
            if len(m["sealed_defs"]) > 12:
                sealed_s += f", +{len(m['sealed_defs']) - 12} more"
            lines.append(f"- **Auto-Sealed Opaque Helpers (`provider.ndjson` certified):** {sealed_s}")
        if "foundational_census" in m:
            choke_notes = []
            for vname, vr in m["foundational_census"].get("variants", {}).items():
                if vr.get("direct_rejected", 0) > 0:
                    cks = ", ".join(f"`{c}`" for c in vr.get("root_chokepoints", [])[:3])
                    choke_notes.append(f"`{vname}` ({vr['direct_rejected']} root: {cks})")
            if choke_notes:
                lines.append(f"- **Foundational Choke Points:** {'; '.join(choke_notes)}")
        for ex in m["exports"]:
            lines.extend([
                "",
                f"#### Export `{ex['name']}` (`{ex['kind']}`)",
                f"- `TYPE_SHA256`: `{ex['type_sha256']}`",
                f"- `STATEMENT_SHA256`: `{ex['statement_sha256']}`",
                f"- Expression DAG compression: `{ex['total_expr_nodes']}` total nodes / `{ex['type_expr_nodes']}` statement nodes (`{ex['compression_ratio']}x`)",
                "```lisp",
                ex["type_signature"],
                "```",
            ])
        lines.append("")

    with open(md_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def cmd_referee_packet(args):
    exp = ExportFile(args.file)
    order, by_name = parse_outline(args.outline)
    out_dir = args.out_dir
    os.makedirs(out_dir, exist_ok=True)

    # Copy standalone C11 verifier + KC kernel sources into out_dir/verifier/
    root = repo_root()
    ver_dir = os.path.join(out_dir, "verifier")
    ver_kdir = os.path.join(ver_dir, "kernel")
    os.makedirs(ver_kdir, exist_ok=True)
    interp_c_src = os.path.join(root, "kc", "ref", "interp.c")
    if os.path.isfile(interp_c_src):
        shutil.copy2(interp_c_src, os.path.join(ver_dir, "interp.c"))
    kc_filenames = [f"{k}.kc" for k in KC_KERNEL_ORDER]
    for kfn in kc_filenames:
        shutil.copy2(os.path.join(root, "kernel", kfn), os.path.join(ver_kdir, kfn))
    shutil.copy2(args.outline, os.path.join(out_dir, "outline.sexp"))

    census_mod = None
    census_base_bin = None
    census_variant_bins = None
    if getattr(args, "with_census", False):
        import importlib.util
        import pathlib
        cspec = importlib.util.spec_from_file_location("l4l_census", os.path.join(root, "scripts", "census.py"))
        census_mod = importlib.util.module_from_spec(cspec)
        cspec.loader.exec_module(census_mod)
        census_base_bin, census_variant_bins = census_mod.ensure_all_variants()

    export_owner = {}
    for m in order:
        for ex in m["exports"]:
            export_owner[ex] = m["name"]

    proved_sigs = {}  # name -> (milestone, type_sig, type_sha256)
    milestone_entries = []
    has_fast_bin = find_optional_tool("kc-native", "L4L_KC_C_NATIVE") is not None

    print(f"REFEREE-PACKET: building {len(order)} certified milestones in {out_dir}")
    for m in order:
        mname = m["name"]
        mdir = os.path.join(out_dir, "milestones", mname)
        os.makedirs(mdir, exist_ok=True)

        dep_exports = []
        dep_set = set(m["depends"])
        for dep_m in m["depends"]:
            dep_exports.extend(by_name[dep_m]["exports"])
        stop_set = set(dep_exports)
        base_sliced = exp.backward_slice(m["exports"], stop_at_axioms=stop_set)

        own_exports = set(m["exports"])
        for d in base_sliced:
            owner = export_owner.get(d.primary_name)
            if owner and owner != mname and owner not in dep_set and d.primary_name not in own_exports:
                print(f"  FAIL {mname}: undeclared cross-milestone dependency {d.primary_name} (owned by {owner})",
                      file=sys.stderr)
                return 1

        sliced = base_sliced
        active_sealed = []
        sealed_records = []
        provider_rel = None
        provider_sha256 = None
        provider_allowed = list(STANDARD_AXIOMS) + list(dep_exports)

        if getattr(args, "auto_opaque", False):
            cands = _rank_opaque_candidates(
                exp, base_sliced, m["exports"], stop_set,
                prefix_csv=getattr(args, "opaque_prefix", None),
                max_candidates=getattr(args, "max_opaque_candidates", 32),
            )
            cands = [c for c in cands if c not in export_owner and c not in set(m["opaque"])]
            if cands:
                probe_fast = args.fast or has_fast_bin
                confirmed_sealed = set()
                with tempfile.TemporaryDirectory(prefix="l4l-rp-opaque-") as tmpdir:
                    probe_path = os.path.join(tmpdir, "probe.ndjson")

                    def test_seal(sset):
                        cstop = stop_set | sset
                        sdecls = exp.backward_slice(m["exports"], stop_at_axioms=cstop)
                        act = [d.primary_name for d in sdecls if d.primary_name in sset]
                        exp.write_slice(probe_path, sdecls, axiom_overrides=cstop, opaque_overrides=set(m["opaque"]))
                        rc_p, _, _ = run_kc_check(
                            probe_path,
                            fast=probe_fast,
                            jobs=args.jobs,
                            shelve_theorems=args.shelve_theorems,
                            fuel=args.fuel,
                            allow_axioms=provider_allowed + act,
                        )
                        return rc_p == 0

                    def bisect_cands(grp):
                        if not grp:
                            return
                        if test_seal(confirmed_sealed | set(grp)):
                            confirmed_sealed.update(grp)
                            return
                        if len(grp) == 1:
                            return
                        mid = len(grp) // 2
                        bisect_cands(grp[:mid])
                        bisect_cands(grp[mid:])

                    bisect_cands(cands)

                if confirmed_sealed:
                    cand_upper = exp.backward_slice(m["exports"], stop_at_axioms=(stop_set | confirmed_sealed))
                    if len(cand_upper) < len(base_sliced):
                        sliced = cand_upper
                        active_sealed = sorted(d.primary_name for d in sliced if d.primary_name in confirmed_sealed)

        slice_rel = os.path.join("milestones", mname, "slice.ndjson")
        slice_path = os.path.join(out_dir, slice_rel)
        exp.write_slice(
            slice_path,
            sliced,
            axiom_overrides=(stop_set | set(active_sealed)),
            opaque_overrides=set(m["opaque"]),
        )
        with open(slice_path, "rb") as sf:
            slice_sha256 = hashlib.sha256(sf.read()).hexdigest()

        # If auto-opaque sealed internal definitions, emit & certify conservative provider.ndjson
        local_sealed_sigs = {}
        if active_sealed:
            provider_rel = os.path.join("milestones", mname, "provider.ndjson")
            provider_path = os.path.join(out_dir, provider_rel)
            provider_decls = exp.backward_slice(active_sealed, stop_at_axioms=stop_set)
            exp.write_slice(provider_path, provider_decls, axiom_overrides=stop_set)
            with open(provider_path, "rb") as pf:
                provider_sha256 = hashlib.sha256(pf.read()).hexdigest()

            for dn in active_sealed:
                if dn in local_sealed_sigs:
                    continue
                rc_pv, out_pv, err_pv = run_kc_check(
                    provider_path,
                    fast=args.fast,
                    jobs=args.jobs,
                    shelve_theorems=args.shelve_theorems,
                    fuel=args.fuel,
                    allow_axioms=provider_allowed,
                    show_name=dn,
                    hashes=True,
                    strict_names=True,
                )
                if err_pv:
                    sys.stderr.write(err_pv)
                if rc_pv != 0:
                    print(f"  FAIL {mname} (provider {dn}): certified check failed (exit {rc_pv})", file=sys.stderr)
                    return rc_pv
                ppv = parse_show_output(out_pv)
                if not ppv["target_line"] or ppv["target_line"].startswith("axiom "):
                    print(f"  FAIL {mname}: sealed def {dn} is not inhabited in provider.ndjson", file=sys.stderr)
                    return 1
                local_sealed_sigs[dn] = ppv["target_type_sig"]
                for cname, (ck, _, ctsig, _) in ppv["closure"].items():
                    if cname in active_sealed and ck in ("def", "opaque"):
                        local_sealed_sigs[cname] = ctsig

            for dn in active_sealed:
                psig = local_sealed_sigs[dn]
                sealed_records.append({
                    "name": dn,
                    "type_signature": psig,
                    "type_sha256": sig_sha256(psig),
                })

        allowed = list(STANDARD_AXIOMS) + list(dep_exports) + list(active_sealed)
        iface_chunks = []
        export_records = []
        std_used = set()
        assumed_records = {}

        for ex in m["exports"]:
            rc, out, err = run_kc_check(
                slice_path,
                fast=args.fast,
                jobs=args.jobs,
                shelve_theorems=args.shelve_theorems,
                fuel=args.fuel,
                allow_axioms=allowed,
                show_name=ex,
                hashes=True,
                strict_names=True,
            )
            if err:
                sys.stderr.write(err)
            if rc != 0:
                print(f"  FAIL {mname} ({ex}): certified check failed (exit {rc})", file=sys.stderr)
                return rc
            iface_chunks.append(f"## Export: {ex}\n" + out)
            parsed = parse_show_output(out)
            tsig = parsed["target_type_sig"]
            if not tsig:
                print(f"  FAIL {mname} ({ex}): missing target signature", file=sys.stderr)
                return 1

            for aname, (asig, _) in parsed["axioms"].items():
                if aname in STANDARD_AXIOMS:
                    std_used.add(aname)
                    continue
                if aname in local_sealed_sigs:
                    if asig != local_sealed_sigs[aname]:
                        print(f"  FAIL {mname} ({ex}): sealed def signature mismatch on {aname}", file=sys.stderr)
                        return 1
                    continue
                if aname not in proved_sigs:
                    print(f"  FAIL {mname} ({ex}): unproved interface axiom {aname}", file=sys.stderr)
                    return 1
                dep_mname, dep_sig, dep_sha = proved_sigs[aname]
                if asig != dep_sig:
                    print(f"  FAIL {mname} ({ex}): signature mismatch on {aname} vs {dep_mname}", file=sys.stderr)
                    return 1
                assumed_records[aname] = {
                    "name": aname,
                    "from_milestone": dep_mname,
                    "type_signature": asig,
                    "type_sha256": dep_sha,
                }

            rec_d = exp.decl_by_name[ex]
            tnodes = _expr_dag_count(exp, exp.decl_expr_ids(rec_d, type_only=True))
            vnodes = _expr_dag_count(exp, exp.decl_expr_ids(rec_d, type_only=False))
            tsha = sig_sha256(tsig)
            proved_sigs[ex] = (mname, tsig, tsha)
            export_records.append({
                "name": ex,
                "kind": rec_d.kind,
                "type_signature": tsig,
                "type_sha256": tsha,
                "statement_sha256": parsed["statement_sha256"],
                "type_expr_nodes": tnodes,
                "total_expr_nodes": vnodes,
                "compression_ratio": round(vnodes / max(1, tnodes), 2),
            })

        iface_rel = os.path.join("milestones", mname, "interface.txt")
        with open(os.path.join(out_dir, iface_rel), "w", encoding="utf-8") as inf:
            inf.write("\n".join(iface_chunks))

        if not std_used:
            stratum = "constructive"
        elif std_used <= {"propext"}:
            stratum = "propext-only"
        elif std_used <= {"propext", "Quot.sound"}:
            stratum = "propext+quot"
        else:
            stratum = "standard-axioms"

        m_entry = {
            "name": mname,
            "doc": m["doc"],
            "depends": m["depends"],
            "opaque": m["opaque"],
            "decl_count": len(sliced),
            "unsealed_decl_count": len(base_sliced),
            "slice_relpath": slice_rel,
            "slice_sha256": slice_sha256,
            "interface_relpath": iface_rel,
            "allowed_axioms": allowed,
            "standard_axioms_used": sorted(std_used),
            "axiom_stratum": stratum,
            "assumed_interfaces": [assumed_records[k] for k in sorted(assumed_records)],
            "exports": export_records,
        }
        if sealed_records:
            m_entry["sealed_defs"] = sealed_records
            m_entry["provider_relpath"] = provider_rel
            m_entry["provider_sha256"] = provider_sha256
            m_entry["provider_allowed_axioms"] = provider_allowed

        if census_mod is not None:
            import pathlib
            fc = census_mod.profile_corpus_file(
                mname,
                pathlib.Path(slice_path),
                census_base_bin,
                census_variant_bins,
                jobs=max(1, args.jobs),
                is_large=(os.path.getsize(slice_path) > 50_000_000),
                interface_axioms=(list(dep_exports) + list(active_sealed)),
                quiet=True,
                display_file=slice_rel,
            )
            m_entry["foundational_census"] = {
                "badges": fc["badges"],
                "baseline": fc["baseline"],
                "variants": fc["variants"],
            }

        milestone_entries.append(m_entry)
        seal_msg = f" (auto-sealed {len(sealed_records)} defs: {len(base_sliced)} -> {len(sliced)})" if sealed_records else ""
        print(f"  PACKAGED {mname}: {len(sliced)} decls, stratum={stratum}, exports={len(export_records)}{seal_msg}")

    # Optional OP-3 active specification probes bundled directly into the Referee Packet
    spec_entries = []
    if getattr(args, "spec_probes", None):
        shutil.copy2(args.spec_probes, os.path.join(out_dir, "spec-probes.sexp"))
        probe_exp = ExportFile(args.probes_export) if getattr(args, "probes_export", None) else exp
        specs = parse_spec_probes(args.spec_probes)
        probes_dir = os.path.join(out_dir, "probes")
        os.makedirs(probes_dir, exist_ok=True)
        for sp in specs:
            sname = sp["name"]
            target = sp["target"]
            if target in proved_sigs:
                _, _, target_tsha = proved_sigs[target]
            else:
                if target not in exp.decl_by_name:
                    print(f"  FAIL spec-probe [{sname}]: target {target!r} missing", file=sys.stderr)
                    return 1
                tpath = os.path.join(probes_dir, f"{sname}-target.ndjson")
                exp.write_slice(tpath, exp.backward_slice([target]))
                rc_t, out_t, err_t = run_kc_check(
                    tpath, fast=args.fast, jobs=args.jobs, fuel=args.fuel,
                    allow_standard_axioms=True, show_name=target, hashes=True, strict_names=True,
                )
                if rc_t != 0:
                    if err_t:
                        sys.stderr.write(err_t)
                    return 1
                target_tsha = sig_sha256(parse_show_output(out_t)["target_type_sig"])

            pr_records = []
            for idx, nv in enumerate(sp["non_vacuous"]):
                if nv not in probe_exp.decl_by_name:
                    print(f"  FAIL spec-probe [{sname}]: non-vacuous {nv!r} missing", file=sys.stderr)
                    return 1
                nv_decls = probe_exp.backward_slice([nv])
                if any(d.primary_name == target for d in nv_decls):
                    print(f"  FAIL spec-probe [{sname}]: witness {nv!r} circularly depends on {target!r}",
                          file=sys.stderr)
                    return 1
                rel = os.path.join("probes", f"{sname}-nv-{idx}.ndjson")
                pp = os.path.join(out_dir, rel)
                probe_exp.write_slice(pp, nv_decls)
                rc_nv, _, err_nv = run_kc_check(
                    pp, fast=args.fast, jobs=args.jobs, fuel=args.fuel,
                    allow_standard_axioms=True, show_name=nv, hashes=True, strict_names=True,
                )
                if rc_nv != 0:
                    if err_nv:
                        sys.stderr.write(err_nv)
                    return 1
                pr_records.append({
                    "kind": "non-vacuous", "probe": nv, "relpath": rel,
                    "sha256": sha256_file(pp), "expected_exit": 0,
                })

            for idx, cq in enumerate(sp["consequences"]):
                if cq not in probe_exp.decl_by_name:
                    print(f"  FAIL spec-probe [{sname}]: consequence {cq!r} missing", file=sys.stderr)
                    return 1
                cq_decls = probe_exp.backward_slice([cq], stop_at_axioms={target})
                rel = os.path.join("probes", f"{sname}-cq-{idx}.ndjson")
                pp = os.path.join(out_dir, rel)
                probe_exp.write_slice(pp, cq_decls, axiom_overrides={target})
                rc_cq, out_cq, err_cq = run_kc_check(
                    pp, fast=args.fast, jobs=args.jobs, fuel=args.fuel,
                    allow_axioms=list(STANDARD_AXIOMS) + [target], show_name=cq, hashes=True, strict_names=True,
                )
                if rc_cq != 0:
                    if err_cq:
                        sys.stderr.write(err_cq)
                    return 1
                cp = parse_show_output(out_cq)
                if target in cp["axioms"] and sig_sha256(cp["axioms"][target][0]) != target_tsha:
                    print(f"  FAIL spec-probe [{sname}]: consequence {cq!r} target signature mismatch",
                          file=sys.stderr)
                    return 1
                pr_records.append({
                    "kind": "consequence", "probe": cq, "relpath": rel,
                    "sha256": sha256_file(pp), "expected_exit": 0,
                })

            for idx, bad in enumerate(sp["must_reject"]):
                rel = os.path.join("probes", f"{sname}-bad-{idx}.ndjson")
                pp = os.path.join(out_dir, rel)
                if os.path.isfile(bad):
                    shutil.copy2(bad, pp)
                else:
                    if bad not in probe_exp.decl_by_name:
                        print(f"  FAIL spec-probe [{sname}]: must-reject {bad!r} missing", file=sys.stderr)
                        return 1
                    bad_decls = probe_exp.backward_slice([bad], stop_at_axioms={target})
                    probe_exp.write_slice(pp, bad_decls, axiom_overrides={target})
                rc_bad, _, _ = run_kc_check(
                    pp, fast=args.fast, jobs=args.jobs, fuel=args.fuel,
                    allow_axioms=list(STANDARD_AXIOMS) + [target],
                )
                if rc_bad != 1:
                    print(f"  FAIL spec-probe [{sname}]: negative probe {bad!r} exited {rc_bad} != 1",
                          file=sys.stderr)
                    return 1
                pr_records.append({
                    "kind": "must-reject", "probe": os.path.basename(bad) if os.path.isfile(bad) else bad,
                    "relpath": rel, "sha256": sha256_file(pp), "expected_exit": 1,
                })

            spec_entries.append({
                "name": sname,
                "doc": sp["doc"],
                "target": target,
                "target_type_sha256": target_tsha,
                "probes": pr_records,
            })
            print(f"  PACKAGED SPEC-PROBES [{sname}]: {len(pr_records)} active probes bundled")

    manifest = {
        "format": "lean4lisp-referee-packet-1.1",
        "source_file": os.path.basename(args.file),
        "verifier_recorded_with": "kc-native" if args.fast else "kc-interp",
        "kc_kernel_files": kc_filenames,
        "milestones": milestone_entries,
    }
    if spec_entries:
        manifest["spec_probes"] = spec_entries
    manifest_path = os.path.join(out_dir, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as mf:
        json.dump(manifest, mf, indent=2, sort_keys=True)
        mf.write("\n")

    _write_packet_referee_md(out_dir, manifest)
    _write_packet_verify_sh(out_dir)
    print(f"REFEREE PACKET READY: {out_dir} (standalone verification: sh {os.path.join(out_dir, 'verify.sh')})")
    return 0


# ---------------------------------------------------------------------
# OP-3: Active Pollack-consistency & non-vacuity specification probes
# ---------------------------------------------------------------------

def parse_spec_probes(path):
    with open(path, "r", encoding="utf-8") as f:
        forms = parse_sexps(f.read())
    specs = []
    for form in forms:
        if not isinstance(form, list) or not form or form[0] != "defspec":
            raise ValueError(f"expected (defspec ...), got: {form}")
        spec = {
            "name": form[1],
            "doc": "",
            "target": form[1],
            "expected_target_sha256": None,
            "expected_statement_sha256": None,
            "non_vacuous": [],
            "consequences": [],
            "must_reject": [],
        }
        i = 2
        while i < len(form):
            k, v = form[i], form[i + 1]
            if k == ":doc":
                spec["doc"] = v
            elif k == ":target":
                spec["target"] = v
            elif k == ":expected-target-sha256":
                spec["expected_target_sha256"] = v
            elif k == ":expected-statement-sha256":
                spec["expected_statement_sha256"] = v
            elif k == ":non-vacuous":
                spec["non_vacuous"] = list(v)
            elif k == ":consequences":
                spec["consequences"] = list(v)
            elif k == ":must-reject":
                spec["must_reject"] = list(v)
            else:
                raise ValueError(f"unknown defspec key {k!r} in {form[1]}")
            i += 2
        specs.append(spec)
    if not specs:
        raise ValueError(f"no (defspec ...) forms in {path}")
    return specs


def cmd_check_spec(args):
    main_exp = ExportFile(args.file)
    probe_exp = ExportFile(args.probes_export) if args.probes_export else main_exp
    specs = parse_spec_probes(args.spec)

    with tempfile.TemporaryDirectory(prefix="l4l-check-spec-") as tmpdir:
        for sp in specs:
            sname = sp["name"]
            target = sp["target"]
            print(f"CHECK-SPEC [{sname}]: target={target}")
            if target not in main_exp.decl_by_name:
                print(f"  FAIL: target {target!r} missing from {args.file}", file=sys.stderr)
                return 1

            # 1. Certify target slice & verify pinned hashes + strict name hygiene
            tslice_path = os.path.join(tmpdir, f"{sname}-target.ndjson")
            tsliced = main_exp.backward_slice([target])
            main_exp.write_slice(tslice_path, tsliced)
            rc, out, err = run_kc_check(
                tslice_path,
                fast=args.fast,
                jobs=args.jobs,
                fuel=args.fuel,
                allow_standard_axioms=True,
                show_name=target,
                hashes=True,
                strict_names=True,
            )
            if err:
                sys.stderr.write(err)
            if rc != 0:
                print(f"  FAIL: target {target} failed certified verification (exit {rc})", file=sys.stderr)
                return 1
            tparsed = parse_show_output(out)
            target_type_sig = tparsed["target_type_sig"]
            target_type_sha = sig_sha256(target_type_sig)

            if sp["expected_target_sha256"] and tparsed["target_hash"] != sp["expected_target_sha256"]:
                print(
                    f"  FAIL: target sha256 mismatch ({tparsed['target_hash']} != {sp['expected_target_sha256']})",
                    file=sys.stderr,
                )
                return 1
            if sp["expected_statement_sha256"] and tparsed["statement_sha256"] != sp["expected_statement_sha256"]:
                print(
                    f"  FAIL: STATEMENT_SHA256 mismatch ({tparsed['statement_sha256']} != {sp['expected_statement_sha256']})",
                    file=sys.stderr,
                )
                return 1

            # 2. Non-vacuity probes: MUST pass under standard axioms AND MUST NOT depend on target!
            for idx, nv in enumerate(sp["non_vacuous"]):
                if nv not in probe_exp.decl_by_name:
                    print(f"  FAIL [non-vacuous]: {nv!r} not found in probe export", file=sys.stderr)
                    return 1
                nv_decls = probe_exp.backward_slice([nv])
                if any(d.primary_name == target for d in nv_decls):
                    print(f"  FAIL [non-vacuous]: witness {nv!r} circularly depends on target {target!r}!",
                          file=sys.stderr)
                    return 1
                nv_path = os.path.join(tmpdir, f"{sname}-nv-{idx}.ndjson")
                probe_exp.write_slice(nv_path, nv_decls)
                rc_nv, _, err_nv = run_kc_check(
                    nv_path,
                    fast=args.fast,
                    jobs=args.jobs,
                    fuel=args.fuel,
                    allow_standard_axioms=True,
                    show_name=nv,
                    hashes=True,
                    strict_names=True,
                )
                if rc_nv != 0:
                    if err_nv:
                        sys.stderr.write(err_nv)
                    print(f"  FAIL [non-vacuous]: witness {nv!r} rejected (exit {rc_nv})", file=sys.stderr)
                    return 1
                print(f"  PASS [non-vacuous]: {nv}")

            # 3. Statement-only consequence probes: target replaced by `axiom`, signature SHA-256 matched!
            for idx, cq in enumerate(sp["consequences"]):
                if cq not in probe_exp.decl_by_name:
                    print(f"  FAIL [consequence]: {cq!r} not found in probe export", file=sys.stderr)
                    return 1
                cq_decls = probe_exp.backward_slice([cq], stop_at_axioms={target})
                cq_path = os.path.join(tmpdir, f"{sname}-cq-{idx}.ndjson")
                probe_exp.write_slice(cq_path, cq_decls, axiom_overrides={target})
                rc_cq, out_cq, err_cq = run_kc_check(
                    cq_path,
                    fast=args.fast,
                    jobs=args.jobs,
                    fuel=args.fuel,
                    allow_axioms=list(STANDARD_AXIOMS) + [target],
                    show_name=cq,
                    hashes=True,
                    strict_names=True,
                )
                if rc_cq != 0:
                    if err_cq:
                        sys.stderr.write(err_cq)
                    print(f"  FAIL [consequence]: {cq!r} failed check (exit {rc_cq})", file=sys.stderr)
                    return 1
                cparsed = parse_show_output(out_cq)
                if target in cparsed["axioms"]:
                    asig = cparsed["axioms"][target][0]
                    if sig_sha256(asig) != target_type_sha:
                        print(f"  FAIL [consequence]: {cq!r} assumed mismatched statement signature for {target}!",
                              file=sys.stderr)
                        return 1
                print(f"  PASS [consequence]: {cq}")

            # 4. Negative / non-degeneracy probes: MUST exit 1 (REJECTED), never 0 (ACCEPTED) or 2/3!
            for idx, bad in enumerate(sp["must_reject"]):
                if os.path.isfile(bad):
                    bad_path = bad
                else:
                    if bad not in probe_exp.decl_by_name:
                        print(f"  FAIL [must-reject]: {bad!r} not found in probe export or filesystem",
                              file=sys.stderr)
                        return 1
                    bad_decls = probe_exp.backward_slice([bad], stop_at_axioms={target})
                    bad_path = os.path.join(tmpdir, f"{sname}-bad-{idx}.ndjson")
                    probe_exp.write_slice(bad_path, bad_decls, axiom_overrides={target})
                rc_bad, _, _ = run_kc_check(
                    bad_path,
                    fast=args.fast,
                    jobs=args.jobs,
                    fuel=args.fuel,
                    allow_axioms=list(STANDARD_AXIOMS) + [target],
                )
                if rc_bad != 1:
                    print(
                        f"  FAIL [must-reject]: negative probe {bad!r} exited {rc_bad} (expected 1 REJECTED)!",
                        file=sys.stderr,
                    )
                    return 1
                print(f"  PASS [must-reject]: {bad} -> REJECTED (exit 1)")

            print(
                f"SPEC CERTIFIED [{sname}]: STATEMENT_SHA256={tparsed['statement_sha256']} "
                f"(non-vacuous={len(sp['non_vacuous'])}, consequences={len(sp['consequences'])}, "
                f"must-reject={len(sp['must_reject'])})"
            )
    return 0


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _fast_or_py_slice(src_path, targets, out_path, stop_axioms=None):
    """Slice SRC_PATH to TARGETS into OUT_PATH using ndjson-fast if available, else Python ExportFile.
    Returns the number of declarations in the emitted slice."""
    fast_tool = find_optional_tool("ndjson-fast", "L4L_NDJSON_FAST")
    stop_set = set(stop_axioms or ())
    if fast_tool is not None:
        cmd = [fast_tool, "slice", src_path, ",".join(targets), out_path]
        if stop_set:
            cmd.extend(["--stop-axioms", ",".join(sorted(stop_set))])
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode == 0:
            m = re.search(r"->\s*(\d+)\s+decls", p.stdout)
            return int(m.group(1)) if m else 0
    exp = ExportFile(src_path)
    sliced = exp.backward_slice(targets, stop_at_axioms=stop_set)
    exp.write_slice(out_path, sliced, axiom_overrides=stop_set)
    return len(sliced)


def compute_problem_pin(problem_path, theorem, *, fast=True, jobs=1, fuel=None):
    """Verify OFFICIAL problem export from scratch and extract canonical statement & closure pin."""
    use_fast = fast and (find_optional_tool("kc-native", "L4L_KC_C_NATIVE") is not None)
    rc, out, err = run_kc_check(
        problem_path,
        fast=use_fast,
        jobs=jobs,
        shelve_theorems=True,
        fuel=fuel,
        show_name=theorem,
        hashes=True,
        strict_names=True,
    )
    if rc != 0:
        detail = (err.strip() or out.strip() or f"exit {rc}")
        raise RuntimeError(f"official problem export failed certified check for {theorem!r}: {detail}")
    parsed = parse_show_output(out)
    if not parsed["target_type_sig"]:
        raise RuntimeError(f"missing canonical target signature for {theorem!r} in {problem_path}")

    official_kind = parsed["target_kind"]
    closure_list = parsed["closure_list"]
    closure_sha = parsed["closure_sha256"]

    # If the official benchmark file used `def THM := sorryAx ...`, extract pure type-only closure
    # by slicing with THM overridden to `axiom` (preserving exact levelParams and type).
    if official_kind == "def":
        with tempfile.TemporaryDirectory(prefix="l4l-pin-def-") as td:
            type_slice = os.path.join(td, "type-only.ndjson")
            _fast_or_py_slice(problem_path, [theorem], type_slice, stop_axioms={theorem})
            rc2, out2, err2 = run_kc_check(
                type_slice,
                fast=use_fast,
                jobs=jobs,
                fuel=fuel,
                show_name=theorem,
                hashes=True,
                strict_names=True,
            )
            if rc2 != 0:
                raise RuntimeError(f"official type-closure extraction failed for {theorem!r}: {err2 or out2}")
            parsed2 = parse_show_output(out2)
            closure_list = parsed2["closure_list"]
            closure_sha = parsed2["closure_sha256"]

    return {
        "format": "lean4lisp-problem-pin-1.0",
        "theorem": theorem,
        "official_file": os.path.basename(problem_path),
        "official_file_sha256": sha256_file(problem_path),
        "official_target_kind": official_kind,
        "target_type_signature": parsed["target_type_sig"],
        "target_type_sha256": sig_sha256(parsed["target_type_sig"]),
        "closure_count": len(closure_list),
        "closure": closure_list,
        "closure_sha256": closure_sha,
        "official_statement_sha256": parsed["statement_sha256"],
    }


def _diff_closures(official_list, candidate_list):
    """Identify exact tampered, missing, added, or reordered declarations in statement closure."""
    off_map = {e["name"]: e for e in official_list}
    cand_map = {e["name"]: e for e in candidate_list}
    diffs = []
    for e in official_list:
        nm = e["name"]
        if nm not in cand_map:
            diffs.append({"name": nm, "issue": "MISSING_FROM_SUBMISSION", "official": e["canonical"]})
        else:
            ce = cand_map[nm]
            if ce["canonical"] != e["canonical"] or ce["sha256"] != e["sha256"]:
                diffs.append({
                    "name": nm,
                    "issue": "DEFINITION_OR_SIGNATURE_TAMPERED",
                    "official_kind": e["kind"],
                    "candidate_kind": ce["kind"],
                    "official_sha256": e["sha256"],
                    "candidate_sha256": ce["sha256"],
                    "official": e["canonical"],
                    "candidate": ce["canonical"],
                })
    for ce in candidate_list:
        nm = ce["name"]
        if nm not in off_map:
            diffs.append({"name": nm, "issue": "UNEXPECTED_CLOSURE_DEPENDENCY", "candidate": ce["canonical"]})
    if not diffs and [e["name"] for e in official_list] != [e["name"] for e in candidate_list]:
        diffs.append({"name": "<order>", "issue": "CLOSURE_TOPOLOGICAL_ORDER_CHANGED"})
    return diffs


def _emit_grade_report(report, out_path):
    text = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if out_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(text)
    print(f"GRADE VERDICT: {report['verdict']} [{report['reason']}] (theorem={report.get('theorem', '?')})")
    if out_path:
        print(f"CERTIFICATE: {out_path}")
    else:
        sys.stdout.write(text)


def cmd_grade(args):
    """Zero-Trust AI / Contest Proof Submission Grader (Offering A: l4l-grade)."""
    t0 = time.monotonic()
    if bool(args.problem) == bool(args.pin):
        print("ERROR: specify exactly one of --problem OFFICIAL.ndjson or --pin PIN.json", file=sys.stderr)
        return 4

    # 1. Load or compute official pinned problem statement
    if args.pin:
        if not os.path.isfile(args.pin):
            print(f"ERROR: pin file not found: {args.pin}", file=sys.stderr)
            return 4
        with open(args.pin, "r", encoding="utf-8") as pf:
            pin = json.load(pf)
        if args.theorem and args.theorem != pin.get("theorem"):
            print(f"ERROR: --theorem {args.theorem!r} disagrees with pin theorem {pin.get('theorem')!r}",
                  file=sys.stderr)
            return 4
        theorem = pin["theorem"]
    else:
        if not args.theorem:
            print("ERROR: --theorem THM is required with --problem", file=sys.stderr)
            return 4
        if not os.path.isfile(args.problem):
            print(f"ERROR: official problem file not found: {args.problem}", file=sys.stderr)
            return 4
        theorem = args.theorem
        try:
            pin = compute_problem_pin(args.problem, theorem, fast=True, jobs=args.jobs, fuel=args.fuel)
        except Exception as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 4

    if args.pin_out:
        os.makedirs(os.path.dirname(os.path.abspath(args.pin_out)), exist_ok=True)
        with open(args.pin_out, "w", encoding="utf-8") as pf:
            json.dump(pin, pf, indent=2, sort_keys=True, ensure_ascii=False)
            pf.write("\n")
        print(
            f"PINNED PROBLEM: {theorem} (target_type_sha256={pin['target_type_sha256']}, "
            f"closure={pin['closure_count']} decls, closure_sha256={pin['closure_sha256']}) -> {args.pin_out}"
        )
        if not args.submission:
            return 0

    if not args.submission:
        print("ERROR: --submission CANDIDATE.ndjson is required (unless only --pin-out is used)", file=sys.stderr)
        return 4
    if not os.path.isfile(args.submission):
        print(f"ERROR: submission file not found: {args.submission}", file=sys.stderr)
        return 4

    # Determine axiom policy (default: standard-axioms with AST shape verification)
    if args.no_axioms:
        policy_mode = "no-axioms"
        allowed_list = []
    elif args.allow_axioms is not None:
        policy_mode = "custom-allowlist"
        allowed_list = [a.strip() for a in args.allow_axioms.split(",") if a.strip()]
    else:
        policy_mode = "standard-axioms"
        allowed_list = list(STANDARD_AXIOMS)

    has_native = find_optional_tool("kc-native", "L4L_KC_C_NATIVE") is not None
    has_interp = find_optional_tool("kc-interp", "L4L_KC_C_INTERP") is not None
    raw_fast = has_native if (args.fast or has_native) else False
    raw_engine_name = "kc-native" if raw_fast else "kc-interp"
    sub_sha = sha256_file(args.submission)

    def finish(verdict, reason, exit_code, **extra):
        rep = {
            "format": "lean4lisp-grade-certificate-1.0",
            "verdict": verdict,
            "reason": reason,
            "theorem": theorem,
            "axiom_policy": policy_mode,
            "allowed_axioms": allowed_list,
            "official_target_type_sha256": pin["target_type_sha256"],
            "official_closure_sha256": pin["closure_sha256"],
            "official_closure_count": pin["closure_count"],
            "submission_file": os.path.basename(args.submission),
            "submission_sha256": sub_sha,
            "wall_sec": round(time.monotonic() - t0, 3),
        }
        rep.update(extra)
        _emit_grade_report(rep, args.output)
        return exit_code

    # 2. Stage A: Whole-file from-scratch kernel verification + Unicode hygiene on RAW candidate.ndjson.
    # Running directly on the raw submission catches malformed JSON, duplicate index/decl lines,
    # OP-9 forged Nat.*/String/Nat/Quot prelude exploits, proof errors, and bidi/homoglyph hygiene.
    rc_raw, out_raw, err_raw = run_kc_check(
        args.submission,
        fast=raw_fast,
        jobs=args.jobs,
        shelve_theorems=True,
        fuel=args.fuel,
        show_name=theorem,
        hashes=True,
        strict_names=True,
    )
    if rc_raw != 0:
        if "WARNING [name-hygiene]" in err_raw:
            return finish(
                "SPOOF_DETECTED", "NAME_HYGIENE_VIOLATION", 1,
                engines_verified=[raw_engine_name],
                detail=err_raw.strip(),
            )
        if "RESULT ACCEPTED" in out_raw and "not found in checked environment" in err_raw:
            return finish(
                "SPOOF_DETECTED", "MISSING_TARGET_THEOREM", 1,
                engines_verified=[raw_engine_name],
                detail=err_raw.strip(),
            )
        if rc_raw == 2:
            return finish(
                "KERNEL_REJECTED", "KERNEL_UNKNOWN_OR_RESOURCE_LIMIT", 2,
                engines_verified=[raw_engine_name],
                detail=(err_raw.strip() or out_raw.strip()),
            )
        return finish(
            "KERNEL_REJECTED", "KERNEL_TYPE_OR_PRELUDE_REJECTED", 1,
            engines_verified=[raw_engine_name],
            detail=(err_raw.strip() or out_raw.strip().splitlines()[-1] if out_raw.strip() else "rejected"),
        )

    parsed_raw = parse_show_output(out_raw)
    cand_kind = parsed_raw["target_kind"]
    allowed_kinds = {"theorem", "def"} if args.allow_def_target else {"theorem"}
    if cand_kind in ("axiom", "opaque"):
        return finish(
            "SPOOF_DETECTED", "TARGET_DECLARED_AS_AXIOM_OR_OPAQUE", 1,
            candidate_target_kind=cand_kind,
            engines_verified=[raw_engine_name],
        )
    if cand_kind not in allowed_kinds:
        return finish(
            "SPOOF_DETECTED", "TARGET_KIND_MISMATCH", 1,
            candidate_target_kind=cand_kind,
            expected_target_kinds=sorted(allowed_kinds),
            engines_verified=[raw_engine_name],
        )

    used_axioms = sorted(parsed_raw["axioms"].keys())
    disallowed = [a for a in used_axioms if a not in set(allowed_list)]
    if disallowed:
        reason = "SORRY_USED" if "sorryAx" in disallowed else "DISALLOWED_AXIOMS_USED"
        return finish(
            "AXIOM_VIOLATION", reason, 1,
            axioms_used=used_axioms,
            disallowed_axioms=disallowed,
            engines_verified=[raw_engine_name],
        )

    # 3. Stage B: Target-cone slice + strict AST-shape axiom certification (& C11 reference dual-check).
    # Slicing drops unused declarations (such as unused `Init.sorryAx` in full Lean 4 `Init` exports)
    # while enforcing `kc_std_axiom_valid` on every axiom & extension in THM's cone.
    engines = [raw_engine_name]
    slice_fast = True if (args.fast and has_native) else (not has_interp)
    slice_engine_name = "kc-native" if slice_fast else "kc-interp"
    if slice_engine_name not in engines:
        engines.append(slice_engine_name)

    with tempfile.TemporaryDirectory(prefix="l4l-grade-") as tmpdir:
        cand_slice = os.path.join(tmpdir, "candidate.slice.ndjson")
        slice_decls = _fast_or_py_slice(args.submission, [theorem], cand_slice)

        use_std_flag = (policy_mode == "standard-axioms") or (
            policy_mode == "custom-allowlist" and len(allowed_list) > 0 and set(allowed_list) <= set(STANDARD_AXIOMS)
        )
        rc_sl, out_sl, err_sl = run_kc_check(
            cand_slice,
            fast=slice_fast,
            jobs=args.jobs,
            shelve_theorems=True,
            fuel=args.fuel,
            no_axioms=(len(allowed_list) == 0),
            allow_standard_axioms=use_std_flag,
            allow_axioms=(allowed_list if (not use_std_flag and len(allowed_list) > 0) else None),
            show_name=theorem,
            hashes=True,
            strict_names=True,
        )
        if rc_sl != 0:
            # Since `used_axioms` already passed the name allowlist check above, a failure here
            # under --allow-standard-axioms / --no-axioms means a standard axiom or prerequisite
            # inductive (propext, Quot.sound, Classical.choice, Eq, Iff, Nonempty, Quot) was forged,
            # or an unvalidated extension (Ext ...) was assumed!
            return finish(
                "SPOOF_DETECTED", "FORGED_STANDARD_AXIOM_OR_EXTENSION", 1,
                axioms_used=used_axioms,
                engines_verified=engines,
                detail=(err_sl.strip() or out_sl.strip()),
            )

        # If custom allowlist mixes custom axioms with standard axioms, still validate standard axiom AST shapes!
        std_in_custom = [a for a in used_axioms if a in STANDARD_AXIOMS]
        if policy_mode == "custom-allowlist" and not use_std_flag and std_in_custom:
            std_slice = os.path.join(tmpdir, "std-axioms.slice.ndjson")
            _fast_or_py_slice(cand_slice, std_in_custom, std_slice)
            rc_std, _, err_std = run_kc_check(
                std_slice,
                fast=slice_fast,
                jobs=args.jobs,
                fuel=args.fuel,
                allow_standard_axioms=True,
            )
            if rc_std != 0:
                return finish(
                    "SPOOF_DETECTED", "FORGED_STANDARD_AXIOM_OR_EXTENSION", 1,
                    axioms_used=used_axioms,
                    engines_verified=engines,
                    detail=err_std.strip(),
                )

        parsed_sl = parse_show_output(out_sl)
        if parsed_sl["statement_sha256"] != parsed_raw["statement_sha256"]:
            return finish(
                "KERNEL_REJECTED", "DUAL_ENGINE_OR_SLICE_HASH_DIVERGENCE", 3,
                raw_statement_sha256=parsed_raw["statement_sha256"],
                slice_statement_sha256=parsed_sl["statement_sha256"],
                engines_verified=engines,
            )

        # 4. Stage C: Pinned Problem-Statement & Transitive Definition-Closure Handshake (R-POLLACK-1)
        cand_type_sig = parsed_sl["target_type_sig"]
        cand_type_sha = sig_sha256(cand_type_sig)
        if cand_type_sha != pin["target_type_sha256"] or cand_type_sig != pin["target_type_signature"]:
            return finish(
                "SPOOF_DETECTED", "TARGET_STATEMENT_MISMATCH", 1,
                official_target_type_signature=pin["target_type_signature"],
                candidate_target_type_signature=cand_type_sig,
                candidate_target_type_sha256=cand_type_sha,
                engines_verified=engines,
            )

        cand_closure_list = parsed_sl["closure_list"]
        cand_closure_sha = parsed_sl["closure_sha256"]
        if cand_kind == "def":
            type_only_sl = os.path.join(tmpdir, "cand-type-only.ndjson")
            _fast_or_py_slice(cand_slice, [theorem], type_only_sl, stop_axioms={theorem})
            rc_to, out_to, err_to = run_kc_check(
                type_only_sl,
                fast=slice_fast,
                jobs=args.jobs,
                fuel=args.fuel,
                show_name=theorem,
                hashes=True,
                strict_names=True,
            )
            if rc_to != 0:
                return finish("KERNEL_REJECTED", "TYPE_CLOSURE_CHECK_FAILED", 1, detail=err_to.strip())
            pto = parse_show_output(out_to)
            cand_closure_list = pto["closure_list"]
            cand_closure_sha = pto["closure_sha256"]

        if cand_closure_sha != pin["closure_sha256"] or cand_closure_list != pin["closure"]:
            diffs = _diff_closures(pin["closure"], cand_closure_list)
            return finish(
                "SPOOF_DETECTED", "CLOSURE_DEFINITION_TAMPERED", 1,
                candidate_closure_sha256=cand_closure_sha,
                tampered_declarations=diffs[:16],
                tampered_count=len(diffs),
                engines_verified=engines,
            )

        # 5. Stage D: Optional Active Pollack-Consistency & Non-Vacuity Specification Probes (OP-3)
        if args.spec_probes:
            if not os.path.isfile(args.spec_probes):
                print(f"ERROR: spec probes file not found: {args.spec_probes}", file=sys.stderr)
                return 4
            cs_ns = argparse.Namespace(
                file=args.submission,
                spec=args.spec_probes,
                probes_export=args.probes_export,
                fast=slice_fast,
                jobs=args.jobs,
                fuel=args.fuel,
            )
            rc_sp = cmd_check_spec(cs_ns)
            if rc_sp != 0:
                return finish(
                    "SPEC_PROBE_FAILED", "ACTIVE_SPECIFICATION_PROBE_FAILED", 1,
                    spec_probes=os.path.basename(args.spec_probes),
                    engines_verified=engines,
                )

        return finish(
            "PASS", "CERTIFIED", 0,
            target_kind=cand_kind,
            target_type_signature=cand_type_sig,
            target_type_sha256=cand_type_sha,
            closure_sha256=cand_closure_sha,
            statement_sha256=parsed_sl["statement_sha256"],
            axioms_used=used_axioms,
            slice_decl_count=slice_decls,
            strict_names_verified=True,
            spec_probes_verified=bool(args.spec_probes),
            engines_verified=engines,
        )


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
    p_slice.add_argument("--proposer", choices=["auto", "python", "c"], default="auto")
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
    p_bn.add_argument("--proposer", choices=["auto", "python", "c"], default="auto")
    p_bn.set_defaults(func=cmd_bottlenecks)

    p_po = sub.add_parser("propose-outline",
                          help="M2: auto-decompose formalization into certified narrow-waist milestone outline.sexp")
    p_po.add_argument("file")
    p_po.add_argument("targets", nargs="+")
    p_po.add_argument("-o", "--output", required=True)
    p_po.add_argument("--milestones", type=int, default=8, help="target total milestone count (default: 8)")
    p_po.add_argument("--max-fan-in", type=int, default=8, help="maximum in-slice fan-in for bottleneck picks")
    p_po.add_argument("--min-dom", type=int, default=0, help="minimum dominated cone size (0 = auto)")
    p_po.add_argument("--prefix", default=None, help="comma-separated namespace prefixes for milestone picks")
    p_po.add_argument("--include-defs", action="store_true", help="also allow `def` declarations as milestones")
    p_po.add_argument("--allow-internal", action="store_true", help="allow _private / ._proof_ helper names")
    p_po.add_argument("--certify", action="store_true", help="immediately certify emitted outline via check-outline")
    p_po.add_argument("--fast", action="store_true", help="use build/kc-native when --certify is set")
    p_po.add_argument("--proposer", choices=["auto", "python", "c"], default="auto")
    p_po.add_argument("--jobs", type=int, default=1)
    p_po.add_argument("--fuel", type=int, default=None)
    p_po.set_defaults(func=cmd_propose_outline)

    p_os = sub.add_parser("opaque-slice", help="OP-1: certified opaque-interface pruning with provider verification")
    p_os.add_argument("file")
    p_os.add_argument("targets", nargs="+")
    p_os.add_argument("-o", "--output", required=True)
    p_os.add_argument("--provider-out", default=None)
    p_os.add_argument("--manifest-out", default=None)
    p_os.add_argument("--stop-axioms", default=None)
    p_os.add_argument("--defs", default=None, help="comma-separated def names to seal")
    p_os.add_argument("--probe", action="store_true", help="bisect --defs instead of assuming all are opaque")
    p_os.add_argument("--prefix", default=None, help="comma-separated prefixes for candidate def discovery")
    p_os.add_argument("--max-candidates", type=int, default=64)
    p_os.add_argument("--fast", action="store_true")
    p_os.add_argument("--shelve-theorems", action="store_true")
    p_os.add_argument("--jobs", type=int, default=1)
    p_os.add_argument("--fuel", type=int, default=None)
    p_os.set_defaults(func=cmd_opaque_slice)

    p_rp = sub.add_parser("referee-packet", help="OP-2: build standalone certified peer-review referee packet")
    p_rp.add_argument("file")
    p_rp.add_argument("outline")
    p_rp.add_argument("-o", "--out-dir", required=True)
    p_rp.add_argument("--auto-opaque", action="store_true",
                      help="auto-seal non-unfolded lower definitions with conservative provider verification")
    p_rp.add_argument("--max-opaque-candidates", type=int, default=32,
                      help="max candidate definitions probed per milestone under --auto-opaque")
    p_rp.add_argument("--opaque-prefix", default=None,
                      help="comma-separated prefixes for --auto-opaque candidate discovery")
    p_rp.add_argument("--with-census", action="store_true",
                      help="embed OP-7 8-badge Foundational Census Scorecard into manifest.json & REFEREE.md")
    p_rp.add_argument("--spec-probes", default=None,
                      help="bundle & verify OP-3 (defspec ...) specification probes inside the packet")
    p_rp.add_argument("--probes-export", default=None,
                      help="optional companion export containing OP-3 probe terms")
    p_rp.add_argument("--fast", action="store_true")
    p_rp.add_argument("--shelve-theorems", action="store_true")
    p_rp.add_argument("--jobs", type=int, default=1)
    p_rp.add_argument("--fuel", type=int, default=None)
    p_rp.set_defaults(func=cmd_referee_packet)

    p_cs = sub.add_parser("check-spec", help="OP-3: active Pollack-consistency & non-vacuity specification probes")
    p_cs.add_argument("file")
    p_cs.add_argument("spec")
    p_cs.add_argument("--probes-export", default=None)
    p_cs.add_argument("--fast", action="store_true")
    p_cs.add_argument("--jobs", type=int, default=1)
    p_cs.add_argument("--fuel", type=int, default=None)
    p_cs.set_defaults(func=cmd_check_spec)

    p_gr = sub.add_parser("grade", help="Zero-trust AI / contest proof submission grader (l4l-grade)")
    p_gr.add_argument("--problem", default=None, help="official problem statement NDJSON 3.1.0 export")
    p_gr.add_argument("--pin", default=None, help="pre-computed problem pin JSON (from --pin-out)")
    p_gr.add_argument("--pin-out", default=None, help="write official problem statement pin JSON to PATH")
    p_gr.add_argument("--submission", default=None, help="candidate AI / contest proof submission NDJSON")
    p_gr.add_argument("--theorem", default=None, help="target theorem declaration name")
    p_gr.add_argument("--spec-probes", default=None, help="optional OP-3 (defspec ...) probes .sexp")
    p_gr.add_argument("--probes-export", default=None, help="optional companion export containing OP-3 probe terms")
    p_gr.add_argument("--no-axioms", action="store_true", help="forbid all axioms (strictly constructive)")
    p_gr.add_argument("--allow-standard-axioms", action="store_true",
                      help="allow only AST-verified propext, Quot.sound, Classical.choice (default)")
    p_gr.add_argument("--allow-axioms", default=None, help="comma-separated custom axiom allowlist")
    p_gr.add_argument("--allow-def-target", action="store_true",
                      help="allow target to be proved as a `def` in addition to `theorem`")
    p_gr.add_argument("--fast", action="store_true",
                      help="use compiled kc-native for slice certification instead of dual-checking on kc-interp")
    p_gr.add_argument("--jobs", type=int, default=1)
    p_gr.add_argument("--fuel", type=int, default=None)
    p_gr.add_argument("-o", "--output", default=None, help="write JSON grading certificate to PATH")
    p_gr.set_defaults(func=cmd_grade)

    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
