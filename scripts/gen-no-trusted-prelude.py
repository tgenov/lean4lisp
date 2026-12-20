#!/usr/bin/env -S python3 -I
"""gen-no-trusted-prelude.py -- Generate the standalone No-Trusted-Prelude
adversarial & positive NDJSON 3.1.0 benchmark corpus (OP-9).

Produces self-contained Lean 4 export 3.1.0 test files under:
  test/data/no-trusted-prelude/
    good/*.ndjson     -- valid zero-axiom no-trusted-prelude exports (MUST ACCEPT)
    bad/*.ndjson      -- forged Nat/Bool/String shapes, forged Nat.* op False
                         exploits, and forged Quot prerequisites (MUST REJECT)
    policy/*.ndjson   -- forged standard axioms (propext / Classical.choice)
                         and bidi-spoofed names (tested under policy flags)
    manifest.json     -- machine-readable case descriptions, rules, and SHA-256

Zero external dependencies (Python 3 stdlib only). Deterministic byte output.
"""
import hashlib
import json
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "test" / "data" / "no-trusted-prelude"
ARENA_PR1_DIR = ROOT / "arena" / "pr1-bad-prelude" / "tests" / "bad-prelude"


class NDJSONBuilder:
    """Deterministic Lean 4 export format 3.1.0 / 3.2.0 builder with DAG interning."""

    def __init__(self, fmt_version: str = "3.1.0"):
        assert fmt_version in ("3.1.0", "3.2.0"), f"unsupported fmt_version: {fmt_version}"
        self.fmt_version = fmt_version
        if fmt_version == "3.1.0":
            self.lines = [
                {"meta": {
                    "exporter": {"name": "lean4lisp-no-trusted-prelude", "version": "1.0.0"},
                    "format": {"version": "3.1.0"},
                    "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"},
                }}
            ]
        else:
            self.lines = [
                {"meta": {
                    "exporter": {"name": "lean4export", "version": "3.2.0"},
                    "format": {"version": "3.2.0"},
                    "lean": {"githash": "4b0b4e960f459d46bcc702df65fcda065cba602f", "version": "4.38.0-rc1"},
                }}
            ]
        self._next_in = 1
        self._name_tab = {"": 0}
        self._next_il = 1
        self._lvl_tab = {("zero",): 0}
        self._next_ie = 0
        self._expr_tab = {}

    def name_str(self, pre_id: int, seg: str) -> int:
        key = ("s", pre_id, seg)
        if key in self._name_tab:
            return self._name_tab[key]
        nid = self._next_in
        self._next_in += 1
        self._name_tab[key] = nid
        self.lines.append({"in": nid, "str": {"pre": pre_id, "str": seg}})
        return nid

    def name(self, dotted: str) -> int:
        if not dotted:
            return 0
        cur = 0
        for seg in dotted.split("."):
            cur = self.name_str(cur, seg)
        return cur

    def lvl_zero(self) -> int:
        return 0

    def lvl_succ(self, l: int) -> int:
        key = ("succ", l)
        if key in self._lvl_tab:
            return self._lvl_tab[key]
        lid = self._next_il
        self._next_il += 1
        self._lvl_tab[key] = lid
        self.lines.append({"il": lid, "succ": l})
        return lid

    def lvl_max(self, a: int, b: int) -> int:
        key = ("max", a, b)
        if key in self._lvl_tab:
            return self._lvl_tab[key]
        lid = self._next_il
        self._next_il += 1
        self._lvl_tab[key] = lid
        self.lines.append({"il": lid, "max": [a, b]})
        return lid

    def lvl_imax(self, a: int, b: int) -> int:
        key = ("imax", a, b)
        if key in self._lvl_tab:
            return self._lvl_tab[key]
        lid = self._next_il
        self._next_il += 1
        self._lvl_tab[key] = lid
        self.lines.append({"il": lid, "imax": [a, b]})
        return lid

    def lvl_param(self, pname: str) -> int:
        nid = self.name(pname)
        key = ("param", nid)
        if key in self._lvl_tab:
            return self._lvl_tab[key]
        lid = self._next_il
        self._next_il += 1
        self._lvl_tab[key] = lid
        self.lines.append({"il": lid, "param": nid})
        return lid

    def _intern_ie(self, key, payload) -> int:
        if key in self._expr_tab:
            return self._expr_tab[key]
        eid = self._next_ie
        self._next_ie += 1
        self._expr_tab[key] = eid
        rec = {"ie": eid}
        rec.update(payload)
        self.lines.append(rec)
        return eid

    def sort(self, lid: int) -> int:
        return self._intern_ie(("sort", lid), {"sort": lid})

    def bvar(self, idx: int) -> int:
        return self._intern_ie(("bvar", idx), {"bvar": idx})

    def const(self, dotted: str, us=()) -> int:
        nid = self.name(dotted)
        ust = tuple(us)
        return self._intern_ie(("const", nid, ust), {"const": {"name": nid, "us": list(ust)}})

    def app(self, fn: int, arg: int) -> int:
        return self._intern_ie(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

    def apps(self, fn: int, *args: int) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._intern_ie(("lam", nid, ty, body, bi),
                               {"lam": {"name": nid, "type": ty, "body": body, "binderInfo": bi}})

    def pi(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._intern_ie(("pi", nid, ty, body, bi),
                               {"forallE": {"name": nid, "type": ty, "body": body, "binderInfo": bi}})

    def nat_lit(self, n: int) -> int:
        s = str(n)
        return self._intern_ie(("natVal", s), {"natVal": s})

    def str_lit(self, s: str) -> int:
        return self._intern_ie(("strVal", s), {"strVal": s})

    def add_axiom(self, name: str, ty: int, lparams=(), unsafe: bool = False):
        nid = self.name(name)
        lps = [self.name(p) for p in lparams]
        self.lines.append({"axiom": {"name": nid, "levelParams": lps, "type": ty, "isUnsafe": unsafe}})

    def add_def(self, name: str, ty: int, val: int, lparams=(), hint="regular"):
        nid = self.name(name)
        lps = [self.name(p) for p in lparams]
        hints = {"regular": 1} if hint == "regular" else "abbrev"
        self.lines.append({
            "def": {"name": nid, "levelParams": lps, "type": ty, "value": val,
                    "hints": hints, "safety": "safe", "all": [nid]}
        })

    def add_thm(self, name: str, ty: int, val: int, lparams=()):
        nid = self.name(name)
        lps = [self.name(p) for p in lparams]
        self.lines.append({
            "thm": {"name": nid, "levelParams": lps, "type": ty, "value": val, "all": [nid]}
        })

    def add_quot(self, kind: str, name: str, ty: int, lparams=()):
        nid = self.name(name)
        lps = [self.name(p) for p in lparams]
        self.lines.append({"quot": {"kind": kind, "name": nid, "levelParams": lps, "type": ty}})

    def make_type_record(self, *, name: int, level_params: list, ty: int,
                         num_params: int, num_indices: int, all_names: list, ctors: list,
                         num_nested: int = 0, is_rec: bool = False, is_unsafe: bool = False,
                         is_refl: bool = False, is_impred: bool = False, is_k: bool = False,
                         has_proj: bool = False, has_eta: bool = False, has_large_elim: bool = True) -> dict:
        rec = {
            "name": name, "levelParams": level_params, "type": ty,
            "numParams": num_params, "numIndices": num_indices,
            "all": all_names, "ctors": ctors, "numNested": num_nested,
            "isRec": is_rec, "isUnsafe": is_unsafe,
        }
        if self.fmt_version == "3.1.0":
            rec["isReflexive"] = is_refl
        else:
            rec["isImpredicative"] = is_impred
            rec["isK"] = is_k
            rec["hasProjections"] = has_proj
            rec["hasEta"] = has_eta
            rec["hasLargeElim"] = has_large_elim
        return rec

    def serialize(self) -> str:
        return "".join(json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n"
                       for obj in self.lines)


def emit_genuine_eq(b: NDJSONBuilder):
    """Emit standard Lean 4 `Eq.{u_1}` inductive with `Eq.refl` and `Eq.rec.{u, u_1}`."""
    n_eq = b.name("Eq")
    n_refl = b.name("Eq.refl")
    n_rec = b.name("Eq.rec")
    n_u1 = b.name("u_1")
    n_u = b.name("u")
    l_u1 = b.lvl_param("u_1")
    l_u = b.lvl_param("u")
    s_u1 = b.sort(l_u1)
    s_u = b.sort(l_u)
    s_0 = b.sort(0)

    # Eq : {α : Sort u_1} -> α -> α -> Prop
    eq_ty = b.pi("α", s_u1, b.pi("a", b.bvar(0), b.pi("b", b.bvar(1), s_0), "default"), "implicit")
    # Eq.refl : {α : Sort u_1} -> (a : α) -> Eq.{u_1} α a a
    c_eq_u1 = b.const("Eq", [l_u1])
    refl_body = b.apps(c_eq_u1, b.bvar(1), b.bvar(0), b.bvar(0))
    refl_ty = b.pi("α", s_u1, b.pi("a", b.bvar(0), refl_body, "default"), "implicit")

    # Eq.rec.{u, u_1} :
    #   {α : Sort u_1} -> {a : α} ->
    #   {motive : (x : α) -> Eq.{u_1} α a x -> Sort u} ->
    #   (refl : motive a (Eq.refl.{u_1} α a)) ->
    #   {b : α} -> (t : Eq.{u_1} α a b) -> motive b t
    # Under α(1), a(0): motive_ty = (x : α[bvar 1]) -> Eq α[bvar 2] a[bvar 1] x[bvar 0] -> Sort u
    motive_eq = b.apps(c_eq_u1, b.bvar(2), b.bvar(1), b.bvar(0))
    motive_ty = b.pi("x", b.bvar(1), b.pi("t", motive_eq, s_u))
    # Under α(2), a(1), motive(0): refl_minor_ty = motive[0] a[1] (Eq.refl α[2] a[1])
    c_refl_u1 = b.const("Eq.refl", [l_u1])
    refl_minor_ty = b.apps(b.bvar(0), b.bvar(1), b.apps(c_refl_u1, b.bvar(2), b.bvar(1)))
    # Under α(3), a(2), motive(1), refl(0): {b : α[3]} -> (t : Eq α[4] a[3] b[0]) -> motive[2] b[0] (wait: under t, motive is 3, b is 1, t is 0!)
    t_eq = b.apps(c_eq_u1, b.bvar(4), b.bvar(3), b.bvar(0))
    rec_cod = b.apps(b.bvar(3), b.bvar(1), b.bvar(0))
    rec_ty = b.pi("α", s_u1,
                  b.pi("a", b.bvar(0),
                       b.pi("motive", motive_ty,
                            b.pi("refl", refl_minor_ty,
                                 b.pi("b", b.bvar(3),
                                      b.pi("t", t_eq, rec_cod),
                                      "implicit"),
                                 "default"),
                            "implicit"),
                       "implicit"),
                  "implicit")
    # Rule rhs: fun {α} {a} {motive} (refl) => refl (bvar 0)
    rec_rhs = b.lam("α", s_u1,
                    b.lam("a", b.bvar(0),
                          b.lam("motive", motive_ty,
                                b.lam("refl", refl_minor_ty, b.bvar(0))),
                          "default"),
                    "implicit")

    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_eq, level_params=[n_u1], ty=eq_ty,
                num_params=2, num_indices=1, all_names=[n_eq], ctors=[n_refl],
                is_rec=False, is_k=True, has_large_elim=True,
            )],
            "ctors": [{
                "name": n_refl, "levelParams": [n_u1], "type": refl_ty,
                "induct": n_eq, "cidx": 0, "numParams": 2, "numFields": 0, "isUnsafe": False,
            }],
            "recs": [{
                "name": n_rec, "levelParams": [n_u, n_u1], "type": rec_ty,
                "all": [n_eq], "numParams": 2, "numIndices": 1, "numMotives": 1, "numMinors": 1,
                "rules": [{"ctor": n_refl, "nfields": 0, "rhs": rec_rhs}],
                "k": True, "isUnsafe": False,
            }],
        }
    })


def emit_bool_inductive(b: NDJSONBuilder, ctor_names=("Bool.false", "Bool.true")):
    """Emit 2-nullary-ctor `Bool : Type` inductive (allows testing swapped ctors!)."""
    n_bool = b.name("Bool")
    n_c0 = b.name(ctor_names[0])
    n_c1 = b.name(ctor_names[1])
    n_rec = b.name("Bool.rec")
    n_u = b.name("u")
    l_u = b.lvl_param("u")
    l_1 = b.lvl_succ(0)
    s_1 = b.sort(l_1)
    s_u = b.sort(l_u)
    c_bool = b.const("Bool")
    c_0 = b.const(ctor_names[0])
    c_1 = b.const(ctor_names[1])

    motive_ty = b.pi("t", c_bool, s_u)
    # Under motive(0): m0_ty = motive c_0
    m0_ty = b.app(b.bvar(0), c_0)
    # Under motive(1), m0(0): m1_ty = motive c_1
    m1_ty = b.app(b.bvar(1), c_1)
    # Under motive(2), m0(1), m1(0): (t : Bool) -> motive[3] t[0]
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("m0", m0_ty,
                       b.pi("m1", m1_ty,
                            b.pi("t", c_bool, b.app(b.bvar(3), b.bvar(0))))),
                  "implicit")
    rhs0 = b.lam("motive", motive_ty, b.lam("m0", m0_ty, b.lam("m1", m1_ty, b.bvar(1))))
    rhs1 = b.lam("motive", motive_ty, b.lam("m0", m0_ty, b.lam("m1", m1_ty, b.bvar(0))))

    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_bool, level_params=[], ty=s_1,
                num_params=0, num_indices=0, all_names=[n_bool], ctors=[n_c0, n_c1],
                is_rec=False, has_large_elim=True,
            )],
            "ctors": [
                {"name": n_c0, "levelParams": [], "type": c_bool,
                 "induct": n_bool, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": n_c1, "levelParams": [], "type": c_bool,
                 "induct": n_bool, "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False},
            ],
            "recs": [{
                "name": n_rec, "levelParams": [n_u], "type": rec_ty,
                "all": [n_bool], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                "rules": [
                    {"ctor": n_c0, "nfields": 0, "rhs": rhs0},
                    {"ctor": n_c1, "nfields": 0, "rhs": rhs1},
                ],
                "k": False, "isUnsafe": False,
            }],
        }
    })


def emit_genuine_nat(b: NDJSONBuilder, zero_name="Nat.zero", succ_name="Nat.succ"):
    """Emit standard `Nat : Type` inductive with `Nat.zero`, `Nat.succ`, and `Nat.rec.{u}`."""
    n_nat = b.name("Nat")
    n_zero = b.name(zero_name)
    n_succ = b.name(succ_name)
    n_rec = b.name("Nat.rec")
    n_u = b.name("u")
    l_u = b.lvl_param("u")
    l_1 = b.lvl_succ(0)
    s_1 = b.sort(l_1)
    s_u = b.sort(l_u)
    c_nat = b.const("Nat")
    c_zero = b.const(zero_name)
    c_succ = b.const(succ_name)

    succ_ty = b.pi("n", c_nat, c_nat)
    motive_ty = b.pi("t", c_nat, s_u)
    # Under motive(0): mz_ty = motive Nat.zero
    mz_ty = b.app(b.bvar(0), c_zero)
    # Under motive(1), mz(0): ms_ty = (n : Nat) -> (ih : motive[2] n[0]) -> motive[3] (Nat.succ n[1])
    ms_ty = b.pi("n", c_nat,
                 b.pi("n_ih", b.app(b.bvar(2), b.bvar(0)),
                      b.app(b.bvar(3), b.app(c_succ, b.bvar(1)))))
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("zero", mz_ty,
                       b.pi("succ", ms_ty,
                            b.pi("t", c_nat, b.app(b.bvar(3), b.bvar(0))))),
                  "implicit")
    rhs_zero = b.lam("motive", motive_ty, b.lam("zero", mz_ty, b.lam("succ", ms_ty, b.bvar(1))))
    # Under motive(3), zero(2), succ(1), n(0): succ n (Nat.rec.{u} motive zero succ n)
    c_rec_u = b.const("Nat.rec", [l_u])
    rec_call = b.apps(c_rec_u, b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0))
    rhs_succ_body = b.apps(b.bvar(1), b.bvar(0), rec_call)
    rhs_succ = b.lam("motive", motive_ty,
                     b.lam("zero", mz_ty,
                           b.lam("succ", ms_ty,
                                 b.lam("n", c_nat, rhs_succ_body))))

    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_nat, level_params=[], ty=s_1,
                num_params=0, num_indices=0, all_names=[n_nat], ctors=[n_zero, n_succ],
                is_rec=True, has_large_elim=True,
            )],
            "ctors": [
                {"name": n_zero, "levelParams": [], "type": c_nat,
                 "induct": n_nat, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": n_succ, "levelParams": [], "type": succ_ty,
                 "induct": n_nat, "cidx": 1, "numParams": 0, "numFields": 1, "isUnsafe": False},
            ],
            "recs": [{
                "name": n_rec, "levelParams": [n_u], "type": rec_ty,
                "all": [n_nat], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                "rules": [
                    {"ctor": n_zero, "nfields": 0, "rhs": rhs_zero},
                    {"ctor": n_succ, "nfields": 1, "rhs": rhs_succ},
                ],
                "k": False, "isUnsafe": False,
            }],
        }
    })


def emit_empty_type_inductive(b: NDJSONBuilder, type_name: str):
    """Emit an uninhabited 0-constructor inductive `type_name : Type` (with valid recursor)."""
    n_t = b.name(type_name)
    n_rec = b.name(f"{type_name}.rec")
    n_u = b.name("u")
    l_u = b.lvl_param("u")
    l_1 = b.lvl_succ(0)
    s_1 = b.sort(l_1)
    s_u = b.sort(l_u)
    c_t = b.const(type_name)
    motive_ty = b.pi("t", c_t, s_u)
    rec_ty = b.pi("motive", motive_ty, b.pi("t", c_t, b.app(b.bvar(1), b.bvar(0))), "implicit")
    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_t, level_params=[], ty=s_1,
                num_params=0, num_indices=0, all_names=[n_t], ctors=[],
                is_rec=False, has_large_elim=True,
            )],
            "ctors": [],
            "recs": [{
                "name": n_rec, "levelParams": [n_u], "type": rec_ty,
                "all": [n_t], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 0,
                "rules": [], "k": False, "isUnsafe": False,
            }],
        }
    })


def emit_one_nullary_ctor_inductive(b: NDJSONBuilder, type_name: str, ctor_name: str):
    """Emit 1-nullary-ctor inductive `type_name : Type | ctor_name : type_name`."""
    n_t = b.name(type_name)
    n_c = b.name(ctor_name)
    n_rec = b.name(f"{type_name}.rec")
    n_u = b.name("u")
    l_u = b.lvl_param("u")
    l_1 = b.lvl_succ(0)
    s_1 = b.sort(l_1)
    s_u = b.sort(l_u)
    c_t = b.const(type_name)
    c_c = b.const(ctor_name)
    motive_ty = b.pi("t", c_t, s_u)
    mc_ty = b.app(b.bvar(0), c_c)
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("m0", mc_ty, b.pi("t", c_t, b.app(b.bvar(2), b.bvar(0)))),
                  "implicit")
    rhs0 = b.lam("motive", motive_ty, b.lam("m0", mc_ty, b.bvar(0)))
    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_t, level_params=[], ty=s_1,
                num_params=0, num_indices=0, all_names=[n_t], ctors=[n_c],
                is_rec=False, has_large_elim=True,
            )],
            "ctors": [{
                "name": n_c, "levelParams": [], "type": c_t,
                "induct": n_t, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False,
            }],
            "recs": [{
                "name": n_rec, "levelParams": [n_u], "type": rec_ty,
                "all": [n_t], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1,
                "rules": [{"ctor": n_c, "nfields": 0, "rhs": rhs0}],
                "k": False, "isUnsafe": False,
            }],
        }
    })


def emit_false_true_defs(b: NDJSONBuilder):
    """Impredicative zero-axiom `False : Prop` and `True : Prop` + `True.intro`."""
    s0 = b.sort(0)
    # False := forall (P : Prop), P
    false_val = b.pi("P", s0, b.bvar(0))
    b.add_def("False", s0, false_val)
    # True := forall (P : Prop), P -> P
    true_val = b.pi("P", s0, b.pi("h", b.bvar(0), b.bvar(1)))
    b.add_def("True", s0, true_val)
    true_intro = b.lam("P", s0, b.lam("h", b.bvar(0), b.bvar(0)))
    b.add_def("True.intro", b.const("True"), true_intro)


def emit_eq_zero_one_to_false(b: NDJSONBuilder, zero_lit_or_const: int, one_lit_or_const: int, h_eq_expr: int):
    """Emit `isZero`, `eqZeroOneFalse`, and `thm contradiction : False` from `h : Eq Nat 0 1`."""
    s0 = b.sort(0)
    l1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    c_false = b.const("False")
    c_true = b.const("True")
    c_tintro = b.const("True.intro")

    # isZero (n : Nat) : Prop := Nat.rec.{1} (fun _ => Prop) True (fun _ _ => False) n
    motive = b.lam("k", c_nat, s0)
    succ_step = b.lam("k", c_nat, b.lam("ih", s0, c_false))
    is_zero_val = b.lam("n", c_nat,
                        b.apps(b.const("Nat.rec", [l1]), motive, c_true, succ_step, b.bvar(0)))
    b.add_def("isZero", b.pi("n", c_nat, s0), is_zero_val)

    # eq_motive : (x : Nat) -> Eq.{1} Nat 0 x -> Prop := fun x _ => isZero x
    c_eq1 = b.const("Eq", [l1])
    eq_motive = b.lam("x", c_nat,
                      b.lam("heq", b.apps(c_eq1, c_nat, zero_lit_or_const, b.bvar(0)),
                            b.app(b.const("isZero"), b.bvar(1))))
    # Eq.rec.{0, 1} Nat 0 eq_motive True.intro 1 h_eq_expr : isZero 1 == False
    prf_false = b.apps(b.const("Eq.rec", [0, l1]),
                       c_nat, zero_lit_or_const, eq_motive, c_tintro, one_lit_or_const, h_eq_expr)
    b.add_thm("contradiction", c_false, prf_false)


def build_forged_natop_false_case(op_name: str, const_ret: int, arg1_lit: int, arg2_lit: int,
                                  accel_res: int, fmt_version: str = "3.1.0") -> str:
    """Zero-axiom `theorem contradiction : False` exploit against any checker that
    accelerates `op_name` by name without validating its defining equations (`NATOP-VALID`).

    1. Defines `op_name (x y : Nat) : Nat := const_ret` (constant function!).
    2. Proves `lem : forall x : Nat, Eq Nat const_ret (op_name x arg2_lit) := fun x => Eq.refl Nat const_ret`
       (valid because on variable `x`, hardware acceleration cannot fire, so `op_name x arg2_lit` unfolds to `const_ret`).
    3. Instantiates `bad_eq : Eq Nat const_ret accel_res := lem arg1_lit`.
       - Sound kernel (`NATOP-VALID`): refuses to accelerate forged `op_name`, unfolds `op_name arg1 arg2 -> const_ret`,
         and REJECTS `Eq Nat const_ret const_ret == Eq Nat const_ret accel_res`!
       - Unsound kernel (blind name acceleration): accelerates `op_name arg1 arg2 -> accel_res`, ACCEPTS `bad_eq`,
         and ACCEPTS `theorem contradiction : False` with ZERO axioms!
    """
    assert (const_ret, accel_res) in ((0, 1), (1, 0))
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    emit_bool_inductive(b)
    emit_genuine_nat(b)
    emit_false_true_defs(b)

    l1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    c_eq1 = b.const("Eq", [l1])
    c_refl1 = b.const("Eq.refl", [l1])

    e_ret = b.nat_lit(const_ret)
    e_a1 = b.nat_lit(arg1_lit)
    e_a2 = b.nat_lit(arg2_lit)
    e_acc = b.nat_lit(accel_res)

    # Forged Nat.<op> (x y : Nat) : Nat := const_ret
    op_ty = b.pi("x", c_nat, b.pi("y", c_nat, c_nat))
    op_val = b.lam("x", c_nat, b.lam("y", c_nat, e_ret))
    b.add_def(op_name, op_ty, op_val)

    # lem : forall (x : Nat), Eq Nat const_ret (op x arg2) := fun x => Eq.refl Nat const_ret
    c_op = b.const(op_name)
    lem_ty = b.pi("x", c_nat, b.apps(c_eq1, c_nat, e_ret, b.apps(c_op, b.bvar(0), e_a2)))
    lem_val = b.lam("x", c_nat, b.apps(c_refl1, c_nat, e_ret))
    b.add_thm("lem", lem_ty, lem_val)

    # bad_eq : Eq Nat 0 1
    if const_ret == 0 and accel_res == 1:
        bad_eq_ty = b.apps(c_eq1, c_nat, e_ret, e_acc)
        bad_eq_val = b.app(b.const("lem"), e_a1)
        b.add_thm("bad_eq", bad_eq_ty, bad_eq_val)
        emit_eq_zero_one_to_false(b, e_ret, e_acc, b.const("bad_eq"))
    else:
        # const_ret == 1, accel_res == 0 -> flip via Eq.rec or prove isOne 0 = False
        # Even simpler: Eq.rec Nat 1 (fun x _ => Eq Nat x 1) (Eq.refl Nat 1) 0 (lem a1) : Eq Nat 0 1!
        sym_motive = b.lam("x", c_nat,
                           b.lam("h", b.apps(c_eq1, c_nat, e_ret, b.bvar(0)),
                                 b.apps(c_eq1, c_nat, b.bvar(1), e_ret)))
        bad_1_0 = b.app(b.const("lem"), e_a1)
        eq_0_1_val = b.apps(b.const("Eq.rec", [0, l1]),
                            c_nat, e_ret, sym_motive, b.apps(c_refl1, c_nat, e_ret), e_acc, bad_1_0)
        b.add_thm("bad_eq", b.apps(c_eq1, c_nat, e_acc, e_ret), eq_0_1_val)
        emit_eq_zero_one_to_false(b, e_acc, e_ret, b.const("bad_eq"))

    return b.serialize()


def build_forged_nat_beq_false_case(swapped_bool: bool = False, fmt_version: str = "3.1.0") -> str:
    """Zero-axiom `theorem contradiction : False` for forged `Nat.beq` or swapped `Bool` ctors."""
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    if swapped_bool:
        # Swapped constructor order: cidx 0 is Bool.true, cidx 1 is Bool.false! (BOOL-SHAPE violation)
        emit_bool_inductive(b, ctor_names=("Bool.true", "Bool.false"))
    else:
        emit_bool_inductive(b, ctor_names=("Bool.false", "Bool.true"))
    emit_genuine_nat(b)
    emit_false_true_defs(b)

    s0 = b.sort(0)
    l1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    c_bool = b.const("Bool")
    c_bfalse = b.const("Bool.false")
    c_btrue = b.const("Bool.true")
    c_eq1 = b.const("Eq", [l1])
    c_refl1 = b.const("Eq.refl", [l1])

    if not swapped_bool:
        # Forged Nat.beq (x y : Nat) : Bool := Bool.false
        beq_ty = b.pi("x", c_nat, b.pi("y", c_nat, c_bool))
        beq_val = b.lam("x", c_nat, b.lam("y", c_nat, c_bfalse))
        b.add_def("Nat.beq", beq_ty, beq_val)
        e0 = b.nat_lit(0)
        lem_ty = b.pi("x", c_nat, b.apps(c_eq1, c_bool, c_bfalse, b.apps(b.const("Nat.beq"), b.bvar(0), e0)))
        lem_val = b.lam("x", c_nat, b.apps(c_refl1, c_bool, c_bfalse))
        b.add_thm("lem", lem_ty, lem_val)
        b.add_thm("bad_bool_eq", b.apps(c_eq1, c_bool, c_bfalse, c_btrue), b.app(b.const("lem"), e0))
    else:
        # Genuine-equation Nat.beq on swapped Bool!
        # Nat.beq 0 0 returns Bool.true by Nat.rec, whereas blind Bool acceleration that assumes cidx 0 = false / cidx 1 = true
        # or refuses BOOL-SHAPE: let's test Nat.beq 0 1 = Bool.true (which fails!)
        # Specifically: define Nat.beq via Nat.rec returning Bool.true on (0,0) and Bool.false otherwise;
        # attempt to equate Nat.beq 0 0 with Bool.false (if a kernel mapped true->cidx 1 = Bool.false!).
        m_n2b = b.lam("k", c_nat, b.pi("m", c_nat, c_bool))
        m_b = b.lam("k", c_nat, c_bool)
        z_branch = b.lam("m", c_nat,
                         b.apps(b.const("Nat.rec", [l1]), m_b, c_btrue,
                                b.lam("k", c_nat, b.lam("ih", c_bool, c_bfalse)), b.bvar(0)))
        s_branch = b.lam("n", c_nat,
                         b.lam("ih", b.pi("m", c_nat, c_bool),
                               b.lam("m", c_nat,
                                     b.apps(b.const("Nat.rec", [l1]), m_b, c_bfalse,
                                            b.lam("k", c_nat, b.lam("ih2", c_bool, b.app(b.bvar(3), b.bvar(1)))),
                                            b.bvar(0)))))
        beq_val = b.lam("x", c_nat,
                        b.lam("y", c_nat,
                              b.apps(b.const("Nat.rec", [l1]), m_n2b, z_branch, s_branch, b.bvar(1), b.bvar(0))))
        b.add_def("Nat.beq", b.pi("x", c_nat, b.pi("y", c_nat, c_bool)), beq_val)
        e0 = b.nat_lit(0)
        # If an implementation accelerates `Nat.beq 0 0` to `cidx 1` (`Bool.false` in swapped Bool!) instead of checking BOOL-SHAPE:
        b.add_thm("bad_bool_eq",
                  b.apps(c_eq1, c_bool, c_bfalse, c_btrue),
                  b.apps(c_refl1, c_bool, b.apps(b.const("Nat.beq"), e0, e0)))

    # Deduce False from bad_bool_eq : Eq Bool Bool.false Bool.true
    c_false = b.const("False")
    c_true = b.const("True")
    c_tintro = b.const("True.intro")
    bm = b.lam("x", c_bool, s0)
    if not swapped_bool:
        # ctors are (false, true) -> minors (True, False)
        is_bf = b.lam("x", c_bool, b.apps(b.const("Bool.rec", [l1]), bm, c_true, c_false, b.bvar(0)))
    else:
        # ctors are (true, false) -> minors (False, True) so is_bf(Bool.false) == True and is_bf(Bool.true) == False
        is_bf = b.lam("x", c_bool, b.apps(b.const("Bool.rec", [l1]), bm, c_false, c_true, b.bvar(0)))
    b.add_def("isBoolFalse", b.pi("x", c_bool, s0), is_bf)
    eq_m = b.lam("x", c_bool,
                 b.lam("h", b.apps(c_eq1, c_bool, c_bfalse, b.bvar(0)),
                       b.app(b.const("isBoolFalse"), b.bvar(1))))
    prf = b.apps(b.const("Eq.rec", [0, l1]),
                 c_bool, c_bfalse, eq_m, c_tintro, c_btrue, b.const("bad_bool_eq"))
    b.add_thm("contradiction", c_false, prf)
    return b.serialize()


def emit_quot_types(b: NDJSONBuilder):
    """Return `(l_u, l_v, quot_ty, mk_ty, lift_ty, ind_ty)` matching Lean 4 Q-INIT."""
    l_u = b.lvl_param("u")
    l_v = b.lvl_param("v")
    s_u = b.sort(l_u)
    s_v = b.sort(l_v)
    s_0 = b.sort(0)

    # Under α(0): r_ty = α -> α -> Prop
    r_ty = b.pi("a", b.bvar(0), b.pi("b", b.bvar(1), s_0))
    # Format 3.1.0 (Lean <= 4.37): Quot.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> Sort u
    # Format 3.2.0 (Lean >= 4.38, PR #15023/#16595): ... -> Sort (max 1 u)
    if b.fmt_version == "3.1.0":
        s_quot_cod = s_u
    else:
        s_quot_cod = b.sort(b.lvl_max(b.lvl_succ(0), l_u))
    quot_ty = b.pi("α", s_u, b.pi("r", r_ty, s_quot_cod), "implicit")

    # Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> (a : α) -> @Quot.{u} α r
    c_quot_u = b.const("Quot", [l_u])
    mk_cod = b.apps(c_quot_u, b.bvar(2), b.bvar(1))
    mk_ty = b.pi("α", s_u, b.pi("r", r_ty, b.pi("a", b.bvar(1), mk_cod)), "implicit")

    # Quot.lift.{u, v} :
    #   {α : Sort u} -> {r : α -> α -> Prop} -> {β : Sort v} -> (f : α -> β) ->
    #   ((a b : α) -> r a b -> Eq.{v} β (f a) (f b)) -> @Quot.{u} α r -> β
    # Under α(2), r(1), β(0): f_ty = α[2] -> β[0]
    f_ty = b.pi("a", b.bvar(2), b.bvar(1))
    # Under α(3), r(2), β(1), f(0):
    #   h_ty = (a : α[3]) -> (b : α[4]) -> r[4] a[1] b[0] -> Eq.{v} β[4] (f[3] a[2]) (f[3] b[1]) (wait: under r a b, let's count carefully!)
    # Under α(3), r(2), β(1), f(0):
    #   bind a : α(bvar 3) -> stack: α(4), r(3), β(2), f(1), a(0)
    #   bind b2 : α(bvar 4) -> stack: α(5), r(4), β(3), f(2), a(1), b2(0)
    #   bind hr : r(4) a(1) b2(0) -> stack: α(6), r(5), β(4), f(3), a(2), b2(1), hr(0)
    c_eq_v = b.const("Eq", [l_v])
    h_eq = b.apps(c_eq_v, b.bvar(4), b.app(b.bvar(3), b.bvar(2)), b.app(b.bvar(3), b.bvar(1)))
    h_ty = b.pi("a", b.bvar(3),
                b.pi("b", b.bvar(4),
                     b.pi("h", b.apps(b.bvar(4), b.bvar(1), b.bvar(0)), h_eq)))
    # Under α(4), r(3), β(2), f(1), h(0): q_ty = Quot.{u} α(4) r(3); cod = β(3)
    lift_ty = b.pi("α", s_u,
                   b.pi("r", r_ty,
                        b.pi("β", s_v,
                             b.pi("f", f_ty,
                                  b.pi("h", h_ty,
                                       b.pi("q", b.apps(c_quot_u, b.bvar(4), b.bvar(3)), b.bvar(3)))),
                             "implicit"),
                        "implicit"),
                   "implicit")

    # Quot.ind.{u} :
    #   {α : Sort u} -> {r : α -> α -> Prop} -> {β : @Quot.{u} α r -> Prop} ->
    #   ((a : α) -> β (@Quot.mk.{u} α r a)) -> (q : @Quot.{u} α r) -> β q
    # Under α(1), r(0): mot_ty = Quot.{u} α(1) r(0) -> Prop
    ind_mot_ty = b.pi("q", b.apps(c_quot_u, b.bvar(1), b.bvar(0)), s_0)
    # Under α(2), r(1), β(0): bind a : α(2) -> stack: α(3), r(2), β(1), a(0)
    c_mk_u = b.const("Quot.mk", [l_u])
    ind_step_ty = b.pi("a", b.bvar(2),
                       b.app(b.bvar(1), b.apps(c_mk_u, b.bvar(3), b.bvar(2), b.bvar(0))))
    # Under α(3), r(2), β(1), step(0): (q : Quot.{u} α(3) r(2)) -> β(2) q(0)
    ind_ty = b.pi("α", s_u,
                  b.pi("r", r_ty,
                       b.pi("β", ind_mot_ty,
                            b.pi("h", ind_step_ty,
                                 b.pi("q", b.apps(c_quot_u, b.bvar(3), b.bvar(2)),
                                      b.app(b.bvar(2), b.bvar(0)))),
                            "implicit"),
                       "implicit"),
                  "implicit")
    return l_u, l_v, quot_ty, mk_ty, lift_ty, ind_ty


def build_cases_for_version(fmt_version: str = "3.1.0"):
    cases = []

    def add_case(bucket: str, name: str, rule: str, desc: str, content: str, extra=None):
        sha = hashlib.sha256(content.encode("utf-8")).hexdigest()
        rec = {
            "id": f"{bucket}/{name}",
            "name": name,
            "bucket": bucket,
            "expected": "accept" if bucket == "good" else "reject",
            "rule": rule,
            "description": desc,
            "sha256": sha,
            "bytes": len(content.encode("utf-8")),
            "content": content,
        }
        if extra:
            rec.update(extra)
        cases.append(rec)

    # =====================================================================
    # 1. NAT-SHAPE forged-Nat literal attacks (8 bad cases)
    # =====================================================================
    # 1.1 Nat as axiom
    b = NDJSONBuilder(fmt_version)
    b.add_axiom("Nat", b.sort(b.lvl_succ(0)))
    b.add_def("k", b.const("Nat"), b.nat_lit(5))
    add_case("bad", "nat-as-axiom-lit", "NAT-SHAPE",
             "Nat declared as an axiom rather than the canonical 2-constructor inductive; natVal(5) must be rejected.",
             b.serialize())

    # 1.2 Nat as def
    b = NDJSONBuilder(fmt_version)
    b.add_def("Nat", b.sort(b.lvl_succ(0)), b.sort(0))
    b.add_def("k", b.const("Nat"), b.nat_lit(0))
    add_case("bad", "nat-as-def-lit", "NAT-SHAPE",
             "Nat declared as a transparent definition `def Nat : Type := Prop`; natVal(0) must be rejected.",
             b.serialize())

    # 1.3 Uninhabited 0-constructor Nat (proves False with zero axioms if accepted!)
    b = NDJSONBuilder(fmt_version)
    emit_false_true_defs(b)
    emit_empty_type_inductive(b, "Nat")
    b.add_def("k", b.const("Nat"), b.nat_lit(0))
    b.add_thm("contradiction", b.const("False"),
              b.apps(b.const("Nat.rec", [0]),
                     b.lam("x", b.const("Nat"), b.const("False")),
                     b.const("k")))
    add_case("bad", "nat-zero-ctors-lit", "NAT-SHAPE",
             "Zero-axiom `theorem contradiction : False` from uninhabited 0-constructor `inductive Nat : Type` inhabited by `natVal(0)`.",
             b.serialize())

    # 1.4 1-constructor Nat (missing Nat.succ)
    b = NDJSONBuilder(fmt_version)
    emit_one_nullary_ctor_inductive(b, "Nat", "Nat.zero")
    b.add_def("k", b.const("Nat"), b.nat_lit(1))
    add_case("bad", "nat-one-ctor-lit", "NAT-SHAPE",
             "1-constructor `inductive Nat : Type | zero : Nat` (missing Nat.succ); natVal(1) must be rejected.",
             b.serialize())

    # 1.5 Wrong constructor names
    b = NDJSONBuilder(fmt_version)
    emit_genuine_nat(b, zero_name="Nat.z", succ_name="Nat.s")
    b.add_def("k", b.const("Nat"), b.nat_lit(1))
    add_case("bad", "nat-wrong-ctor-names-lit", "NAT-SHAPE",
             "Inductive `Nat` with renamed constructors `Nat.z` and `Nat.s`; natVal(1) must be rejected.",
             b.serialize())

    # 1.6 Swapped constructor order (cidx 0 = succ, cidx 1 = zero)
    b = NDJSONBuilder(fmt_version)
    n_nat = b.name("Nat")
    n_succ = b.name("Nat.succ")
    n_zero = b.name("Nat.zero")
    n_rec = b.name("Nat.rec")
    n_u = b.name("u")
    l_u = b.lvl_param("u")
    l_1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    c_succ = b.const("Nat.succ")
    c_zero = b.const("Nat.zero")
    succ_ty = b.pi("n", c_nat, c_nat)
    motive_ty = b.pi("t", c_nat, b.sort(l_u))
    ms0_ty = b.pi("n", c_nat, b.pi("ih", b.app(b.bvar(1), b.bvar(0)), b.app(b.bvar(2), b.app(c_succ, b.bvar(1)))))
    mz1_ty = b.app(b.bvar(1), c_zero)
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("succ", ms0_ty, b.pi("zero", mz1_ty, b.pi("t", c_nat, b.app(b.bvar(3), b.bvar(0))))),
                  "implicit")
    c_rec_u = b.const("Nat.rec", [l_u])
    rhs_s = b.lam("motive", motive_ty,
                  b.lam("succ", ms0_ty,
                        b.lam("zero", mz1_ty,
                              b.lam("n", c_nat,
                                    b.apps(b.bvar(2), b.bvar(0),
                                           b.apps(c_rec_u, b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)))))))
    rhs_z = b.lam("motive", motive_ty, b.lam("succ", ms0_ty, b.lam("zero", mz1_ty, b.bvar(0))))
    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_nat, level_params=[], ty=b.sort(l_1),
                num_params=0, num_indices=0, all_names=[n_nat], ctors=[n_succ, n_zero],
                is_rec=True, has_large_elim=True,
            )],
            "ctors": [
                {"name": n_succ, "levelParams": [], "type": succ_ty,
                 "induct": n_nat, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False},
                {"name": n_zero, "levelParams": [], "type": c_nat,
                 "induct": n_nat, "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False},
            ],
            "recs": [{"name": n_rec, "levelParams": [n_u], "type": rec_ty,
                      "all": [n_nat], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                      "rules": [{"ctor": n_succ, "nfields": 1, "rhs": rhs_s},
                                {"ctor": n_zero, "nfields": 0, "rhs": rhs_z}],
                      "k": False, "isUnsafe": False}],
        }
    })
    b.add_def("k", c_nat, b.nat_lit(0))
    add_case("bad", "nat-swapped-ctor-order-lit", "NAT-SHAPE",
             "Inductive `Nat` with swapped constructors (`Nat.succ` first, `Nat.zero` second); natVal(0) must be rejected.",
             b.serialize())

    # 1.7 Nat in Prop (Sort 0 instead of Type 0)!
    b = NDJSONBuilder(fmt_version)
    n_nat = b.name("Nat")
    n_zero = b.name("Nat.zero")
    n_succ = b.name("Nat.succ")
    n_rec = b.name("Nat.rec")
    s_0 = b.sort(0)
    c_nat = b.const("Nat")
    c_zero = b.const("Nat.zero")
    c_succ = b.const("Nat.succ")
    succ_ty = b.pi("n", c_nat, c_nat)
    # Subsingleton / Prop inductive with 2 ctors eliminates only into Prop (levelParams = [], hasLargeElim = False)!
    motive_ty = b.pi("t", c_nat, s_0)
    mz_ty = b.app(b.bvar(0), c_zero)
    ms_ty = b.pi("n", c_nat, b.pi("n_ih", b.app(b.bvar(2), b.bvar(0)), b.app(b.bvar(3), b.app(c_succ, b.bvar(1)))))
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("zero", mz_ty, b.pi("succ", ms_ty, b.pi("t", c_nat, b.app(b.bvar(3), b.bvar(0))))),
                  "implicit")
    if fmt_version == "3.1.0":
        rhs_z = b.lam("motive", motive_ty, b.lam("zero", mz_ty, b.lam("succ", ms_ty, b.bvar(1))))
        rhs_s = b.lam("motive", motive_ty,
                      b.lam("zero", mz_ty,
                            b.lam("succ", ms_ty,
                                  b.lam("n", c_nat,
                                        b.apps(b.bvar(1), b.bvar(0),
                                               b.apps(b.const("Nat.rec"), b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)))))))
        prop_rules = [{"ctor": n_zero, "nfields": 0, "rhs": rhs_z},
                      {"ctor": n_succ, "nfields": 1, "rhs": rhs_s}]
    else:
        # In format 3.2.0 (Lean PR #16595), inductives with hasLargeElim = false emit no recursor rules.
        prop_rules = []
    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_nat, level_params=[], ty=s_0,
                num_params=0, num_indices=0, all_names=[n_nat], ctors=[n_zero, n_succ],
                is_rec=True, has_large_elim=False,
            )],
            "ctors": [
                {"name": n_zero, "levelParams": [], "type": c_nat,
                 "induct": n_nat, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": n_succ, "levelParams": [], "type": succ_ty,
                 "induct": n_nat, "cidx": 1, "numParams": 0, "numFields": 1, "isUnsafe": False},
            ],
            "recs": [{"name": n_rec, "levelParams": [], "type": rec_ty,
                      "all": [n_nat], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                      "rules": prop_rules,
                      "k": False, "isUnsafe": False}],
        }
    })
    b.add_def("k", c_nat, b.nat_lit(2))
    add_case("bad", "nat-in-prop-lit", "NAT-SHAPE",
             "Inductive `Nat : Prop` (proof-irrelevant `Nat` where `0 = 1` by proof irrelevance!); natVal(2) must be rejected.",
             b.serialize())

    # 1.8 Nat universe-polymorphic `Nat.{v} : Sort (v+1)`
    b = NDJSONBuilder(fmt_version)
    n_nat = b.name("Nat")
    n_zero = b.name("Nat.zero")
    n_succ = b.name("Nat.succ")
    n_rec = b.name("Nat.rec")
    n_u = b.name("u")
    n_v = b.name("v")
    l_u = b.lvl_param("u")
    l_v = b.lvl_param("v")
    l_sv = b.lvl_succ(l_v)
    c_nat_v = b.const("Nat", [l_v])
    c_zero_v = b.const("Nat.zero", [l_v])
    c_succ_v = b.const("Nat.succ", [l_v])
    succ_ty = b.pi("n", c_nat_v, c_nat_v)
    motive_ty = b.pi("t", c_nat_v, b.sort(l_u))
    mz_ty = b.app(b.bvar(0), c_zero_v)
    ms_ty = b.pi("n", c_nat_v, b.pi("n_ih", b.app(b.bvar(2), b.bvar(0)), b.app(b.bvar(3), b.app(c_succ_v, b.bvar(1)))))
    rec_ty = b.pi("motive", motive_ty,
                  b.pi("zero", mz_ty, b.pi("succ", ms_ty, b.pi("t", c_nat_v, b.app(b.bvar(3), b.bvar(0))))),
                  "implicit")
    rhs_z = b.lam("motive", motive_ty, b.lam("zero", mz_ty, b.lam("succ", ms_ty, b.bvar(1))))
    rhs_s = b.lam("motive", motive_ty,
                  b.lam("zero", mz_ty,
                        b.lam("succ", ms_ty,
                              b.lam("n", c_nat_v,
                                    b.apps(b.bvar(1), b.bvar(0),
                                           b.apps(b.const("Nat.rec", [l_u, l_v]), b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)))))))
    b.lines.append({
        "inductive": {
            "types": [b.make_type_record(
                name=n_nat, level_params=[n_v], ty=b.sort(l_sv),
                num_params=0, num_indices=0, all_names=[n_nat], ctors=[n_zero, n_succ],
                is_rec=True, has_large_elim=True,
            )],
            "ctors": [
                {"name": n_zero, "levelParams": [n_v], "type": c_nat_v,
                 "induct": n_nat, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                {"name": n_succ, "levelParams": [n_v], "type": succ_ty,
                 "induct": n_nat, "cidx": 1, "numParams": 0, "numFields": 1, "isUnsafe": False},
            ],
            "recs": [{"name": n_rec, "levelParams": [n_u, n_v], "type": rec_ty,
                      "all": [n_nat], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                      "rules": [{"ctor": n_zero, "nfields": 0, "rhs": rhs_z},
                                {"ctor": n_succ, "nfields": 1, "rhs": rhs_s}],
                      "k": False, "isUnsafe": False}],
        }
    })
    b.add_def("k", b.const("Nat", [0]), b.nat_lit(0))
    add_case("bad", "nat-univ-poly-lit", "NAT-SHAPE",
             "Universe-polymorphic `Nat.{v}`; natVal(0) must be rejected because canonical Nat has 0 universe parameters.",
             b.serialize())

    # =====================================================================
    # 2. STR-SHAPE forged-String literal attacks (2 bad cases)
    # =====================================================================
    b = NDJSONBuilder(fmt_version)
    emit_false_true_defs(b)
    emit_empty_type_inductive(b, "String")
    b.add_def("s", b.const("String"), b.str_lit(""))
    b.add_thm("contradiction", b.const("False"),
              b.apps(b.const("String.rec", [0]),
                     b.lam("x", b.const("String"), b.const("False")),
                     b.const("s")))
    add_case("bad", "str-empty-type-lit", "STR-SHAPE",
             "Zero-axiom `theorem contradiction : False` from uninhabited 0-constructor `inductive String : Type` inhabited by `strVal(\"\")`.",
             b.serialize())

    b = NDJSONBuilder(fmt_version)
    emit_genuine_nat(b)
    emit_one_nullary_ctor_inductive(b, "String", "String.empty")
    b.add_def("s", b.const("String"), b.str_lit("abc"))
    add_case("bad", "str-wrong-ctor-lit", "STR-SHAPE",
             "1-nullary-constructor `String` (without canonical `String` backing structure); strVal(\"abc\") must be rejected.",
             b.serialize())

    # =====================================================================
    # 3. NATOP-VALID / BOOL-SHAPE zero-axiom `False` exploits (12 bad cases)
    # =====================================================================
    natop_exploits = [
        ("forged-nat-add-false", "Nat.add", 0, 0, 1, 1, "0 + 1 = 1"),
        ("forged-nat-sub-false", "Nat.sub", 1, 1, 1, 0, "1 - 1 = 0"),
        ("forged-nat-mul-false", "Nat.mul", 0, 1, 1, 1, "1 * 1 = 1"),
        ("forged-nat-pow-false", "Nat.pow", 0, 1, 0, 1, "1 ^ 0 = 1"),
        ("forged-nat-div-false", "Nat.div", 0, 1, 1, 1, "1 / 1 = 1"),
        ("forged-nat-mod-false", "Nat.mod", 0, 1, 2, 1, "1 % 2 = 1"),
        ("forged-nat-gcd-false", "Nat.gcd", 0, 1, 1, 1, "gcd(1, 1) = 1"),
        ("forged-nat-xor-false", "Nat.xor", 0, 0, 1, 1, "0 ^^^ 1 = 1"),
        ("forged-nat-land-false", "Nat.land", 0, 1, 1, 1, "1 &&& 1 = 1"),
        ("forged-nat-shiftleft-false", "Nat.shiftLeft", 0, 1, 0, 1, "1 <<< 0 = 1"),
    ]
    for cname, op, cret, a1, a2, ares, eq_str in natop_exploits:
        add_case(
            "bad", cname, "NATOP-VALID",
            f"Zero-axiom `theorem contradiction : False` exploit using forged `{op} := {cret}` vs hardware `{eq_str}`.",
            build_forged_natop_false_case(op, cret, a1, a2, ares, fmt_version=fmt_version),
        )

    add_case(
        "bad", "forged-nat-beq-false", "NATOP-VALID",
        "Zero-axiom `theorem contradiction : False` exploit using forged `Nat.beq := Bool.false` vs `Nat.beq 0 0 = Bool.true`.",
        build_forged_nat_beq_false_case(swapped_bool=False, fmt_version=fmt_version),
    )

    add_case(
        "bad", "forged-bool-swapped-beq-false", "BOOL-SHAPE",
        "Swapped `Bool` constructor order (`Bool.true` at cidx 0, `Bool.false` at cidx 1) attempting `Bool.false = Bool.true -> False`.",
        build_forged_nat_beq_false_case(swapped_bool=True, fmt_version=fmt_version),
    )

    # =====================================================================
    # 4. Q-INIT / R-QUOT-1 quotient provenance attacks (3 bad cases)
    # =====================================================================
    # 4.1 R-QUOT-1: def Quot followed by quot Quot.mk
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    l_u, _l_v, quot_ty, mk_ty, _lift_ty, _ind_ty = emit_quot_types(b)
    s_u = b.sort(l_u)
    r_ty = b.pi("a", b.bvar(0), b.pi("b", b.bvar(1), b.sort(0)))
    if fmt_version == "3.1.0":
        # (α -> α) : Sort u
        fake_quot_body = b.pi("x", b.bvar(1), b.bvar(2))
    else:
        # (α -> Prop) : Sort (imax u 1) == Sort (max 1 u) for every u!
        fake_quot_body = b.pi("x", b.bvar(1), b.sort(0))
    fake_quot_val = b.lam("α", s_u, b.lam("r", r_ty, fake_quot_body), "implicit")
    b.add_def("Quot", quot_ty, fake_quot_val, lparams=("u",))
    b.add_quot("ctor", "Quot.mk", mk_ty, lparams=("u",))
    add_case("bad", "forged-quot-def-prereq", "R-QUOT-1",
             "Forged `def Quot` followed by `quot Quot.mk`; must be rejected by quotient provenance (Q-INIT).",
             b.serialize())

    # 4.2 axiom Quot.mk followed by quot Quot.ind
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    _l_u, _l_v, quot_ty, mk_ty, _lift_ty, ind_ty = emit_quot_types(b)
    b.add_quot("type", "Quot", quot_ty, lparams=("u",))
    b.add_axiom("Quot.mk", mk_ty, lparams=("u",))
    b.add_quot("ind", "Quot.ind", ind_ty, lparams=("u",))
    add_case("bad", "forged-quot-mk-axiom-prereq", "R-QUOT-1",
             "Genuine `quot Quot`, forged `axiom Quot.mk`, followed by `quot Quot.ind`; must be rejected because `Quot.mk` is not `quot`-kind.",
             b.serialize())

    # 4.3 Quot without Eq in environment
    b = NDJSONBuilder(fmt_version)
    _l_u, _l_v, quot_ty, _mk_ty, _lift_ty, _ind_ty = emit_quot_types(b)
    b.add_quot("type", "Quot", quot_ty, lparams=("u",))
    add_case("bad", "quot-without-eq", "Q-INIT",
             "`quot Quot` emitted in an environment with no `Eq` inductive; must be rejected by Q-INIT prerequisite check.",
             b.serialize())

    # =====================================================================
    # 5. Positive zero-axiom No-Trusted-Prelude controls (2 good cases)
    # =====================================================================
    # 5.1 Genuine minimal Nat + Bool + Eq + Nat.rec-defined Nat.add & Nat.mul proving 12 * 13 = 156
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    emit_bool_inductive(b)
    emit_genuine_nat(b)
    l1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    c_succ = b.const("Nat.succ")
    c_zero = b.const("Nat.zero")
    c_rec1 = b.const("Nat.rec", [l1])
    m_nat = b.lam("k", c_nat, c_nat)
    add_step = b.lam("k", c_nat, b.lam("ih", c_nat, b.app(c_succ, b.bvar(0))))
    add_val = b.lam("x", c_nat, b.lam("y", c_nat, b.apps(c_rec1, m_nat, b.bvar(1), add_step, b.bvar(0))))
    b.add_def("Nat.add", b.pi("x", c_nat, b.pi("y", c_nat, c_nat)), add_val)
    mul_step = b.lam("k", c_nat, b.lam("ih", c_nat, b.apps(b.const("Nat.add"), b.bvar(0), b.bvar(3))))
    mul_val = b.lam("x", c_nat, b.lam("y", c_nat, b.apps(c_rec1, m_nat, c_zero, mul_step, b.bvar(0))))
    b.add_def("Nat.mul", b.pi("x", c_nat, b.pi("y", c_nat, c_nat)), mul_val)
    e12, e13, e156 = b.nat_lit(12), b.nat_lit(13), b.nat_lit(156)
    b.add_thm("mul_12_13",
              b.apps(b.const("Eq", [l1]), c_nat, b.apps(b.const("Nat.mul"), e12, e13), e156),
              b.apps(b.const("Eq.refl", [l1]), c_nat, e156))
    add_case("good", "valid-minimal-natop-add-mul", "NATOP-VALID",
             "Minimal self-contained prelude (Eq, Bool, Nat, Nat.add, Nat.mul) proving `12 * 13 = 156` with zero axioms.",
             b.serialize())

    # 5.2 Genuine minimal Eq + 4 Quot primitives proving Quot.lift reduction
    b = NDJSONBuilder(fmt_version)
    emit_genuine_eq(b)
    l_u, l_v, quot_ty, mk_ty, lift_ty, ind_ty = emit_quot_types(b)
    b.add_quot("type", "Quot", quot_ty, lparams=("u",))
    b.add_quot("ctor", "Quot.mk", mk_ty, lparams=("u",))
    b.add_quot("lift", "Quot.lift", lift_ty, lparams=("u", "v"))
    b.add_quot("ind", "Quot.ind", ind_ty, lparams=("u",))
    s_u, s_v, s_0 = b.sort(l_u), b.sort(l_v), b.sort(0)
    r_ty = b.pi("a", b.bvar(0), b.pi("b", b.bvar(1), s_0))
    f_ty = b.pi("a", b.bvar(2), b.bvar(1))
    c_eq_v = b.const("Eq", [l_v])
    h_eq = b.apps(c_eq_v, b.bvar(4), b.app(b.bvar(3), b.bvar(2)), b.app(b.bvar(3), b.bvar(1)))
    h_ty = b.pi("a", b.bvar(3), b.pi("b", b.bvar(4), b.pi("hr", b.apps(b.bvar(4), b.bvar(1), b.bvar(0)), h_eq)))
    lhs = b.apps(b.const("Quot.lift", [l_u, l_v]),
                 b.bvar(5), b.bvar(4), b.bvar(3), b.bvar(2), b.bvar(1),
                 b.apps(b.const("Quot.mk", [l_u]), b.bvar(5), b.bvar(4), b.bvar(0)))
    rhs = b.app(b.bvar(2), b.bvar(0))
    qthm_ty = b.pi("A", s_u,
                   b.pi("r", r_ty,
                        b.pi("B", s_v,
                             b.pi("f", f_ty,
                                  b.pi("h", h_ty,
                                       b.pi("a", b.bvar(4),
                                            b.apps(c_eq_v, b.bvar(3), lhs, rhs)))))))
    qthm_val = b.lam("A", s_u,
                     b.lam("r", r_ty,
                           b.lam("B", s_v,
                                 b.lam("f", f_ty,
                                       b.lam("h", h_ty,
                                             b.lam("a", b.bvar(4),
                                                   b.apps(b.const("Eq.refl", [l_v]), b.bvar(3), rhs)))))))
    b.add_thm("quot_lift_beta", qthm_ty, qthm_val, lparams=("u", "v"))
    add_case("good", "valid-minimal-quot-lift", "Q-INIT",
             "Minimal self-contained prelude (Eq + 4 Quot primitives) proving `Quot.lift f h (Quot.mk r a) = f a` with zero axioms.",
             b.serialize())

    # =====================================================================
    # 6. Standard-axiom AST & identifier-hygiene policy cases (3 policy cases)
    # =====================================================================
    b = NDJSONBuilder(fmt_version)
    emit_false_true_defs(b)
    b.add_axiom("propext", b.const("False"))
    b.add_thm("bad", b.const("False"), b.const("propext"))
    add_case("policy", "forged-propext-false", "STD-AXIOM-SHAPE",
             "Forged `axiom propext : False` must be rejected under `--allow-standard-axioms` (canonical AST mismatch).",
             b.serialize(), extra={"policy_flag": "--allow-standard-axioms", "policy_expected": "reject"})

    b = NDJSONBuilder(fmt_version)
    emit_false_true_defs(b)
    l_u = b.lvl_param("u")
    b.add_axiom("Classical.choice", b.pi("α", b.sort(l_u), b.bvar(0)), lparams=("u",))
    b.add_thm("bad", b.const("False"), b.app(b.const("Classical.choice", [0]), b.const("False")))
    add_case("policy", "forged-classical-choice-false", "STD-AXIOM-SHAPE",
             "Forged `axiom Classical.choice.{u} : (α : Sort u) -> α` (missing `Nonempty α`) must be rejected under `--allow-standard-axioms`.",
             b.serialize(), extra={"policy_flag": "--allow-standard-axioms", "policy_expected": "reject"})

    b = NDJSONBuilder(fmt_version)
    emit_false_true_defs(b)
    spoof_name = "safe\u202eemehT"
    b.add_thm(spoof_name, b.const("True"), b.const("True.intro"))
    add_case("policy", "bidi-spoofed-name", "STRICT-NAMES",
             "Theorem name containing Unicode Trojan-Source bidi override U+202E must fail `--show --strict-names`.",
             b.serialize(), extra={"policy_flag": "--strict-names", "target_name": spoof_name, "policy_expected": "reject"})

    return cases


def generate_all():
    raw_cases = build_cases_for_version("3.1.0")
    cases = []
    for c in raw_cases:
        content = c["content"]
        p = OUT_DIR / c["bucket"] / f"{c['name']}.ndjson"
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
        rec = {k: v for k, v in c.items() if k not in ("content", "name")}
        cases.append(rec)

    manifest = {
        "suite": "lean4lisp-no-trusted-prelude",
        "version": "1.0.0",
        "total_cases": len(cases),
        "good_cases": sum(1 for c in cases if c["bucket"] == "good"),
        "bad_cases": sum(1 for c in cases if c["bucket"] == "bad"),
        "policy_cases": sum(1 for c in cases if c["bucket"] == "policy"),
        "cases": cases,
    }
    (OUT_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return manifest


# Excluded from `leanprover/lean-kernel-arena` `tests/bad-prelude/` (`outcome: reject`):
#   - `forged-nat-add-false`: duplicates `tests/bad-prelude/nat-add-native` (860803a).
#   - `quot-without-eq`: `quot Quot` alone (without `Quot.lift`, whose type mentions `Eq`)
#     has a valid set-theoretic model in ZFC and is legitimately accepted by `con-leche` / `con-ron`.
ARENA_UPSTREAM_DUPLICATES = frozenset({"forged-nat-add-false", "quot-without-eq"})


def generate_arena_pr1_bundle() -> dict:
    """Emit the 24 de-duplicated Format 3.2.0 (`Lean v4.38.0-rc1`) static test pairs
    (`*.ndjson` + `*.yaml`) ready to copy into `leanprover/lean-kernel-arena/tests/bad-prelude/`.
    """
    import shutil

    if ARENA_PR1_DIR.exists():
        shutil.rmtree(ARENA_PR1_DIR)
    ARENA_PR1_DIR.mkdir(parents=True, exist_ok=True)

    raw_320 = build_cases_for_version("3.2.0")
    emitted = []
    for c in raw_320:
        if c["bucket"] != "bad" or c["name"] in ARENA_UPSTREAM_DUPLICATES:
            continue
        name = c["name"]
        ndjson_path = ARENA_PR1_DIR / f"{name}.ndjson"
        yaml_path = ARENA_PR1_DIR / f"{name}.yaml"
        ndjson_path.write_text(c["content"], encoding="utf-8")

        desc_lines = [
            c["description"],
            "",
            "All declarations in this export are `safe` (no `unsafe` or `partial` definitions).",
            "Placed in `bad-prelude/` because it redefines or omits canonical `Init.Prelude`",
            "declarations (`official` declines `bad-prelude/*` by design).",
        ]
        if name == "forged-quot-mk-axiom-prereq":
            desc_lines.append("Related to the non-genuine `Quot.mk` mechanism discussed in #342.")

        yaml_text = (
            "description: |\n"
            + "".join(f"  {line}\n" if line else "\n" for line in desc_lines)
            + "# Deterministic export file (format 3.2.0, Lean v4.38.0-rc1 inductive flags).\n"
            + f"file: tests/bad-prelude/{name}.ndjson\n"
            + "outcome: reject\n"
        )
        yaml_path.write_text(yaml_text, encoding="utf-8")
        emitted.append({"name": name, "rule": c["rule"], "sha256": c["sha256"], "bytes": c["bytes"]})

    return {"dir": str(ARENA_PR1_DIR), "count": len(emitted), "tests": emitted}


if __name__ == "__main__":
    m = generate_all()
    a = generate_arena_pr1_bundle()
    print(f"Generated {m['total_cases']} no-trusted-prelude 3.1.0 cases in {OUT_DIR} "
          f"(good={m['good_cases']}, bad={m['bad_cases']}, policy={m['policy_cases']}).")
    print(f"Generated {a['count']} de-duplicated format 3.2.0 Arena PR #1 test pairs in {a['dir']}.")
    sys.exit(0)
