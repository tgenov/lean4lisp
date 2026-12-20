#!/usr/bin/env -S python3 -I
"""census.py -- Certified Foundational Census via compiled KC kernel variants (OP-7).

1. Compiles baseline `build/kc-native` (if needed) and all 6 parametric kernel
   variants emitted by `scripts/build-variants.lisp` into native C11 binaries
   `build/kc-variant-<name>` using `scripts/kc-compile-c.lisp` + `cc -O3`.
2. Runs positive and negative foundational control checks proving that:
   - Every compiled variant accepts pure Martin-Lof polymorphic terms
     (`test/data/export/poly-id.ndjson`).
   - Each compiled variant rejects (or hits unary fuel limit on) its dedicated
     rule fixture while `build/kc-native` accepts all 6 fixtures.
3. Sweeps available corpora (`init-prelude`, `O_LVL_2`, `Init`) across baseline
   (including certified per-declaration axiom-strata breakdown) and all 6
   foundational rule variants, writing `build/census-report.json`.
"""
import argparse
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import importlib.util  # noqa: E402

VARIANTS = [
    ("no-proof-irrel", "C-PROOF-IRREL (SPEC §6.4)", "Definitional proof irrelevance in Prop"),
    ("no-eta", "C-ETA (SPEC §6.3)", "Function eta conversion (fun x => f x == f)"),
    ("no-k-iota", "I-K (SPEC §7.7)", "K-like singleton Prop elimination into Type/Prop"),
    ("no-struct-eta", "C-ETA-STRUCT / R-IOTA-ETA", "Structure eta conversion and recursor major expansion"),
    ("no-unit-eta", "C-UNIT (SPEC §6.3)", "Zero-field structure definitional uniqueness"),
    ("no-natop", "R-NATOP (SPEC §5.3)", "Hardware Bignum Nat.* reduction vs pure unary Nat.rec"),
]


def load_ntp_builder():
    spec = importlib.util.spec_from_file_location("gen_ntp", str(ROOT / "scripts" / "gen-no-trusted-prelude.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


import re


def decode_vkey(vkey: str) -> str:
    if not vkey or vkey in ("?", "A"):
        return vkey
    segs = []
    for m in re.finditer(r"\(([^)]*)\)|\[([^\]]*)\]", vkey):
        if m.group(1) is not None:
            body = m.group(1)
            if not body:
                segs.append("")
            else:
                segs.append("".join(chr(int(x)) for x in body.split("_") if x))
        else:
            num = m.group(2)
            segs.append(str(int(num, 16)) if num.startswith(("0x", "-0x")) else num)
    return ".".join(segs) if segs else vkey


def compile_one_variant(vname: str) -> str:
    env_dir = os.environ.get("L4L_VARIANT_DIR")
    for cand in [
        pathlib.Path(env_dir) / f"kc-variant-{vname}" if env_dir else None,
        ROOT / "bin" / f"kc-variant-{vname}",
    ]:
        if cand is not None and cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)

    kc_file = ROOT / "build" / "variants" / f"{vname}.kc"
    gen_c = ROOT / "build" / "variants" / f"{vname}-gen.c"
    out_bin = ROOT / "build" / f"kc-variant-{vname}"
    if out_bin.is_file() and os.access(out_bin, os.X_OK) and not kc_file.is_file():
        return str(out_bin)
    if not kc_file.is_file():
        subprocess.run(["sbcl", "--dynamic-space-size", "4096", "--script",
                        str(ROOT / "scripts" / "build-variants.lisp")],
                       cwd=ROOT, check=True)
    if not kc_file.is_file():
        raise RuntimeError(f"missing variant KC source {kc_file}")
    if out_bin.is_file() and out_bin.stat().st_mtime >= kc_file.stat().st_mtime:
        return str(out_bin)

    sbcl_cmd = ["sbcl", "--dynamic-space-size", "4096", "--script",
                str(ROOT / "scripts" / "kc-compile-c.lisp"),
                str(gen_c), str(kc_file)]
    p1 = subprocess.run(sbcl_cmd, cwd=ROOT, capture_output=True, text=True)
    if p1.returncode != 0:
        raise RuntimeError(f"kc-compile-c failed for {vname}:\n{p1.stdout}\n{p1.stderr}")

    cc = os.environ.get("CC", "cc")
    rel_gen = f"build/variants/{vname}-gen.c"
    cc_cmd = [cc, "-std=c11", "-O3", "-pthread", "-Wall", "-Wextra", "-I.",
              "-D_POSIX_C_SOURCE=200809L", f'-DKC_NATIVE_GENERATED="{rel_gen}"',
              str(ROOT / "kc" / "ref" / "interp.c"), "-o", str(out_bin)]
    p2 = subprocess.run(cc_cmd, cwd=ROOT, capture_output=True, text=True)
    if p2.returncode != 0:
        raise RuntimeError(f"cc failed for {vname}:\n{p2.stdout}\n{p2.stderr}")
    return str(out_bin)


def ensure_kc_native() -> str:
    for cand in [
        pathlib.Path(os.environ["L4L_KC_C_NATIVE"]) if os.environ.get("L4L_KC_C_NATIVE") else None,
        ROOT / "build" / "kc-native",
        ROOT / "bin" / "kc-native",
    ]:
        if cand is not None and cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    out_bin = ROOT / "build" / "kc-native"
    subprocess.run(["make", "kc-native"], cwd=ROOT, check=True)
    return str(out_bin)


def ensure_all_variants():
    base_bin = ensure_kc_native()
    variant_bins = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        futs = {ex.submit(compile_one_variant, v[0]): v[0] for v in VARIANTS}
        for fut in concurrent.futures.as_completed(futs):
            vname = futs[fut]
            variant_bins[vname] = fut.result()
    return base_bin, variant_bins


def build_inline_controls(td: str):
    """Build self-contained NDJSON 3.1.0 control fixtures for each of the 6 rules."""
    ntp = load_ntp_builder()
    controls = {}

    # 1. no-proof-irrel: p1 p2 : P (where P : Prop) -> Eq P p1 p2 := Eq.refl P p1
    b = ntp.NDJSONBuilder()
    ntp.emit_genuine_eq(b)
    s0 = b.sort(0)
    ty = b.pi("P", s0,
              b.pi("p1", b.bvar(0),
                   b.pi("p2", b.bvar(1),
                        b.apps(b.const("Eq", [0]), b.bvar(2), b.bvar(1), b.bvar(0)))))
    val = b.lam("P", s0,
                b.lam("p1", b.bvar(0),
                      b.lam("p2", b.bvar(1),
                            b.apps(b.const("Eq.refl", [0]), b.bvar(2), b.bvar(1)))))
    b.add_thm("proof_irrel_ctrl", ty, val)
    p = os.path.join(td, "ctrl-proof-irrel.ndjson")
    pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
    controls["no-proof-irrel"] = (p, None)

    # 2. no-eta: f : (Nat -> Nat) -> Eq (Nat -> Nat) (fun x => f x) f := Eq.refl f
    b = ntp.NDJSONBuilder()
    ntp.emit_genuine_eq(b)
    ntp.emit_genuine_nat(b)
    l1 = b.lvl_succ(0)
    c_nat = b.const("Nat")
    fn_ty = b.pi("x", c_nat, c_nat)
    eta_lhs = b.lam("x", c_nat, b.app(b.bvar(1), b.bvar(0)))
    ty = b.pi("f", fn_ty, b.apps(b.const("Eq", [l1]), fn_ty, eta_lhs, b.bvar(0)))
    val = b.lam("f", fn_ty, b.apps(b.const("Eq.refl", [l1]), fn_ty, b.bvar(0)))
    b.add_thm("fun_eta_ctrl", ty, val)
    p = os.path.join(td, "ctrl-fun-eta.ndjson")
    pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
    controls["no-eta"] = (p, None)

    # 3. no-k-iota: Eq.rec on `h : Eq Nat a a` (free variable `h`, K-like reduction to minor!)
    arena_k = ROOT / "corpus" / "arena" / "good" / "tutorial" / "099_ruleK.ndjson"
    if arena_k.is_file():
        controls["no-k-iota"] = (str(arena_k), None)
    else:
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        l1 = b.lvl_succ(0)
        c_nat = b.const("Nat")
        c_eq1 = b.const("Eq", [l1])
        c_refl1 = b.const("Eq.refl", [l1])
        # Under a : Nat (1), h : Eq Nat a a (0):
        # Eq.rec.{1, 1} Nat a (fun x _ => Nat) a a h == a
        mot = b.lam("x", c_nat, b.lam("he", b.apps(c_eq1, c_nat, b.bvar(3), b.bvar(1)), c_nat))
        lhs = b.apps(b.const("Eq.rec", [l1, l1]), c_nat, b.bvar(1), mot, b.bvar(1), b.bvar(1), b.bvar(0))
        ty = b.pi("a", c_nat,
                  b.pi("h", b.apps(c_eq1, c_nat, b.bvar(0), b.bvar(0)),
                       b.apps(c_eq1, c_nat, lhs, b.bvar(1))))
        val = b.lam("a", c_nat,
                    b.lam("h", b.apps(c_eq1, c_nat, b.bvar(0), b.bvar(0)),
                          b.apps(c_refl1, c_nat, b.bvar(1))))
        b.add_thm("k_iota_ctrl", ty, val)
        p = os.path.join(td, "ctrl-k-iota.ndjson")
        pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
        controls["no-k-iota"] = (p, None)

    # 4. no-struct-eta
    arena_se = ROOT / "corpus" / "arena" / "good" / "tutorial" / "112_structEta.ndjson"
    if arena_se.is_file():
        controls["no-struct-eta"] = (str(arena_se), None)
    else:
        # 1-field non-Prop structure Box(val : Nat); Box.mk (proj Box 0 b) == b
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        l1 = b.lvl_succ(0)
        l_u = b.lvl_param("u")
        n_box, n_mk, n_rec, n_u = b.name("Box"), b.name("Box.mk"), b.name("Box.rec"), b.name("u")
        c_nat, c_box, c_mk = b.const("Nat"), b.const("Box"), b.const("Box.mk")
        mk_ty = b.pi("v", c_nat, c_box)
        mot_ty = b.pi("t", c_box, b.sort(l_u))
        mm_ty = b.pi("v", c_nat, b.app(b.bvar(1), b.app(c_mk, b.bvar(0))))
        rec_ty = b.pi("motive", mot_ty, b.pi("mk", mm_ty, b.pi("t", c_box, b.app(b.bvar(2), b.bvar(0)))), "implicit")
        rhs = b.lam("motive", mot_ty, b.lam("mk", mm_ty, b.lam("v", c_nat, b.app(b.bvar(1), b.bvar(0)))))
        b.lines.append({"inductive": {
            "types": [{"name": n_box, "levelParams": [], "type": b.sort(l1), "numParams": 0, "numIndices": 0,
                       "all": [n_box], "ctors": [n_mk], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
            "ctors": [{"name": n_mk, "levelParams": [], "type": mk_ty, "induct": n_box, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}],
            "recs": [{"name": n_rec, "levelParams": [n_u], "type": rec_ty, "all": [n_box], "numParams": 0, "numIndices": 0,
                      "numMotives": 1, "numMinors": 1, "rules": [{"ctor": n_mk, "nfields": 1, "rhs": rhs}], "k": False, "isUnsafe": False}],
        }})
        proj0 = b._intern_ie(("proj", n_box, 0, b.bvar(0)), {"proj": {"typeName": n_box, "idx": 0, "struct": b.bvar(0)}})
        ty = b.pi("x", c_box, b.apps(b.const("Eq", [l1]), c_box, b.app(c_mk, proj0), b.bvar(0)))
        val = b.lam("x", c_box, b.apps(b.const("Eq.refl", [l1]), c_box, b.bvar(0)))
        b.add_thm("struct_eta_ctrl", ty, val)
        p = os.path.join(td, "ctrl-struct-eta.ndjson")
        pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
        controls["no-struct-eta"] = (p, None)

    # 5. no-unit-eta
    b = ntp.NDJSONBuilder()
    ntp.emit_genuine_eq(b)
    ntp.emit_one_nullary_ctor_inductive(b, "MyUnit", "MyUnit.unit")
    l1 = b.lvl_succ(0)
    c_u = b.const("MyUnit")
    ty = b.pi("a", c_u, b.pi("b", c_u, b.apps(b.const("Eq", [l1]), c_u, b.bvar(1), b.bvar(0))))
    val = b.lam("a", c_u, b.lam("b", c_u, b.apps(b.const("Eq.refl", [l1]), c_u, b.bvar(1))))
    b.add_thm("unit_eta_ctrl", ty, val)
    p = os.path.join(td, "ctrl-unit-eta.ndjson")
    pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
    controls["no-unit-eta"] = (p, None)

    # 6. no-natop: 400 * 400 = 160000 at --fuel 25000 (passes in <1ms with R-NATOP; runs out of fuel unary!)
    b = ntp.NDJSONBuilder()
    ntp.emit_genuine_eq(b)
    ntp.emit_bool_inductive(b)
    ntp.emit_genuine_nat(b)
    l1 = b.lvl_succ(0)
    c_nat, c_succ, c_zero = b.const("Nat"), b.const("Nat.succ"), b.const("Nat.zero")
    c_rec1 = b.const("Nat.rec", [l1])
    m_nat = b.lam("k", c_nat, c_nat)
    add_step = b.lam("k", c_nat, b.lam("ih", c_nat, b.app(c_succ, b.bvar(0))))
    b.add_def("Nat.add", b.pi("x", c_nat, b.pi("y", c_nat, c_nat)),
              b.lam("x", c_nat, b.lam("y", c_nat, b.apps(c_rec1, m_nat, b.bvar(1), add_step, b.bvar(0)))))
    mul_step = b.lam("k", c_nat, b.lam("ih", c_nat, b.apps(b.const("Nat.add"), b.bvar(0), b.bvar(3))))
    b.add_def("Nat.mul", b.pi("x", c_nat, b.pi("y", c_nat, c_nat)),
              b.lam("x", c_nat, b.lam("y", c_nat, b.apps(c_rec1, m_nat, c_zero, mul_step, b.bvar(0)))))
    e400, e160k = b.nat_lit(400), b.nat_lit(160000)
    b.add_thm("natop_ctrl",
              b.apps(b.const("Eq", [l1]), c_nat, b.apps(b.const("Nat.mul"), e400, e400), e160k),
              b.apps(b.const("Eq.refl", [l1]), c_nat, e160k))
    p = os.path.join(td, "ctrl-natop.ndjson")
    pathlib.Path(p).write_text(b.serialize(), encoding="utf-8")
    controls["no-natop"] = (p, 25000)
    return controls


def run_tsv_sweep(bin_path: str, ndjson_path: str, jobs: int = 16, fuel=None,
                  collect_strata: bool = False, interface_axioms=None):
    iface_set = set(interface_axioms or ())
    cmd = [bin_path, "--certify-export", ndjson_path, "--jobs", str(jobs), "--shelve-theorems"]
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    wall = round(time.monotonic() - t0, 2)

    n_acc = n_rej = n_unk_dep = n_unk_res = n_unk_other = 0
    first_failures = []
    direct_chokepoints = []
    strata = {"axiom_free": 0, "propext_only": 0, "propext_quot": 0, "classical_std": 0, "other_axioms": 0}
    other_axiom_names = set()

    for line in proc.stdout.splitlines():
        if not line.startswith("VERDICT\t"):
            continue
        parts = line.split("\t")
        if len(parts) < 5:
            continue
        dname = decode_vkey(parts[1])
        st, cat, ax_csv = parts[2], parts[3], parts[4].strip()
        if st == "ACCEPTED":
            n_acc += 1
            if collect_strata:
                axs = set(decode_vkey(a) for a in ax_csv.split(",") if a and not a.startswith("E")) - iface_set
                if not axs:
                    strata["axiom_free"] += 1
                elif axs <= {"propext"}:
                    strata["propext_only"] += 1
                elif axs <= {"propext", "Quot.sound"}:
                    strata["propext_quot"] += 1
                elif axs <= {"propext", "Quot.sound", "Classical.choice"}:
                    strata["classical_std"] += 1
                else:
                    strata["other_axioms"] += 1
                    other_axiom_names.update(axs - {"propext", "Quot.sound", "Classical.choice"})
        elif st == "REJECTED":
            n_rej += 1
            if len(direct_chokepoints) < 32:
                direct_chokepoints.append(dname)
            if len(first_failures) < 8:
                first_failures.append({"decl": dname, "status": st, "category": cat})
        else:
            if cat == "DEPENDENCY":
                n_unk_dep += 1
            elif cat == "RESOURCE":
                n_unk_res += 1
                if len(first_failures) < 8:
                    first_failures.append({"decl": dname, "status": st, "category": cat})
            else:
                n_unk_other += 1
                if len(first_failures) < 8:
                    first_failures.append({"decl": dname, "status": st, "category": cat})

    total = n_acc + n_rej + n_unk_dep + n_unk_res + n_unk_other
    out = {
        "exit_code": proc.returncode,
        "wall_sec": wall,
        "total": total,
        "accepted": n_acc,
        "accepted_pct": round(100.0 * n_acc / total, 2) if total else 0.0,
        "direct_rejected": n_rej,
        "unknown_dependency": n_unk_dep,
        "unknown_resource": n_unk_res,
        "unknown_other": n_unk_other,
        "root_chokepoints": direct_chokepoints,
        "first_root_failures": first_failures,
    }
    if fuel is not None:
        out["fuel"] = fuel
    if collect_strata:
        out["axiom_strata"] = strata
        out["non_standard_axioms_used"] = sorted(other_axiom_names)
    return out


def profile_corpus_file(label: str, cpath: pathlib.Path, base_bin: str, variant_bins: dict,
                        *, jobs: int = 16, is_large: bool = False, interface_axioms=None,
                        quiet: bool = False, display_file: str = None):
    if not quiet:
        print(f"[OP-7] Sweeping corpus {label} ({cpath.name})...")
    base_res = run_tsv_sweep(base_bin, str(cpath), jobs=jobs, collect_strata=True,
                             interface_axioms=interface_axioms)
    if not quiet:
        print(f"  baseline: {base_res['accepted']}/{base_res['total']} accepted in {base_res['wall_sec']}s "
              f"(strata={base_res['axiom_strata']})")
    vres = {}
    for vname, rule_id, desc in VARIANTS:
        vfuel = 2000000 if (vname == "no-natop" or is_large) else None
        r = run_tsv_sweep(variant_bins[vname], str(cpath), jobs=jobs, fuel=vfuel,
                          interface_axioms=interface_axioms)
        r["rule"] = rule_id
        r["description"] = desc
        vres[vname] = r
        if not quiet:
            ff = r["root_chokepoints"][0] if r["root_chokepoints"] else (
                r["first_root_failures"][0]["decl"] if r["first_root_failures"] else "none"
            )
            print(f"  {vname:15s}: {r['accepted']:6d}/{r['total']} ({r['accepted_pct']:6.2f}%) "
                  f"rej={r['direct_rejected']:4d} dep={r['unknown_dependency']:5d} "
                  f"res={r['unknown_resource']:4d} first={ff} ({r['wall_sec']}s)")
    st = base_res.get("axiom_strata", {})
    badges = {
        "choice_free": (st.get("classical_std", 0) == 0 and st.get("other_axioms", 0) == 0),
        "axiom_free": (base_res["accepted"] == st.get("axiom_free", 0)),
        "hott_k_free": (vres["no-k-iota"]["direct_rejected"] == 0),
        "proof_irrel_free": (vres["no-proof-irrel"]["direct_rejected"] == 0),
        "fun_eta_free": (vres["no-eta"]["direct_rejected"] == 0),
        "struct_eta_free": (vres["no-struct-eta"]["direct_rejected"] == 0),
        "unit_eta_free": (vres["no-unit-eta"]["direct_rejected"] == 0),
        "natop_free": (vres["no-natop"]["direct_rejected"] == 0 and vres["no-natop"]["unknown_resource"] == 0),
    }
    if not quiet:
        print(f"  badges: {badges}")
    rel_or_abs = display_file or (str(cpath.relative_to(ROOT)) if cpath.is_relative_to(ROOT) else str(cpath))
    return {
        "corpus": label,
        "file": rel_or_abs,
        "badges": badges,
        "baseline": base_res,
        "variants": vres,
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="*", help="optional NDJSON export file(s) to profile directly")
    ap.add_argument("--target", default=None, help="slice FILE.ndjson to TARGET theorem cone before profiling")
    ap.add_argument("--opaque-prune", action="store_true",
                    help="with --target: also run certified opaque-slice and compare badges before vs after sealing")
    ap.add_argument("--max-opaque-candidates", type=int, default=64,
                    help="max candidate definitions to probe when --opaque-prune is enabled")
    ap.add_argument("--opaque-prefix", default=None,
                    help="optional comma-separated prefix filter for --opaque-prune candidates")
    ap.add_argument("--skip-controls", action="store_true", help="skip positive/negative variant self-tests")
    ap.add_argument("-o", "--out", default=None, help="output JSON report path")
    ap.add_argument("--quick", action="store_true", help="run controls + small corpora only")
    ap.add_argument("--jobs", type=int, default=16)
    args = ap.parse_args()

    if args.opaque_prune and not args.target:
        print("error: --opaque-prune requires --target THM", file=sys.stderr)
        return 4
    if args.target and len(args.files) != 1:
        print("error: --target THM requires exactly one input NDJSON file", file=sys.stderr)
        return 4

    print("[OP-7] Preparing baseline kc-native and 6 compiled kernel variants...")
    t0 = time.monotonic()
    base_bin, variant_bins = ensure_all_variants()
    print(f"  Ready: 6 native C11 variant binaries in {time.monotonic() - t0:.2f}s.")

    poly_id_path = ROOT / "test" / "data" / "export" / "poly-id.ndjson"
    ntp_path = ROOT / "scripts" / "gen-no-trusted-prelude.py"
    controls_verified = False
    if not args.skip_controls and poly_id_path.is_file() and ntp_path.is_file():
        print("[OP-7] Verifying positive & negative foundational rule controls...")
        poly_id = str(poly_id_path)
        assert subprocess.run([base_bin, "--check-export", poly_id], capture_output=True).returncode == 0
        for vname, _, _ in VARIANTS:
            rc = subprocess.run([variant_bins[vname], "--check-export", poly_id], capture_output=True).returncode
            if rc != 0:
                print(f"FAIL: variant {vname} rejected pure Martin-Lof poly-id.ndjson (rc={rc})", file=sys.stderr)
                return 1

        with tempfile.TemporaryDirectory(prefix="l4l-census-ctrl-") as td:
            controls = build_inline_controls(td)
            for vname, rule_id, _ in VARIANTS:
                cpath, cfuel = controls[vname]
                fargs = ["--fuel", str(cfuel)] if cfuel else []
                rc_base = subprocess.run([base_bin, "--check-export", cpath] + fargs, capture_output=True).returncode
                rc_var = subprocess.run([variant_bins[vname], "--check-export", cpath] + fargs, capture_output=True).returncode
                if rc_base != 0:
                    print(f"FAIL: baseline kc-native failed control for {vname} ({cpath}, rc={rc_base})", file=sys.stderr)
                    return 1
                if rc_var == 0:
                    print(f"FAIL: variant {vname} ({rule_id}) ACCEPTED its negative control {cpath}!", file=sys.stderr)
                    return 1
        controls_verified = True
        print("  PASS: all 6 compiled variants accept pure MLTT and reject their targeted rule controls.")

    # Target-scoped mode (Phase 1: census FILE.ndjson --target THM [--opaque-prune])
    if args.target:
        src_fp = pathlib.Path(args.files[0]).resolve()
        if not src_fp.is_file():
            print(f"error: file not found: {args.files[0]}", file=sys.stderr)
            return 4
        comp_spec = importlib.util.spec_from_file_location("l4l_comp", str(ROOT / "scripts" / "comprehension.py"))
        comp = importlib.util.module_from_spec(comp_spec)
        comp_spec.loader.exec_module(comp)

        disp = str(src_fp.relative_to(ROOT)) if src_fp.is_relative_to(ROOT) else str(src_fp)
        with tempfile.TemporaryDirectory(prefix="l4l-census-target-") as td:
            tslice = pathlib.Path(td) / "target.slice.ndjson"
            try:
                slice_decls = comp._fast_or_py_slice(str(src_fp), [args.target], str(tslice))
            except Exception as exc:
                print(f"error: failed to slice {src_fp} for target {args.target!r}: {exc}", file=sys.stderr)
                return 1
            print(f"[OP-7] Target slice {args.target}: {slice_decls} reachable declarations.")
            before_rep = profile_corpus_file(
                f"{src_fp.stem}:{args.target}",
                tslice,
                base_bin,
                variant_bins,
                jobs=args.jobs,
                is_large=(tslice.stat().st_size > 50_000_000),
                display_file=disp,
            )
            before_rep["target"] = args.target
            corpora_reports = [before_rep]
            target_comp = None

            if args.opaque_prune:
                upper_nd = pathlib.Path(td) / "target.opaque-upper.ndjson"
                prov_nd = pathlib.Path(td) / "target.opaque-provider.ndjson"
                man_json = pathlib.Path(td) / "target.opaque.json"
                os_argv = [
                    "opaque-slice", str(tslice), args.target,
                    "-o", str(upper_nd),
                    "--provider-out", str(prov_nd),
                    "--manifest-out", str(man_json),
                    "--max-candidates", str(args.max_opaque_candidates),
                    "--fast",
                    "--jobs", str(args.jobs),
                ]
                if args.opaque_prefix:
                    os_argv.extend(["--prefix", args.opaque_prefix])
                rc_os = comp.main(os_argv)
                if rc_os != 0:
                    print(f"error: certified opaque-slice failed (exit {rc_os})", file=sys.stderr)
                    return rc_os
                oman = json.loads(man_json.read_text(encoding="utf-8"))
                sealed_names = [s["name"] for s in oman.get("sealed_defs", [])]
                after_rep = profile_corpus_file(
                    f"{src_fp.stem}:{args.target}:opaque-pruned",
                    upper_nd,
                    base_bin,
                    variant_bins,
                    jobs=args.jobs,
                    is_large=(upper_nd.stat().st_size > 50_000_000),
                    interface_axioms=sealed_names,
                    display_file=disp,
                )
                after_rep["target"] = args.target
                after_rep["sealed_defs"] = oman.get("sealed_defs", [])
                after_rep["provider_slice_decls"] = oman.get("provider_slice_decls", 0)
                unlocked = [
                    k for k, v in after_rep["badges"].items()
                    if v and not before_rep["badges"].get(k, False)
                ]
                print(
                    f"[OP-7] Opaque-prune summary ({args.target}): "
                    f"{before_rep['baseline']['total']} -> {after_rep['baseline']['total']} decls "
                    f"({len(sealed_names)} sealed defs); badges unlocked: {unlocked or 'none'}"
                )
                corpora_reports.append(after_rep)
                target_comp = {
                    "target": args.target,
                    "base_slice_decls": before_rep["baseline"]["total"],
                    "opaque_upper_decls": after_rep["baseline"]["total"],
                    "provider_slice_decls": oman.get("provider_slice_decls", 0),
                    "sealed_def_count": len(sealed_names),
                    "sealed_defs": oman.get("sealed_defs", []),
                    "badges_before": before_rep["badges"],
                    "badges_after_opaque_prune": after_rep["badges"],
                    "badges_unlocked": unlocked,
                }

        report = {
            "generated_at": "2026-12-20",
            "variants": [{"name": v[0], "rule": v[1], "description": v[2]} for v in VARIANTS],
            "controls_verified": controls_verified,
            "target": args.target,
            "corpora": corpora_reports,
        }
        if target_comp is not None:
            report["opaque_prune_comparison"] = target_comp
        if args.out:
            out_json = pathlib.Path(args.out)
            out_json.parent.mkdir(parents=True, exist_ok=True)
            out_json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            print(f"[OP-7] Wrote target foundational census to {out_json}.")
        return 0

    # Sweep corpora
    if args.files:
        candidates = []
        for fstr in args.files:
            fp = pathlib.Path(fstr).resolve()
            if not fp.is_file():
                print(f"error: file not found: {fstr}", file=sys.stderr)
                return 4
            candidates.append((fp.stem, fp, fp.stat().st_size > 50_000_000))
    else:
        candidates = [
            ("poly-id", ROOT / "test" / "data" / "export" / "poly-id.ndjson", False),
            ("init-prelude", ROOT / "corpus" / "arena" / "good" / "init-prelude.ndjson", False),
            ("O_LVL_2", ROOT / "build" / "O_LVL_2.ndjson", False),
            ("Init", ROOT / "corpus" / "modules" / "Init.ndjson", True),
        ]
    corpora_reports = []
    for label, cpath, is_large in candidates:
        if not cpath.is_file():
            continue
        if args.quick and is_large and not args.files:
            continue
        corpora_reports.append(
            profile_corpus_file(label, cpath, base_bin, variant_bins, jobs=args.jobs, is_large=is_large)
        )

    report = {
        "generated_at": "2026-12-20",
        "variants": [{"name": v[0], "rule": v[1], "description": v[2]} for v in VARIANTS],
        "controls_verified": controls_verified,
        "corpora": corpora_reports,
    }
    if args.out:
        out_json = pathlib.Path(args.out)
    elif args.files:
        out_json = None
    else:
        out_json = ROOT / "build" / "census-report.json"
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"[OP-7] Wrote certified foundational census to {out_json}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
