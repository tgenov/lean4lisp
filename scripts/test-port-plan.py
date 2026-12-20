#!/usr/bin/env -S python3 -I
"""test-port-plan.py -- End-to-end positive, multi-round cascade, opaque-prune,
forbidden-axiom, and adversarial honesty-guard tests for `lean4lisp port-plan`
(Product Phase 2).
"""
import concurrent.futures
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))


def load_mod(name: str, rel: str):
    spec = importlib.util.spec_from_file_location(name, str(ROOT / rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_pp(args, expect_rc=0):
    fast_bin = ROOT / "build" / "ndjson-fast"
    cmd = [str(fast_bin), "port-plan"] + args
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if p.returncode != expect_rc:
        raise AssertionError(
            f"ndjson-fast port-plan failed (got rc={p.returncode}, expected {expect_rc}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return p


def main():
    ntp = load_mod("gen_ntp", "scripts/gen-no-trusted-prelude.py")
    census = load_mod("l4l_census", "scripts/census.py")
    base_bin, _ = census.ensure_all_variants()
    comp_profs = ("profile-hott", "profile-rocq", "profile-agda", "profile-pure-mltt")
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(comp_profs)) as ex:
        prof_bins = dict(zip(comp_profs, ex.map(census.compile_one_variant, comp_profs)))
    hott_bin = prof_bins["profile-hott"]

    with tempfile.TemporaryDirectory(prefix="l4l-test-port-plan-") as td:
        # ------------------------------------------------------------------
        # [PP-1] Genuine Martin-Lof J-elimination (`eq_symm`) is ALREADY_PORTABLE
        #        across `hott`, `rocq`, `constructive`, and `pure-mltt` with 0 shims!
        # ------------------------------------------------------------------
        print("[PP-1] Testing pure Martin-Lof J-elimination (`eq_symm`) across hott/rocq/pure-mltt...")
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        l1 = b.lvl_succ(0)
        c_nat = b.const("Nat")
        c_eq1 = b.const("Eq", [l1])
        c_refl1 = b.const("Eq.refl", [l1])
        # Under x : Nat (2), y : Nat (1), h : Eq Nat x y (0):
        # motive := fun (z : Nat) (_ : Eq Nat x z) => Eq Nat z x
        # Eq.rec.{0, 1} Nat x motive (Eq.refl Nat x) y h : Eq Nat y x
        mot = b.lam("z", c_nat,
                    b.lam("hz", b.apps(c_eq1, c_nat, b.bvar(3), b.bvar(0)),
                          b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(4))))
        symm_ty = b.pi("x", c_nat,
                       b.pi("y", c_nat,
                            b.pi("h", b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(0)),
                                 b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(2)))))
        symm_val = b.lam("x", c_nat,
                         b.lam("y", c_nat,
                               b.lam("h", b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(0)),
                                     b.apps(b.const("Eq.rec", [0, l1]),
                                            c_nat, b.bvar(2), mot,
                                            b.apps(c_refl1, c_nat, b.bvar(2)),
                                            b.bvar(1), b.bvar(0)))))
        b.add_thm("eq_symm", symm_ty, symm_val)
        pp1_nd = os.path.join(td, "pp1-j-symm.ndjson")
        pathlib.Path(pp1_nd).write_text(b.serialize(), encoding="utf-8")

        for prof in ("hott", "rocq", "agda", "constructive", "pure-mltt", "no-prop-singleton-elim"):
            rep_p = os.path.join(td, f"pp1-{prof}.json")
            run_pp([pp1_nd, "--target", "eq_symm", "--profile", prof, "--jobs", "2", "-o", rep_p])
            rep = json.loads(pathlib.Path(rep_p).read_text(encoding="utf-8"))
            assert rep["engine"] == "ndjson-fast-c11", rep
            assert rep["status"] == "ALREADY_PORTABLE" and rep["shim_count"] == 0, rep
        print("  PASS: Martin-Lof J-elimination (`eq_symm`) certified ALREADY_PORTABLE (0 shims) on all 6 profiles (incl. agda & no-prop-singleton-elim)!")

        # ------------------------------------------------------------------
        # [PP-2] Multi-round hidden-cascade peeling & dominator attribution (`hott`)
        # ------------------------------------------------------------------
        print("[PP-2] Testing multi-round hidden-chokepoint peeling & cascade attribution (hott)...")
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        s0 = b.sort(0)
        l1 = b.lvl_succ(0)
        c_nat = b.const("Nat")
        c_eq1 = b.const("Eq", [l1])
        c_refl1 = b.const("Eq.refl", [l1])

        # 1. LemmaK : ∀ (a : Nat) (h : Eq Nat a a), Eq Nat a a  (uses R-IOTA-K on open `h`!)
        mot_k = b.lam("z", c_nat, b.lam("he", b.apps(c_eq1, c_nat, b.bvar(2), b.bvar(0)), c_nat))
        k_lhs = b.apps(b.const("Eq.rec", [l1, l1]), c_nat, b.bvar(1), mot_k, b.bvar(1), b.bvar(1), b.bvar(0))
        lem_k_ty = b.pi("a", c_nat,
                        b.pi("h", b.apps(c_eq1, c_nat, b.bvar(0), b.bvar(0)),
                             b.apps(c_eq1, c_nat, k_lhs, b.bvar(1))))
        lem_k_val = b.lam("a", c_nat,
                          b.lam("h", b.apps(c_eq1, c_nat, b.bvar(0), b.bvar(0)),
                                b.apps(c_refl1, c_nat, b.bvar(1))))
        b.add_thm("LemmaK", lem_k_ty, lem_k_val)

        # 2. Mid1, Mid2 : Eq Nat 0 0 (depend solely on LemmaK -> exclusive_unblock_count >= 2)
        c_zero = b.const("Nat.zero")
        eq_00 = b.apps(c_eq1, c_nat, c_zero, c_zero)
        refl_0 = b.apps(c_refl1, c_nat, c_zero)
        # Apply LemmaK 0 refl_0 : Eq Nat (Eq.rec ... 0 refl_0) 0 == Eq Nat 0 0!
        use_lem_k = b.apps(b.const("LemmaK"), c_zero, refl_0)
        b.add_thm("Mid1", eq_00, use_lem_k)
        b.add_thm("Mid2", eq_00, use_lem_k)

        # 3. LemmaHiddenPI : ∀ (P : Prop) (p1 p2 : P), Eq P p1 p2
        #    Depends on `Mid1` (via let _ : Eq Nat 0 0 := Mid1) so in Round 1 it is masked as
        #    UNKNOWN [DEPENDENCY] behind LemmaK, and ALSO uses C-PROOF-IRREL so Round 2 uncovers it!
        pi_ty = b.pi("P", s0,
                     b.pi("p1", b.bvar(0),
                          b.pi("p2", b.bvar(1),
                               b.apps(b.const("Eq", [0]), b.bvar(2), b.bvar(1), b.bvar(0)))))
        pi_inner = b.apps(b.const("Eq.refl", [0]), b.bvar(3), b.bvar(2))
        pi_let = b._intern_ie(
            ("letE", b.name("_m"), eq_00, b.const("Mid1"), pi_inner, True),
            {"letE": {"name": b.name("_m"), "type": eq_00, "value": b.const("Mid1"), "body": pi_inner, "nondep": True}},
        )
        pi_val = b.lam("P", s0, b.lam("p1", b.bvar(0), b.lam("p2", b.bvar(1), pi_let)))
        b.add_thm("LemmaHiddenPI", pi_ty, pi_val)

        # 4. GoalThm : Eq Nat 0 0 (uses Mid1, Mid2, and LemmaHiddenPI instantiated at p1=Mid1, p2=Mid1 — pure MLTT!)
        #    Specifically: Eq.rec along `LemmaHiddenPI (Eq Nat 0 0) Mid1 Mid2 : Eq (Eq Nat 0 0) Mid1 Mid2` or simple let!
        #    Using let-bindings referencing Mid2 and (LemmaHiddenPI (Eq Nat 0 0) Mid1 Mid2) keeps GoalThm's body 100% HoTT-valid!
        app_pi = b.apps(b.const("LemmaHiddenPI"), eq_00, b.const("Mid1"), b.const("Mid2"))
        eq_mid_ty = b.apps(b.const("Eq", [0]), eq_00, b.const("Mid1"), b.const("Mid2"))
        goal_body = b._intern_ie(
            ("letE", b.name("_h"), eq_mid_ty, app_pi, b.const("Mid1"), True),
            {"letE": {"name": b.name("_h"), "type": eq_mid_ty, "value": app_pi, "body": b.const("Mid1"), "nondep": True}},
        )
        b.add_thm("GoalThm", eq_00, goal_body)

        pp2_nd = os.path.join(td, "pp2-cascade.ndjson")
        pathlib.Path(pp2_nd).write_text(b.serialize(), encoding="utf-8")

        pp2_rep_p = os.path.join(td, "pp2-report.json")
        pp2_ported_nd = os.path.join(td, "pp2-ported.ndjson")
        pp2_md = os.path.join(td, "pp2-plan.md")
        run_pp([
            pp2_nd, "--target", "GoalThm", "--profile", "hott", "--jobs", "2",
            "-o", pp2_rep_p, "--ported-out", pp2_ported_nd, "--markdown-out", pp2_md,
        ])
        rep2 = json.loads(pathlib.Path(pp2_rep_p).read_text(encoding="utf-8"))
        assert rep2["status"] == "PORTED_CERTIFIED", rep2
        assert len(rep2["rounds"]) >= 3, rep2["rounds"]
        # Round 1 had ONLY LemmaK as root chokepoint blocking 4 downstream decls!
        cp0 = rep2["initial_chokepoints"][0]
        assert cp0["decl"] == "LemmaK" and cp0["exclusive_unblock_count"] == 4, cp0
        shim_decls = [s["decl"] for s in rep2["shims"]]
        assert shim_decls == ["LemmaK", "LemmaHiddenPI"], rep2["shims"]
        assert rep2["shims"][0]["violated_rules"] == ["R-IOTA-K"], rep2["shims"][0]
        assert rep2["shims"][1]["violated_rules"] == ["C-PROOF-IRREL"], rep2["shims"][1]
        for s in rep2["shims"]:
            assert s["type_sha256"] and len(s["type_sha256"]) == 64, s
        # Re-verify ported NDJSON independently with profile-hott AND kc-native
        assert subprocess.run([hott_bin, "--check-export", pp2_ported_nd], capture_output=True).returncode == 0
        assert subprocess.run([base_bin, "--check-export", pp2_ported_nd], capture_output=True).returncode == 0
        assert os.path.isfile(pp2_md) and "LemmaHiddenPI" in pathlib.Path(pp2_md).read_text(encoding="utf-8")
        print("  PASS: 2-layer hidden chokepoint peeled (`LemmaK` -> `LemmaHiddenPI`) and certified on profile-hott!")

        # ------------------------------------------------------------------
        # [PP-3] Forbidden-axiom boundary surgery (`--profile constructive`)
        # ------------------------------------------------------------------
        print("[PP-3] Testing forbidden-axiom boundary surgery (--profile constructive)...")
        b = ntp.NDJSONBuilder()
        s0 = b.sort(0)
        # NonEmpty : Sort u -> Prop; Classical.choice : {α : Sort u} -> NonEmpty α -> α (simplified Prop witness)
        b.add_axiom("Classical.choice", b.pi("P", s0, b.pi("h", b.bvar(0), b.bvar(1))))
        # ClassicalBridge : ∀ (P : Prop), P -> P := fun P h => Classical.choice P h
        cb_ty = b.pi("P", s0, b.pi("h", b.bvar(0), b.bvar(1)))
        cb_val = b.lam("P", s0, b.lam("h", b.bvar(0), b.apps(b.const("Classical.choice"), b.bvar(1), b.bvar(0))))
        b.add_thm("ClassicalBridge", cb_ty, cb_val)
        # ConstructiveGoal : ∀ (P : Prop), P -> P := fun P h => ClassicalBridge P h
        cg_val = b.lam("P", s0, b.lam("h", b.bvar(0), b.apps(b.const("ClassicalBridge"), b.bvar(1), b.bvar(0))))
        b.add_thm("ConstructiveGoal", cb_ty, cg_val)
        pp3_nd = os.path.join(td, "pp3-choice.ndjson")
        pathlib.Path(pp3_nd).write_text(b.serialize(), encoding="utf-8")

        pp3_rep_p = os.path.join(td, "pp3-report.json")
        pp3_ported = os.path.join(td, "pp3-ported.ndjson")
        run_pp([
            pp3_nd, "--target", "ConstructiveGoal", "--profile", "constructive",
            "--jobs", "2", "-o", pp3_rep_p, "--ported-out", pp3_ported,
        ])
        rep3 = json.loads(pathlib.Path(pp3_rep_p).read_text(encoding="utf-8"))
        assert rep3["status"] == "PORTED_CERTIFIED", rep3
        assert [s["decl"] for s in rep3["shims"]] == ["ClassicalBridge"], rep3["shims"]
        assert "Classical.choice" not in pathlib.Path(pp3_ported).read_text(encoding="utf-8"), (
            "Classical.choice was not severed from ported NDJSON!"
        )
        print("  PASS: ClassicalBridge shimmed and Classical.choice physically severed from ported slice!")

        # ------------------------------------------------------------------
        # [PP-4] `--opaque-prune` pre-pass eliminates unnecessary axiom shims!
        # ------------------------------------------------------------------
        print("[PP-4] Testing --opaque-prune pre-pruning (1 shim -> 0 shims ALREADY_PORTABLE)...")
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        s0 = b.sort(0)
        l1 = b.lvl_succ(0)
        c_nat = b.const("Nat")
        c_zero = b.const("Nat.zero")
        c_eq1 = b.const("Eq", [l1])
        c_refl1 = b.const("Eq.refl", [l1])
        # BadImplHelper uses proof irrelevance
        pi_ty4 = b.pi("P", s0, b.pi("p1", b.bvar(0), b.pi("p2", b.bvar(1),
                      b.apps(b.const("Eq", [0]), b.bvar(2), b.bvar(1), b.bvar(0)))))
        pi_val4 = b.lam("P", s0, b.lam("p1", b.bvar(0), b.lam("p2", b.bvar(1),
                       b.apps(b.const("Eq.refl", [0]), b.bvar(2), b.bvar(1)))))
        b.add_thm("BadImplHelper", pi_ty4, pi_val4)
        # OpaqueCandidateDef : Nat := let _ := BadImplHelper in 0
        impl_body = b._intern_ie(
            ("letE", b.name("_u"), pi_ty4, b.const("BadImplHelper"), c_zero, True),
            {"letE": {"name": b.name("_u"), "type": pi_ty4, "value": b.const("BadImplHelper"), "body": c_zero, "nondep": True}},
        )
        b.add_def("OpaqueCandidateDef", c_nat, impl_body)
        # AbstractClient : Eq Nat OpaqueCandidateDef OpaqueCandidateDef := Eq.refl Nat OpaqueCandidateDef
        # (never unfolds OpaqueCandidateDef!)
        c_ocd = b.const("OpaqueCandidateDef")
        b.add_thm("AbstractClient",
                  b.apps(c_eq1, c_nat, c_ocd, c_ocd),
                  b.apps(c_refl1, c_nat, c_ocd))
        pp4_nd = os.path.join(td, "pp4-opaque.ndjson")
        pathlib.Path(pp4_nd).write_text(b.serialize(), encoding="utf-8")

        rep4_no = os.path.join(td, "pp4-no-opaque.json")
        run_pp([pp4_nd, "--target", "AbstractClient", "--profile", "hott", "--jobs", "2", "-o", rep4_no])
        r4_no = json.loads(pathlib.Path(rep4_no).read_text(encoding="utf-8"))
        assert r4_no["status"] == "PORTED_CERTIFIED" and r4_no["shim_count"] == 1, r4_no

        rep4_yes = os.path.join(td, "pp4-with-opaque.json")
        run_pp([pp4_nd, "--target", "AbstractClient", "--profile", "hott", "--opaque-prune", "--jobs", "2", "-o", rep4_yes])
        r4_yes = json.loads(pathlib.Path(rep4_yes).read_text(encoding="utf-8"))
        assert r4_yes["status"] == "ALREADY_PORTABLE" and r4_yes["shim_count"] == 0, r4_yes
        assert r4_yes["opaque_pre_prune"]["sealed_def_count"] == 1, r4_yes["opaque_pre_prune"]
        print("  PASS: --opaque-prune eliminated BadImplHelper baggage -> ALREADY_PORTABLE with 0 shims!")

        # ------------------------------------------------------------------
        # [PP-5] Adversarial self-axiomatization guard (`TARGET_BODY_NEEDS_REWRITE`)
        # ------------------------------------------------------------------
        print("[PP-5] Testing adversarial self-axiomatization honesty guard...")
        rep5_p = os.path.join(td, "pp5-honesty.json")
        run_pp([pp2_nd, "--target", "LemmaK", "--profile", "hott", "--jobs", "2", "-o", rep5_p], expect_rc=2)
        r5 = json.loads(pathlib.Path(rep5_p).read_text(encoding="utf-8"))
        assert r5["status"] == "TARGET_BODY_NEEDS_REWRITE" and r5["shim_count"] == 0, r5
        assert r5["target_body_blocker"]["decl"] == "LemmaK", r5
        print("  PASS: port-plan refused to self-axiomatize --target LemmaK (exit 2, TARGET_BODY_NEEDS_REWRITE)!")

        # ------------------------------------------------------------------
        # [PP-6] Real Lean 4 corpus slice test (`init-prelude` or `O_LVL_2`)
        # ------------------------------------------------------------------
        init_pre = ROOT / "corpus" / "arena" / "good" / "init-prelude.ndjson"
        if init_pre.is_file():
            print("[PP-6] Testing C11 port-plan on real Lean 4 init-prelude theorem (`Nat.pred`)...")
            rep6_p = os.path.join(td, "pp6-real.json")
            p6 = subprocess.run(
                [str(ROOT / "build" / "ndjson-fast"), "port-plan",
                 str(init_pre), "--target", "Nat.pred", "--profile", "hott", "--jobs", "4", "-o", rep6_p],
                cwd=ROOT, capture_output=True, text=True,
            )
            assert p6.returncode in (0, 2), p6.stdout + p6.stderr
            r6 = json.loads(pathlib.Path(rep6_p).read_text(encoding="utf-8"))
            assert r6["engine"] == "ndjson-fast-c11" and r6["verification"]["baseline_kernel_accepted"] is True, r6
            print(f"  PASS: real Lean 4 slice `Nat.pred` analyzed -> {r6['status']} (shims={r6['shim_count']})!")

        # ------------------------------------------------------------------
        # [PP-7] Phase 3 Profiles: `agda` (`IMPRED-PROP`) & `no-prop-singleton-elim` (`LARGE-ELIM-PROP`)
        # ------------------------------------------------------------------
        print("[PP-7] Testing Phase 3 profiles (`agda` impredicative Prop & `no-prop-singleton-elim` Prop->Type)...")
        b = ntp.NDJSONBuilder()
        ntp.emit_genuine_eq(b)
        ntp.emit_genuine_nat(b)
        s0 = b.sort(0)
        l1 = b.lvl_succ(0)
        c_nat = b.const("Nat")
        c_zero = b.const("Nat.zero")
        c_eq1 = b.const("Eq", [l1])
        c_refl1 = b.const("Eq.refl", [l1])
        # ImpredHelper : Prop := ∀ (P : Prop), P -> P (impredicative Prop collapse!)
        b.add_def("ImpredHelper", s0, b.pi("P", s0, b.pi("h", b.bvar(0), b.bvar(1))))
        # LargeElimCast : ∀ (x y : Nat), Eq Nat x y -> Nat := Eq.rec.{1, 1} ...
        mot_t = b.lam("z", c_nat, b.lam("hz", b.apps(c_eq1, c_nat, b.bvar(3), b.bvar(0)), c_nat))
        le_ty = b.pi("x", c_nat, b.pi("y", c_nat, b.pi("h", b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(0)), c_nat)))
        le_val = b.lam("x", c_nat, b.lam("y", c_nat, b.lam("h", b.apps(c_eq1, c_nat, b.bvar(1), b.bvar(0)),
                       b.apps(b.const("Eq.rec", [l1, l1]), c_nat, b.bvar(2), mot_t, b.bvar(2), b.bvar(1), b.bvar(0)))))
        b.add_def("LargeElimCast", le_ty, le_val)
        # ClientGoal : Eq Nat 0 0 (references both ImpredHelper and LargeElimCast via letE, body itself is pure MLTT)
        eq00 = b.apps(c_eq1, c_nat, c_zero, c_zero)
        refl0 = b.apps(c_refl1, c_nat, c_zero)
        cast0 = b.apps(b.const("LargeElimCast"), c_zero, c_zero, refl0)
        inner_let = b._intern_ie(
            ("letE", b.name("_c"), c_nat, cast0, refl0, True),
            {"letE": {"name": b.name("_c"), "type": c_nat, "value": cast0, "body": refl0, "nondep": True}},
        )
        outer_let = b._intern_ie(
            ("letE", b.name("_i"), s0, b.const("ImpredHelper"), inner_let, True),
            {"letE": {"name": b.name("_i"), "type": s0, "value": b.const("ImpredHelper"), "body": inner_let, "nondep": True}},
        )
        b.add_thm("ClientGoal", eq00, outer_let)
        pp7_nd = os.path.join(td, "pp7-phase3.ndjson")
        pathlib.Path(pp7_nd).write_text(b.serialize(), encoding="utf-8")

        rep7_agda = os.path.join(td, "pp7-agda.json")
        run_pp([pp7_nd, "--target", "ClientGoal", "--profile", "agda", "--jobs", "2", "-o", rep7_agda])
        r7a = json.loads(pathlib.Path(rep7_agda).read_text(encoding="utf-8"))
        assert r7a["status"] == "PORTED_CERTIFIED" and [s["decl"] for s in r7a["shims"]] == ["ImpredHelper"], r7a
        assert r7a["shims"][0]["violated_rules"] == ["IMPRED-PROP"], r7a["shims"][0]

        rep7_le = os.path.join(td, "pp7-le.json")
        run_pp([pp7_nd, "--target", "ClientGoal", "--profile", "no-prop-singleton-elim", "--jobs", "2", "-o", rep7_le])
        r7l = json.loads(pathlib.Path(rep7_le).read_text(encoding="utf-8"))
        assert r7l["status"] == "PORTED_CERTIFIED" and [s["decl"] for s in r7l["shims"]] == ["LargeElimCast"], r7l
        assert r7l["shims"][0]["violated_rules"] == ["LARGE-ELIM-PROP"], r7l["shims"][0]
        print("  PASS: `agda` shimmed `ImpredHelper` (IMPRED-PROP) and `no-prop-singleton-elim` shimmed `LargeElimCast` (LARGE-ELIM-PROP)!")

        # ------------------------------------------------------------------
        # [PP-8] Phase 4 Pure C11 Badge & Pollack Pin Emitter (`ndjson-fast badge`)
        # ------------------------------------------------------------------
        print("[PP-8] Testing Phase 4 C11 badge & Pollack SHA-256 pin verifier (`ndjson-fast badge`)...")
        bd_dir = os.path.join(td, "badges-eq-symm")
        p8 = subprocess.run(
            [str(ROOT / "build" / "ndjson-fast"), "badge", pp1_nd,
             "--target", "eq_symm", "--no-axioms", "--strict-names",
             "--out-dir", bd_dir, "--jobs", "2"],
            cwd=ROOT, capture_output=True, text=True,
        )
        assert p8.returncode == 0, p8.stdout + p8.stderr
        sc8 = json.loads(pathlib.Path(bd_dir, "scorecard.json").read_text(encoding="utf-8"))
        assert sc8["verdict"] == "CERTIFIED" and sc8["no_trusted_prelude_certified"] is True, sc8
        assert sc8["badges"]["hott_ready"] is True and sc8["badges"]["rocq_ready"] is True and sc8["badges"]["agda_ready"] is True, sc8
        assert sc8["badges"]["prop_singleton_elim_free"] is True, sc8
        for svg in ("kernel.svg", "axioms.svg", "hott.svg", "rocq.svg", "agda.svg", "large-elim.svg", "BADGES.md"):
            assert os.path.isfile(os.path.join(bd_dir, svg)), f"missing {svg}"
        # Re-verify with matching --expect-statement-sha256 -> PASS, and tampered sha -> exit 1 SPOOF_DETECTED
        p8_pin_ok = subprocess.run(
            [str(ROOT / "build" / "ndjson-fast"), "badge", pp1_nd,
             "--target", "eq_symm", "--expect-statement-sha256", sc8["statement_sha256"], "--jobs", "2"],
            cwd=ROOT, capture_output=True, text=True,
        )
        assert p8_pin_ok.returncode == 0, p8_pin_ok.stderr
        p8_pin_bad = subprocess.run(
            [str(ROOT / "build" / "ndjson-fast"), "badge", pp1_nd,
             "--target", "eq_symm", "--expect-statement-sha256", "f" * 64, "--jobs", "2"],
            cwd=ROOT, capture_output=True, text=True,
        )
        assert p8_pin_bad.returncode == 1 and "SPOOF_DETECTED" in p8_pin_bad.stderr, p8_pin_bad.stderr
        print("  PASS: C11 `ndjson-fast badge` emitted 6 SVGs + BADGES.md + scorecard.json and enforced Pollack SHA-256 pin!")

        # ------------------------------------------------------------------
        # [PP-9] Pure C11 `ndjson-fast census` with `--target` & `--opaque-prune`
        # ------------------------------------------------------------------
        print("[PP-9] Testing pure C11 `ndjson-fast census --target --opaque-prune`...")
        c9_json = os.path.join(td, "pp9-census.json")
        p9 = subprocess.run(
            [str(ROOT / "build" / "ndjson-fast"), "census", pp4_nd,
             "--target", "AbstractClient", "--opaque-prune", "--jobs", "2", "-o", c9_json],
            cwd=ROOT, capture_output=True, text=True,
        )
        assert p9.returncode == 0, p9.stdout + p9.stderr
        r9 = json.loads(pathlib.Path(c9_json).read_text(encoding="utf-8"))
        assert r9["engine"] == "ndjson-fast-c11", r9
        opc9 = r9["opaque_prune_comparison"]
        assert opc9["badges_before"]["proof_irrel_free"] is False, opc9
        assert opc9["badges_after_opaque_prune"]["proof_irrel_free"] is True, opc9
        assert "proof_irrel_free" in opc9["badges_unlocked"], opc9
        print("  PASS: pure C11 `ndjson-fast census --opaque-prune` unlocked `proof_irrel_free` badge!")

    print("\nALL PORT-PLAN, BADGE & C11 CENSUS TESTS (PP-1 .. PP-9) PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
