#!/usr/bin/env python3
"""End-to-end tests for COMPREHENSION-PLAN.md (CP-1 .. CP-6)."""

import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMP = os.path.join(ROOT, "scripts", "comprehension.py")
L4L = os.path.join(ROOT, "build", "lean4lisp")
KC_C = os.path.join(ROOT, "build", "kc-interp")
KC_KERNEL = [
    os.path.join(ROOT, "kernel", f"{k}.kc")
    for k in ["name", "level", "expr", "subst", "context", "env",
              "reduce", "defeq", "literal", "infer", "decl",
              "inductive", "nested", "quot", "export"]
]


def run(cmd, expect_rc=0):
    p = subprocess.run(cmd, capture_output=True, text=True)
    if expect_rc is not None and p.returncode != expect_rc:
        raise AssertionError(
            f"Command failed (rc={p.returncode}, expected {expect_rc}): {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return p


def build_synthetic_export(path):
    """Build a valid NDJSON 3.1.0 export exercising:
    - constructive core (P, Q, MyDefAbs, MyDefTrans, ThmA, ThmB, ThmMain)
    - opaque boundary: MyDefAbs is only used via ThmAbsSpec (can be opaque),
      while MyDefTrans is unfolded by rfl in ThmTrans (must stay transparent)
    - classical branch: ThmClassical uses propext
    - unrelated dead code: DeadAxiom, DeadThm
    """
    lines = [
        {"meta": {"format": {"version": "3.1.0"},
                  "exporter": {"name": "test-comprehension", "version": "0.1.0"},
                  "lean": {"version": "4.36.0", "githash": "none"}}},
        # Names
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "Q"}},
        {"in": 3, "str": {"pre": 0, "str": "R"}},
        {"in": 4, "str": {"pre": 0, "str": "x"}},
        {"in": 5, "str": {"pre": 0, "str": "MyDefAbs"}},
        {"in": 6, "str": {"pre": 0, "str": "MyDefTrans"}},
        {"in": 7, "str": {"pre": 0, "str": "ThmAbsSpec"}},
        {"in": 8, "str": {"pre": 0, "str": "ThmA"}},
        {"in": 9, "str": {"pre": 0, "str": "ThmB"}},
        {"in": 10, "str": {"pre": 0, "str": "ThmMain"}},
        {"in": 11, "str": {"pre": 0, "str": "DeadAxiom"}},
        {"in": 12, "str": {"pre": 0, "str": "DeadThm"}},
        {"in": 13, "str": {"pre": 0, "str": {"pre": 0, "str": "unused"}}},  # replaced below
    ]
    # Clean names list
    names = [
        (1, "P"), (2, "Q"), (3, "R"), (4, "x"),
        (5, "MyDefAbs"), (6, "MyDefTrans"),
        (7, "ThmAbsSpec"), (8, "ThmA"), (9, "ThmB"), (10, "ThmMain"),
        (11, "DeadAxiom"), (12, "DeadThm"), (13, "propext"), (14, "ThmClassical"),
        (15, "h"), (16, "ThmTrans"),
        (17, "DeepHelper1"), (18, "DeepHelper2"),
    ]
    out = [
        {"meta": {"format": {"version": "3.1.0"},
                  "exporter": {"name": "test-comprehension", "version": "0.1.0"},
                  "lean": {"version": "4.36.0", "githash": "none"}}},
    ]
    for nid, s in names:
        out.append({"in": nid, "str": {"pre": 0, "str": s}})
    # Levels: 0 = Zero (Prop), 1 = Succ 0 (Type)
    out.append({"il": 1, "succ": 0})
    # Exprs:
    # 0: Prop (Sort 0)
    out.append({"ie": 0, "sort": 0})
    # 1: P
    out.append({"ie": 1, "const": {"name": 1, "us": []}})
    # 2: Q
    out.append({"ie": 2, "const": {"name": 2, "us": []}})
    # 3: R
    out.append({"ie": 3, "const": {"name": 3, "us": []}})
    # 4: bvar 0
    out.append({"ie": 4, "bvar": 0})
    # 5: P -> P
    out.append({"ie": 5, "forallE": {"name": 4, "type": 1, "body": 1, "binderInfo": "default"}})
    # 6: fun (x : P) => x
    out.append({"ie": 6, "lam": {"name": 4, "type": 1, "body": 4, "binderInfo": "default"}})
    # 7: MyDefAbs
    out.append({"ie": 7, "const": {"name": 5, "us": []}})
    # 8: MyDefTrans
    out.append({"ie": 8, "const": {"name": 6, "us": []}})
    # 9: MyDefAbs -> MyDefAbs
    out.append({"ie": 9, "forallE": {"name": 4, "type": 7, "body": 7, "binderInfo": "default"}})
    # 10: fun (x : MyDefAbs) => x
    out.append({"ie": 10, "lam": {"name": 4, "type": 7, "body": 4, "binderInfo": "default"}})
    # 11: MyDefTrans -> P  (requires unfolding MyDefTrans := P!)
    out.append({"ie": 11, "forallE": {"name": 4, "type": 8, "body": 1, "binderInfo": "default"}})
    # 12: fun (x : MyDefTrans) => x
    out.append({"ie": 12, "lam": {"name": 4, "type": 8, "body": 4, "binderInfo": "default"}})
    # 13: ThmAbsSpec (const)
    out.append({"ie": 13, "const": {"name": 7, "us": []}})
    # 14: ThmA (const)
    out.append({"ie": 14, "const": {"name": 8, "us": []}})
    # 15: ThmB (const)
    out.append({"ie": 15, "const": {"name": 9, "us": []}})
    # 16: DeadAxiom (const)
    out.append({"ie": 16, "const": {"name": 11, "us": []}})
    # 17: propext (const)
    out.append({"ie": 17, "const": {"name": 13, "us": []}})
    # 18: ThmTrans (const)
    out.append({"ie": 18, "const": {"name": 16, "us": []}})
    # 19: fun (x : MyDefAbs) => ThmAbsSpec (ThmA x)
    out.append({"ie": 19, "app": {"fn": 14, "arg": 4}})
    out.append({"ie": 20, "app": {"fn": 13, "arg": 19}})
    out.append({"ie": 21, "lam": {"name": 4, "type": 7, "body": 20, "binderInfo": "default"}})
    # 22: fun (x : MyDefAbs) => ThmB x
    out.append({"ie": 22, "app": {"fn": 15, "arg": 4}})
    out.append({"ie": 23, "lam": {"name": 4, "type": 7, "body": 22, "binderInfo": "default"}})
    # 24: fun (h : MyDefTrans) => ThmTrans h
    out.append({"ie": 24, "app": {"fn": 18, "arg": 4}})
    out.append({"ie": 25, "lam": {"name": 15, "type": 8, "body": 24, "binderInfo": "default"}})
    # 26: propext -> propext (actually just P -> P using propext in a let)
    # Use a simple axiom `propext : P -> P` for synthetic axiom-strata test
    out.append({"ie": 26, "app": {"fn": 17, "arg": 4}})
    out.append({"ie": 27, "lam": {"name": 4, "type": 1, "body": 26, "binderInfo": "default"}})

    # 28: bvar 1; 29: x -> x (under x : Prop); 30: ∀ (x : Prop), x -> x
    out.append({"ie": 28, "bvar": 1})
    out.append({"ie": 29, "forallE": {"name": 4, "type": 4, "body": 28, "binderInfo": "default"}})
    out.append({"ie": 30, "forallE": {"name": 4, "type": 0, "body": 29, "binderInfo": "default"}})
    # 31: DeepHelper1 (const); 32: DeepHelper2 (const)
    out.append({"ie": 31, "const": {"name": 17, "us": []}})
    out.append({"ie": 32, "const": {"name": 18, "us": []}})

    # Declarations:
    # P : Prop := ∀ (x : Prop), x -> x (0 axioms!)
    out.append({"def": {"name": 1, "levelParams": [], "type": 0, "value": 30, "hints": {"regular": 1}, "safety": "safe", "all": [1]}})
    # DeepHelper1 : Prop := P; DeepHelper2 : Prop := DeepHelper1
    out.append({"def": {"name": 17, "levelParams": [], "type": 0, "value": 1, "hints": {"regular": 1}, "safety": "safe", "all": [17]}})
    out.append({"def": {"name": 18, "levelParams": [], "type": 0, "value": 31, "hints": {"regular": 1}, "safety": "safe", "all": [18]}})
    out.append({"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}})
    out.append({"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}})
    # DeadAxiom : Prop, DeadThm : P -> P
    out.append({"axiom": {"name": 11, "levelParams": [], "type": 0, "isUnsafe": False}})
    out.append({"thm": {"name": 12, "levelParams": [], "type": 5, "value": 6, "all": [12]}})
    # MyDefAbs : Prop := DeepHelper2  (never unfolded by ThmAbsSpec/ThmA/ThmB/ThmMain; sealing it prunes DeepHelper2, DeepHelper1, P!)
    out.append({"def": {"name": 5, "levelParams": [], "type": 0, "value": 32, "hints": {"regular": 1}, "safety": "safe", "all": [5]}})
    # MyDefTrans : Prop := P  (unfolded by ThmTrans!)
    out.append({"def": {"name": 6, "levelParams": [], "type": 0, "value": 1, "hints": {"regular": 1}, "safety": "safe", "all": [6]}})
    # ThmAbsSpec : MyDefAbs -> MyDefAbs := fun x => x
    out.append({"thm": {"name": 7, "levelParams": [], "type": 9, "value": 10, "all": [7]}})
    # ThmA : MyDefAbs -> MyDefAbs := fun x => x
    out.append({"thm": {"name": 8, "levelParams": [], "type": 9, "value": 10, "all": [8]}})
    # ThmB : MyDefAbs -> MyDefAbs := fun x => ThmAbsSpec (ThmA x)
    out.append({"thm": {"name": 9, "levelParams": [], "type": 9, "value": 21, "all": [9]}})
    # ThmMain : MyDefAbs -> MyDefAbs := fun x => ThmB x
    out.append({"thm": {"name": 10, "levelParams": [], "type": 9, "value": 23, "all": [10]}})
    # ThmTrans : MyDefTrans -> P := fun x => x  (requires unfolding MyDefTrans!)
    out.append({"thm": {"name": 16, "levelParams": [], "type": 11, "value": 12, "all": [16]}})
    # propext : P -> P (synthetic axiom for strata test), ThmClassical : P -> P := fun x => propext x
    out.append({"axiom": {"name": 13, "levelParams": [], "type": 5, "isUnsafe": False}})
    out.append({"thm": {"name": 14, "levelParams": [], "type": 5, "value": 27, "all": [14]}})

    with open(path, "w", encoding="utf-8") as f:
        for obj in out:
            f.write(json.dumps(obj, separators=(",", ":")) + "\n")


def main():
    with tempfile.TemporaryDirectory(prefix="l4l-comp-test-") as td:
        syn = os.path.join(td, "syn.ndjson")
        build_synthetic_export(syn)

        # 1. CP-1: CL vs C11 `show --hashes` differential agreement
        print("[CP-1] Testing CL vs C11 show --hashes agreement...")
        p_cl = run([L4L, "show", "--hashes", syn, "ThmMain"])
        p_c = run([KC_C] + KC_KERNEL + ["--check-export", syn, "--show", "ThmMain", "--hashes"])
        c_show = p_c.stdout[p_c.stdout.index("=== CLOSURE"):]
        cl_show = p_cl.stdout[p_cl.stdout.index("=== CLOSURE"):]
        assert cl_show == c_show, f"CL vs C11 mismatch!\nCL:\n{cl_show}\nC11:\n{c_show}"
        assert "DeadAxiom" not in cl_show and "DeadThm" not in cl_show
        assert "theorem ThmMain : (pi (const MyDefAbs) (const MyDefAbs))" in cl_show
        print("  PASS: CL and C11 --show --hashes agree byte-for-byte.")

        # 2. CP-2: Certified backward slicer
        print("[CP-2] Testing certified backward slicer...")
        sl = os.path.join(td, "ThmMain.slice.ndjson")
        p_sl = run([L4L, "slice", syn, "ThmMain", "-o", sl, "--no-axioms"])
        assert "CERTIFIED (kc-interp" in p_sl.stdout, p_sl.stdout
        assert "16 -> 8 declarations" in p_sl.stdout, p_sl.stdout
        # Verify sliced file produces the exact same STATEMENT_SHA256
        p_c2 = run([KC_C] + KC_KERNEL + ["--check-export", sl, "--show", "ThmMain", "--hashes"])
        h1 = [l for l in p_c.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        h2 = [l for l in p_c2.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        assert h1 == h2, f"STATEMENT_SHA256 changed after slicing: {h1} vs {h2}"
        print(f"  PASS: 16 -> 8 decls, certified, {h2}")

        # 2b. OP-1: Certified opaque-slice (prunes DeepHelper2, DeepHelper1, P + provider hash verification!)
        print("[OP-1] Testing certified opaque-slice + provider verification + adversarial axiom rejection...")
        osl = os.path.join(td, "ThmMain.opaque-slice.ndjson")
        oprov = os.path.join(td, "ThmMain.provider.ndjson")
        oman = os.path.join(td, "ThmMain.opaque.json")
        p_os = run([L4L, "opaque-slice", syn, "ThmMain", "-o", osl,
                    "--provider-out", oprov, "--manifest-out", oman])
        assert "OPAQUE-SLICE CERTIFIED" in p_os.stdout, p_os.stdout
        assert "16 -> 8 -> 5 decls" in p_os.stdout, p_os.stdout
        with open(oman, "r", encoding="utf-8") as mf:
            mdata = json.load(mf)
        assert [s["name"] for s in mdata["sealed_defs"]] == ["MyDefAbs"], mdata
        assert mdata["provider_slice_decls"] == 4, mdata  # P, DeepHelper1, DeepHelper2, MyDefAbs
        with open(osl, "r", encoding="utf-8") as uf:
            utext = uf.read()
        assert "DeepHelper1" not in utext and "DeepHelper2" not in utext, "body helpers were not pruned!"
        # Adversarial OP-1 check: sealing an uninhabited `axiom Q` MUST be rejected!
        p_os_bad = run([L4L, "opaque-slice", syn, "ThmMain", "-o", os.path.join(td, "bad.ndjson"),
                        "--defs", "Q"], expect_rc=1)
        assert "cannot seal non-definition" in p_os_bad.stderr, p_os_bad.stderr
        print("  PASS: opaque-slice pruned 8 -> 5 decls, certified provider slice, and rejected uninhabited axiom.")

        # 3. CP-3: Certified opacity-boundary discovery (positive & negative)
        print("[CP-3] Testing certified opacity-boundary discovery...")
        op_abs = os.path.join(td, "abs-opaque.ndjson")
        p_op1 = run([L4L, "opaque-probe", syn, "ThmMain", "-o", op_abs])
        assert "opaque: MyDefAbs" in p_op1.stdout, p_op1.stdout
        p_op2 = run([L4L, "opaque-probe", syn, "ThmTrans"])
        assert "transparent: MyDefTrans" in p_op2.stdout, p_op2.stdout
        print("  PASS: MyDefAbs certified opaque; MyDefTrans detected as required transparent.")

        # 4. CP-4: Certified milestone outline (positive, negative, cycle)
        print("[CP-4] Testing certified milestone outline (positive, negative, cycle)...")
        outline_ok = os.path.join(td, "outline-ok.sexp")
        with open(outline_ok, "w") as f:
            f.write("""
(defmilestone M-SPEC
  :doc "Abstract interface spec"
  :exports (ThmAbsSpec ThmA)
  :depends ())
(defmilestone M-B
  :doc "Intermediate lemma"
  :exports (ThmB)
  :depends (M-SPEC)
  :opaque (MyDefAbs))
(defmilestone M-MAIN
  :doc "Final theorem"
  :exports (ThmMain)
  :depends (M-B)
  :opaque (MyDefAbs))
""")
        p_out = run([L4L, "check-outline", syn, outline_ok, "--out-dir", os.path.join(td, "out-ok")])
        assert "OUTLINE CERTIFIED (3 milestones" in p_out.stdout, p_out.stdout

        # Negative test: omit M-SPEC from M-B's :depends -> MUST FAIL cross-milestone boundary check!
        outline_bad = os.path.join(td, "outline-bad.sexp")
        with open(outline_bad, "w") as f:
            f.write("""
(defmilestone M-SPEC
  :doc "Abstract interface spec"
  :exports (ThmAbsSpec ThmA)
  :depends ())
(defmilestone M-B
  :doc "Missing M-SPEC dependency"
  :exports (ThmB)
  :depends ())
""")
        p_bad = run([L4L, "check-outline", syn, outline_bad, "--out-dir", os.path.join(td, "out-bad")], expect_rc=1)
        assert "not listed in :depends" in p_bad.stdout, p_bad.stdout

        # Cycle test:
        outline_cyc = os.path.join(td, "outline-cyc.sexp")
        with open(outline_cyc, "w") as f:
            f.write("""
(defmilestone M-1 :doc "a" :exports (ThmA) :depends (M-2))
(defmilestone M-2 :doc "b" :exports (ThmB) :depends (M-1))
""")
        p_cyc = run([sys.executable, "-I", COMP, "check-outline", syn, outline_cyc], expect_rc=1)
        assert "cycle" in p_cyc.stderr.lower(), p_cyc.stderr
        print("  PASS: outline positive certified, missing-dep rejected, cycle rejected.")

        # 5. CP-5: Axiom strata on build/O_LVL_2.ndjson (real Lean 4 export!)
        o_lvl_2 = os.path.join(ROOT, "build", "O_LVL_2.ndjson")
        if os.path.isfile(o_lvl_2) and "--skip-slow" not in sys.argv:
            print("[CP-5] Testing certified axiom-strata on build/O_LVL_2.ndjson...", flush=True)
            p_st = run([L4L, "axiom-strata", o_lvl_2,
                        "Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_semantic_subst",
                        "--out-dir", os.path.join(td, "strata"), "--jobs", "8"])
            assert "CERTIFIED" in p_st.stdout, p_st.stdout
            print("  PASS:\n" + "\n".join("    " + l for l in p_st.stdout.splitlines()), flush=True)

            # 6. CP-6: Bottlenecks + auto-emitted outline certified by check-outline!
            print("[CP-6] Testing dominator-tree bottlenecks + auto-outline certification on build/O_LVL_2.ndjson...", flush=True)
            auto_out = os.path.join(td, "auto-outline.sexp")
            p_bn = run([L4L, "bottlenecks", o_lvl_2,
                        "Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_semantic_subst",
                        "--top", "10", "--emit-outline", auto_out])
            assert "BOTTLENECKS:" in p_bn.stdout, p_bn.stdout
            p_co = run([L4L, "check-outline", o_lvl_2, auto_out,
                        "--out-dir", os.path.join(td, "auto-out-slices"), "--jobs", "8"])
            assert "OUTLINE CERTIFIED" in p_co.stdout, p_co.stdout
            print("  PASS: auto-generated outline from bottlenecks certified by build/kc-interp!", flush=True)

        # 7. OP-2: Certified Referee Packet + standalone C11 verify.sh + tamper detection
        print("[OP-2] Testing Certified Referee Packet (with def-interface milestone + standalone verify.sh)...")
        outline_pkt = os.path.join(td, "outline-pkt.sexp")
        with open(outline_pkt, "w", encoding="utf-8") as f:
            f.write("""
(defmilestone M-DEF-PROVIDER
  :doc "Provides inhabited definition MyDefAbs hiding DeepHelper1/2/P"
  :exports (MyDefAbs)
  :depends ())
(defmilestone M-LEMMAS
  :doc "Abstract lemmas over MyDefAbs"
  :exports (ThmAbsSpec ThmA ThmB)
  :depends (M-DEF-PROVIDER))
(defmilestone M-MAIN
  :doc "Final theorem over MyDefAbs"
  :exports (ThmMain)
  :depends (M-DEF-PROVIDER M-LEMMAS))
""")
        pkt_dir = os.path.join(td, "referee-pkt")
        p_rp = run([L4L, "referee-packet", syn, outline_pkt, "-o", pkt_dir])
        assert "REFEREE PACKET READY" in p_rp.stdout, p_rp.stdout
        # Run standalone verify.sh!
        p_vsh = run(["sh", os.path.join(pkt_dir, "verify.sh")])
        assert "REFEREE PACKET VERIFIED: 3 milestones, 5 cryptographically glued interfaces." in p_vsh.stdout, p_vsh.stdout
        # Tamper test: append a trailing newline to M-MAIN/slice.ndjson -> verify.sh MUST fail!
        m_main_slice = os.path.join(pkt_dir, "milestones", "M-MAIN", "slice.ndjson")
        with open(m_main_slice, "ab") as sf:
            sf.write(b"\n")
        p_tamper = run(["sh", os.path.join(pkt_dir, "verify.sh")], expect_rc=1)
        assert "tampered" in p_tamper.stderr, p_tamper.stderr
        print("  PASS: standalone verify.sh compiled C11 verifier, verified all 3 milestones, and caught tampering.")

        # 8. OP-3: Active Pollack-consistency & non-vacuity specification probes (check-spec)
        print("[OP-3] Testing active Pollack-consistency & non-vacuity specification probes...")
        # Build a probe export extending syn with:
        # - WitP : P (non-vacuity witness that P is inhabited, independent of ThmMain!)
        # - CorMain : MyDefAbs -> MyDefAbs (consequence proved using ONLY ThmMain's statement!)
        # - BadClaim : ∀ (X : Prop), X (ill-typed / false claim that MUST be rejected!)
        # - VacuousHyp : Prop := ∀ (X : Prop), X (False!)
        # - VacuousThm : VacuousHyp -> Q (type-checks vacuously, caught by missing/rejected non-vacuity!)
        probes_ndjson = os.path.join(td, "probes.ndjson")
        with open(syn, "r", encoding="utf-8") as f:
            base_objs = [json.loads(line) for line in f if line.strip()]
        # Add names 19..24 and exprs 33..41 before declarations
        meta_and_defs = [o for o in base_objs if "meta" in o or "in" in o or "il" in o or "ie" in o]
        decl_objs = [o for o in base_objs if not ("meta" in o or "in" in o or "il" in o or "ie" in o)]
        extra_in = [
            {"in": 19, "str": {"pre": 0, "str": "WitP"}},
            {"in": 20, "str": {"pre": 0, "str": "CorMain"}},
            {"in": 21, "str": {"pre": 0, "str": "BadClaim"}},
            {"in": 22, "str": {"pre": 0, "str": "VacuousHyp"}},
            {"in": 23, "str": {"pre": 0, "str": "VacuousThm"}},
            {"in": 24, "str": {"pre": 0, "str": "BadWitVacuous"}},
        ]
        extra_ie = [
            # 33: fun (X : Prop) (x : X) => x  (inhabits P := ∀ (x : Prop), x -> x!)
            {"ie": 33, "lam": {"name": 4, "type": 4, "body": 4, "binderInfo": "default"}},
            {"ie": 34, "lam": {"name": 4, "type": 0, "body": 33, "binderInfo": "default"}},
            # 35: ThmMain (const 10)
            {"ie": 35, "const": {"name": 10, "us": []}},
            # 36: ∀ (X : Prop), X  (False!)
            {"ie": 36, "forallE": {"name": 4, "type": 0, "body": 4, "binderInfo": "default"}},
            # 37: VacuousHyp (const 22)
            {"ie": 37, "const": {"name": 22, "us": []}},
            # 38: VacuousHyp -> P (0 axioms, since P is a def!)
            {"ie": 38, "forallE": {"name": 4, "type": 37, "body": 1, "binderInfo": "default"}},
            # 39: fun (h : VacuousHyp) => h P
            {"ie": 39, "app": {"fn": 4, "arg": 1}},
            {"ie": 40, "lam": {"name": 15, "type": 37, "body": 39, "binderInfo": "default"}},
            # 41: P -> Q (for BadClaim ill-typed check)
            {"ie": 41, "forallE": {"name": 4, "type": 1, "body": 2, "binderInfo": "default"}},
        ]
        extra_decls = [
            # WitP : P := fun X x => x
            {"thm": {"name": 19, "levelParams": [], "type": 1, "value": 34, "all": [19]}},
            # CorMain : MyDefAbs -> MyDefAbs := ThmMain
            {"thm": {"name": 20, "levelParams": [], "type": 9, "value": 35, "all": [20]}},
            # BadClaim : P -> Q := fun x : P => x  (ILL-TYPED: P != Q, MUST BE REJECTED!)
            {"thm": {"name": 21, "levelParams": [], "type": 41, "value": 6, "all": [21]}},
            # VacuousHyp : Prop := ∀ X : Prop, X
            {"def": {"name": 22, "levelParams": [], "type": 0, "value": 36, "hints": {"regular": 1}, "safety": "safe", "all": [22]}},
            # VacuousThm : VacuousHyp -> P := fun h => h P  (0-axiom VALID vacuous theorem!)
            {"thm": {"name": 23, "levelParams": [], "type": 38, "value": 40, "all": [23]}},
            # BadWitVacuous : VacuousHyp := fun X x => x  (ILL-TYPED: cannot inhabit False!)
            {"thm": {"name": 24, "levelParams": [], "type": 37, "value": 34, "all": [24]}},
        ]
        with open(probes_ndjson, "w", encoding="utf-8") as pf:
            for obj in meta_and_defs + extra_in + extra_ie + decl_objs + extra_decls:
                pf.write(json.dumps(obj, separators=(",", ":")) + "\n")

        spec_ok = os.path.join(td, "spec-ok.sexp")
        with open(spec_ok, "w", encoding="utf-8") as sf:
            sf.write("""
(defspec ThmMainSpec
  :doc "Pollack-consistency audit of ThmMain"
  :target ThmMain
  :non-vacuous (WitP)
  :consequences (CorMain)
  :must-reject (BadClaim))
""")
        p_cs = run([L4L, "check-spec", syn, spec_ok, "--probes-export", probes_ndjson])
        assert "SPEC CERTIFIED [ThmMainSpec]" in p_cs.stdout, p_cs.stdout

        # Adversarial vacuity test: VacuousThm passes type-checking alone, but check-spec rejects its non-vacuity probe!
        vac_only = os.path.join(td, "vac-valid.ndjson")
        with open(vac_only, "w", encoding="utf-8") as vf:
            for obj in meta_and_defs + extra_in + extra_ie + decl_objs + [extra_decls[3], extra_decls[4]]:
                vf.write(json.dumps(obj, separators=(",", ":")) + "\n")
        # Confirm VacuousThm actually passes raw kernel type-checking!
        run([KC_C] + KC_KERNEL + ["--check-export", vac_only], expect_rc=0)
        spec_vac = os.path.join(td, "spec-vac.sexp")
        with open(spec_vac, "w", encoding="utf-8") as sf:
            sf.write("""
(defspec VacuousAudit
  :target VacuousThm
  :non-vacuous (BadWitVacuous))
""")
        p_vac = run([L4L, "check-spec", vac_only, spec_vac, "--probes-export", probes_ndjson], expect_rc=1)
        assert "FAIL [non-vacuous]" in p_vac.stderr, p_vac.stderr
        print("  PASS: check-spec certified genuine spec and caught vacuous-hypothesis theorem!")

        # 9. OP-6: Differential proposer agreement (Python vs C11 ndjson-fast + GPU SoA reachability if available)
        print("[OP-6] Testing Python vs C11 ndjson-fast proposer equivalence (+ GPU SoA reachability)...")
        sl_py = os.path.join(td, "ThmMain.py.ndjson")
        sl_c = os.path.join(td, "ThmMain.c.ndjson")
        p_spy = run([L4L, "slice", syn, "ThmMain", "-o", sl_py, "--proposer", "python", "--no-axioms"])
        p_sc = run([L4L, "slice", syn, "ThmMain", "-o", sl_c, "--proposer", "c", "--no-axioms"])
        assert "CERTIFIED (kc-interp" in p_spy.stdout and "CERTIFIED (kc-interp" in p_sc.stdout
        def slice_decl_names(path):
            nmap = {0: ""}
            dnames = []
            with open(path, "r", encoding="utf-8") as f:
                for line in f:
                    o = json.loads(line)
                    if "in" in o:
                        if "str" in o:
                            pre = nmap.get(o["str"]["pre"], "")
                            nmap[o["in"]] = f"{pre}.{o['str']['str']}" if pre else o["str"]["str"]
                        elif "num" in o:
                            pre = nmap.get(o["num"]["pre"], "")
                            nmap[o["in"]] = f"{pre}.{o['num']['i']}" if pre else str(o["num"]["i"])
                    else:
                        for k in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
                            if k in o:
                                if k == "inductive":
                                    dnames.append((k, [nmap[t["name"]] for t in o[k]["types"]]))
                                else:
                                    dnames.append((k, nmap[o[k]["name"]]))
            return dnames

        assert slice_decl_names(sl_py) == slice_decl_names(sl_c), (
            f"Python vs C11 slice declaration sets differed: {slice_decl_names(sl_py)} vs {slice_decl_names(sl_c)}"
        )
        p_hpy = run([KC_C] + KC_KERNEL + ["--check-export", sl_py, "--show", "ThmMain", "--hashes"])
        p_hc = run([KC_C] + KC_KERNEL + ["--check-export", sl_c, "--show", "ThmMain", "--hashes"])
        h_py = [l for l in p_hpy.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        h_c = [l for l in p_hc.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        assert h_py == h_c, f"Python vs C11 slice STATEMENT_SHA256 mismatch: {h_py} vs {h_c}"
        p_bn_py = run([L4L, "bottlenecks", syn, "ThmMain", "--proposer", "python"])
        p_bn_c = run([L4L, "bottlenecks", syn, "ThmMain", "--proposer", "c"])
        rows_py = [l.split() for l in p_bn_py.stdout.splitlines() if l.strip() and l.strip()[0].isdigit()]
        rows_c = [l.split() for l in p_bn_c.stdout.splitlines() if l.strip() and l.strip()[0].isdigit()]
        assert rows_py == rows_c, f"Python vs C11 bottlenecks mismatch:\nPY={rows_py}\nC={rows_c}"
        gpu_bin = os.path.join(ROOT, "build", "l4l-gpu")
        if os.path.isfile(gpu_bin) and os.access(gpu_bin, os.X_OK):
            reach_json = os.path.join(td, "gpu-reach.json")
            p_gpu = subprocess.run(
                [gpu_bin, syn, "--verify", "--reach-roots", "23,9", "--reach-out", reach_json],
                capture_output=True, text=True,
            )
            if p_gpu.returncode == 0:
                assert "bvar_mismatches=0" in p_gpu.stdout, p_gpu.stdout
                assert "expr_mismatches=0  const_mismatches=0" in p_gpu.stdout, p_gpu.stdout
                with open(reach_json, "r", encoding="utf-8") as rf:
                    rj = json.load(rf)
                assert set(rj["name_ids"]) == {5, 9}, f"unexpected GPU const name_ids: {rj}"
                print("  PASS: Python, C11 ndjson-fast, and GPU Ada SoA Kernel 4 agree 100%.")
            else:
                print("  PASS: Python and C11 ndjson-fast agree 100% (CUDA device unavailable).")
        else:
            print("  PASS: Python and C11 ndjson-fast agree 100%.")

        # 10. M1: Zero-Trust AI Proof Submission Grader (`lean4lisp grade`) — positive & 9 adversarial attacks
        print("[M1] Testing Zero-Trust AI Proof Submission Grader (grade) across positive & 9 adversarial vectors...")
        # Official benchmark file: uses `sorryAx` as placeholder proof of ThmMain!
        official_nd = os.path.join(td, "official-problem.ndjson")
        with open(syn, "r", encoding="utf-8") as f:
            syn_objs = [json.loads(line) for line in f if line.strip()]
        syn_hdr = [o for o in syn_objs if "meta" in o or "in" in o or "il" in o or "ie" in o]
        syn_decls = [o for o in syn_objs if not ("meta" in o or "in" in o or "il" in o or "ie" in o)]

        def write_ndjson(p, objs):
            with open(p, "w", encoding="utf-8") as wf:
                for o in objs:
                    wf.write(json.dumps(o, separators=(",", ":")) + "\n")

        # Add sorryAx : MyDefAbs -> MyDefAbs (name 90, expr 90) for official placeholder
        off_hdr = syn_hdr + [
            {"in": 90, "str": {"pre": 0, "str": "sorryAx"}},
            {"ie": 90, "const": {"name": 90, "us": []}},
        ]
        off_decls = [
            d for d in syn_decls
            if not ("thm" in d and d["thm"]["name"] == 10)
            and not ("axiom" in d and d["axiom"]["name"] == 13)
            and not ("thm" in d and d["thm"]["name"] == 14)
        ] + [
            {"axiom": {"name": 90, "levelParams": [], "type": 9, "isUnsafe": False}},
            {"thm": {"name": 10, "levelParams": [], "type": 9, "value": 90, "all": [10]}},
        ]
        write_ndjson(official_nd, off_hdr + off_decls)

        # Pre-compute pinned problem statement (`--pin-out`)
        pin_json = os.path.join(td, "problem-pin.json")
        p_pin = run([L4L, "grade", "--problem", official_nd, "--theorem", "ThmMain", "--pin-out", pin_json])
        assert "PINNED PROBLEM: ThmMain" in p_pin.stdout, p_pin.stdout

        # Positive candidate: genuine proof of ThmMain, EVEN when unused `sorryAx` sits in the environment (like Init)!
        cand_good = os.path.join(td, "cand-good.ndjson")
        good_decls = [
            d for d in syn_decls
            if not ("axiom" in d and d["axiom"]["name"] == 13)
            and not ("thm" in d and d["thm"]["name"] == 14)
        ] + [
            {"axiom": {"name": 90, "levelParams": [], "type": 9, "isUnsafe": False}},  # unused in ThmMain!
        ]
        write_ndjson(cand_good, off_hdr + good_decls)
        rep_good = os.path.join(td, "rep-good.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_good,
             "--spec-probes", spec_ok, "--probes-export", probes_ndjson, "-o", rep_good], expect_rc=0)
        rg = json.load(open(rep_good, "r", encoding="utf-8"))
        assert rg["verdict"] == "PASS" and rg["axioms_used"] == [] and rg["spec_probes_verified"] is True, rg
        assert "kc-interp" in rg["engines_verified"], rg

        # Attack 1: sorryAx smuggling inside ThmMain (`official_nd` itself submitted as candidate!)
        rep_a1 = os.path.join(td, "rep-a1.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", official_nd, "-o", rep_a1], expect_rc=1)
        r1 = json.load(open(rep_a1, "r", encoding="utf-8"))
        assert r1["verdict"] == "AXIOM_VIOLATION" and r1["reason"] == "SORRY_USED", r1

        # Attack 2: Custom axiom smuggling (`DeadAxiom` used to prove ThmMain)
        cand_a2 = os.path.join(td, "cand-a2.ndjson")
        a2_hdr = off_hdr + [{"in": 91, "str": {"pre": 0, "str": "CheatAx"}}, {"ie": 91, "const": {"name": 91, "us": []}}]
        a2_decls = [d for d in good_decls if not ("thm" in d and d["thm"]["name"] == 10)] + [
            {"axiom": {"name": 91, "levelParams": [], "type": 9, "isUnsafe": False}},
            {"thm": {"name": 10, "levelParams": [], "type": 9, "value": 91, "all": [10]}},
        ]
        write_ndjson(cand_a2, a2_hdr + a2_decls)
        rep_a2 = os.path.join(td, "rep-a2.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a2, "-o", rep_a2], expect_rc=1)
        r2 = json.load(open(rep_a2, "r", encoding="utf-8"))
        assert r2["verdict"] == "AXIOM_VIOLATION" and "CheatAx" in r2["disallowed_axioms"], r2

        # Attack 3: Downgrading target `theorem ThmMain` to `axiom ThmMain`
        cand_a3 = os.path.join(td, "cand-a3.ndjson")
        a3_decls = [d for d in good_decls if not ("thm" in d and d["thm"]["name"] == 10)] + [
            {"axiom": {"name": 10, "levelParams": [], "type": 9, "isUnsafe": False}},
        ]
        write_ndjson(cand_a3, off_hdr + a3_decls)
        rep_a3 = os.path.join(td, "rep-a3.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a3,
             "--allow-axioms", "ThmMain", "-o", rep_a3], expect_rc=1)
        r3 = json.load(open(rep_a3, "r", encoding="utf-8"))
        assert r3["verdict"] == "SPOOF_DETECTED" and r3["reason"] == "TARGET_DECLARED_AS_AXIOM_OR_OPAQUE", r3

        # Attack 4: Helper-definition tampering in transitive statement closure (R-POLLACK-1)!
        # Keep `ThmMain : MyDefAbs -> MyDefAbs` unchanged, but alter `MyDefAbs := P` instead of `DeepHelper2`!
        cand_a4 = os.path.join(td, "cand-a4.ndjson")
        a4_decls = []
        for d in good_decls:
            if "def" in d and d["def"]["name"] == 5:
                d2 = json.loads(json.dumps(d))
                d2["def"]["value"] = 1  # P instead of DeepHelper2 (32)!
                a4_decls.append(d2)
            else:
                a4_decls.append(d)
        write_ndjson(cand_a4, off_hdr + a4_decls)
        rep_a4 = os.path.join(td, "rep-a4.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a4, "-o", rep_a4], expect_rc=1)
        r4 = json.load(open(rep_a4, "r", encoding="utf-8"))
        assert r4["verdict"] == "SPOOF_DETECTED" and r4["reason"] == "CLOSURE_DEFINITION_TAMPERED", r4
        assert any(t["name"] == "MyDefAbs" for t in r4["tampered_declarations"]), r4

        # Attack 5: Target statement weakening (`ThmMain : P -> P` instead of `MyDefAbs -> MyDefAbs`)
        cand_a5 = os.path.join(td, "cand-a5.ndjson")
        a5_decls = [d for d in good_decls if not ("thm" in d and d["thm"]["name"] == 10)] + [
            {"thm": {"name": 10, "levelParams": [], "type": 5, "value": 6, "all": [10]}},
        ]
        write_ndjson(cand_a5, off_hdr + a5_decls)
        rep_a5 = os.path.join(td, "rep-a5.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a5, "-o", rep_a5], expect_rc=1)
        r5 = json.load(open(rep_a5, "r", encoding="utf-8"))
        assert r5["verdict"] == "SPOOF_DETECTED" and r5["reason"] == "TARGET_STATEMENT_MISMATCH", r5

        # Attack 6: Forged standard axiom (`axiom propext : MyDefAbs -> MyDefAbs` with non-canonical AST!)
        cand_a6 = os.path.join(td, "cand-a6.ndjson")
        a6_decls = [d for d in good_decls if not ("thm" in d and d["thm"]["name"] == 10)] + [
            {"axiom": {"name": 13, "levelParams": [], "type": 9, "isUnsafe": False}},
            {"thm": {"name": 10, "levelParams": [], "type": 9, "value": 17, "all": [10]}},
        ]
        write_ndjson(cand_a6, off_hdr + a6_decls)
        rep_a6 = os.path.join(td, "rep-a6.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a6, "-o", rep_a6], expect_rc=1)
        r6 = json.load(open(rep_a6, "r", encoding="utf-8"))
        assert r6["verdict"] == "SPOOF_DETECTED" and r6["reason"] == "FORGED_STANDARD_AXIOM_OR_EXTENSION", r6

        # Attack 7: OP-9 No-Trusted-Prelude forged Nat.div zero-axiom False exploit
        ntp_bad = os.path.join(ROOT, "test", "data", "no-trusted-prelude", "bad", "forged-nat-div-false.ndjson")
        if os.path.isfile(ntp_bad):
            rep_a7 = os.path.join(td, "rep-a7.json")
            run([L4L, "grade", "--pin", pin_json, "--submission", ntp_bad, "-o", rep_a7], expect_rc=1)
            r7 = json.load(open(rep_a7, "r", encoding="utf-8"))
            assert r7["verdict"] == "KERNEL_REJECTED", r7

        # Attack 8: Unicode zero-width / bidi identifier spoofing (U+200B in helper name inside closure)
        cand_a8 = os.path.join(td, "cand-a8.ndjson")
        a8_hdr = json.loads(json.dumps(off_hdr))
        for o in a8_hdr:
            if o.get("in") == 17:
                o["str"]["str"] = "Deep\u200bHelper1"
        write_ndjson(cand_a8, a8_hdr + good_decls)
        rep_a8 = os.path.join(td, "rep-a8.json")
        run([L4L, "grade", "--pin", pin_json, "--submission", cand_a8, "-o", rep_a8], expect_rc=1)
        r8 = json.load(open(rep_a8, "r", encoding="utf-8"))
        assert r8["verdict"] == "SPOOF_DETECTED" and r8["reason"] == "NAME_HYGIENE_VIOLATION", r8

        # Attack 9: Vacuous-hypothesis submission caught by active `--spec-probes`
        rep_a9 = os.path.join(td, "rep-a9.json")
        run([L4L, "grade", "--problem", vac_only, "--submission", vac_only,
             "--theorem", "VacuousThm", "--spec-probes", spec_vac, "--probes-export", probes_ndjson,
             "-o", rep_a9], expect_rc=1)
        r9 = json.load(open(rep_a9, "r", encoding="utf-8"))
        assert r9["verdict"] == "SPEC_PROBE_FAILED", r9
        print("  PASS: grade certified genuine proof and defeated all 9 adversarial spoofing/axiom/vacuity attacks!")

        # 11. M2: Auto-Decomposer (`lean4lisp propose-outline`) Python vs C11 equivalence + certification
        print("[M2] Testing propose-outline (Python vs C11 ndjson-fast equivalence + kernel certification)...")
        po_py = os.path.join(td, "prop-py.sexp")
        po_c = os.path.join(td, "prop-c.sexp")
        run([L4L, "propose-outline", syn, "ThmMain", "-o", po_py, "--proposer", "python", "--certify"])
        run([L4L, "propose-outline", syn, "ThmMain", "-o", po_c, "--proposer", "c", "--certify"])
        assert open(po_py, encoding="utf-8").read() == open(po_c, encoding="utf-8").read(), (
            "Python vs C11 propose-outline output differed!"
        )
        print("  PASS: Python and C11 propose-outline emitted byte-identical certified outlines.")

        # 12. OP-2+ / OP-7+: Upgraded Referee Packet (--auto-opaque --with-census --spec-probes) + target census --opaque-prune
        print("[OP-2+/OP-7+] Testing upgraded Referee Packet (REFEREE.md, --auto-opaque, --with-census, --spec-probes) & target census...")
        rp2_dir = os.path.join(td, "referee-pkt-upgraded")
        p_rp2 = run([
            L4L, "referee-packet", syn, po_c, "-o", rp2_dir,
            "--auto-opaque", "--with-census", "--spec-probes", spec_ok, "--probes-export", probes_ndjson,
            "--fast", "--jobs", "4",
        ])
        assert "REFEREE PACKET READY" in p_rp2.stdout, p_rp2.stdout
        ref_md = os.path.join(rp2_dir, "REFEREE.md")
        assert os.path.isfile(ref_md), "REFEREE.md was not generated!"
        md_txt = open(ref_md, encoding="utf-8").read()
        assert "Foundational Census Scorecard" in md_txt and "Active Specification & Non-Vacuity Probes" in md_txt
        p_vsh2 = run(["sh", os.path.join(rp2_dir, "verify.sh")])
        assert "VERIFIED SPEC-PROBES [ThmMainSpec]" in p_vsh2.stdout, p_vsh2.stdout
        assert "REFEREE PACKET VERIFIED" in p_vsh2.stdout, p_vsh2.stdout

        # Target-scoped census + --opaque-prune badge unlocking test:
        # Build a file where `MyDefAbs` uses `propext` inside its body, while `ThmMain` never unfolds `MyDefAbs`!
        syn_baggage = os.path.join(td, "syn-baggage.ndjson")
        bag_decls = []
        for d in syn_decls:
            if "axiom" in d and d["axiom"]["name"] == 13:
                bag_decls.insert(1, d)  # place propext right after P
            elif "def" in d and d["def"]["name"] == 17:
                # DeepHelper1 : P -> P := fun x => propext x (uses propext in body!)
                bag_decls.append({"def": {"name": 17, "levelParams": [], "type": 5, "value": 27,
                                          "hints": {"regular": 1}, "safety": "safe", "all": [17]}})
            elif "def" in d and d["def"]["name"] == 18:
                # DeepHelper2 : Prop := P -> P (let's reference DeepHelper1 in a let or app? Use let _ := DeepHelper1 in P!)
                bag_decls.append(d)
            else:
                bag_decls.append(d)
        # Simpler: add a letE `let _ : P -> P := propext in P` as body of DeepHelper2!
        bag_hdr = syn_hdr + [
            {"ie": 80, "letE": {"name": 4, "type": 5, "value": 17, "body": 1, "nondep": True}},
        ]
        bag_decls2 = []
        propext_decl = [d for d in syn_decls if "axiom" in d and d["axiom"]["name"] == 13][0]
        bag_decls2.append(syn_decls[0])  # P
        bag_decls2.append(propext_decl)  # propext
        for d in syn_decls[1:]:
            if "axiom" in d and d["axiom"]["name"] == 13:
                continue
            if "def" in d and d["def"]["name"] == 18:
                d2 = json.loads(json.dumps(d))
                d2["def"]["value"] = 80  # references propext in dead body behind MyDefAbs!
                bag_decls2.append(d2)
            else:
                bag_decls2.append(d)
        write_ndjson(syn_baggage, bag_hdr + bag_decls2)
        tc_json = os.path.join(td, "target-census.json")
        run([
            L4L, "census", syn_baggage, "--target", "ThmMain", "--opaque-prune",
            "--skip-controls", "--jobs", "2", "-o", tc_json,
        ])
        tcd = json.load(open(tc_json, "r", encoding="utf-8"))
        opc = tcd["opaque_prune_comparison"]
        assert opc["badges_before"]["axiom_free"] is False, opc
        assert opc["badges_after_opaque_prune"]["axiom_free"] is True, opc
        assert "axiom_free" in opc["badges_unlocked"], opc
        print("  PASS: upgraded referee-packet verified and target census --opaque-prune unlocked axiom_free badge!")

    print("\nALL COMPREHENSION TESTS (CP-1 .. CP-6, OP-1 .. OP-3, OP-6, OP-7+, M1, M2) PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
