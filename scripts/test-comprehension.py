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

    # Declarations:
    # P : Prop := ∀ (x : Prop), x -> x (0 axioms!)
    out.append({"def": {"name": 1, "levelParams": [], "type": 0, "value": 30, "hints": {"regular": 1}, "safety": "safe", "all": [1]}})
    out.append({"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}})
    out.append({"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}})
    # DeadAxiom : Prop, DeadThm : P -> P
    out.append({"axiom": {"name": 11, "levelParams": [], "type": 0, "isUnsafe": False}})
    out.append({"thm": {"name": 12, "levelParams": [], "type": 5, "value": 6, "all": [12]}})
    # MyDefAbs : Prop := P  (never unfolded by ThmAbsSpec/ThmA/ThmB/ThmMain!)
    out.append({"def": {"name": 5, "levelParams": [], "type": 0, "value": 1, "hints": {"regular": 1}, "safety": "safe", "all": [5]}})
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
        assert "14 -> 6 declarations" in p_sl.stdout, p_sl.stdout
        # Verify sliced file produces the exact same STATEMENT_SHA256
        p_c2 = run([KC_C] + KC_KERNEL + ["--check-export", sl, "--show", "ThmMain", "--hashes"])
        h1 = [l for l in p_c.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        h2 = [l for l in p_c2.stdout.splitlines() if l.startswith("STATEMENT_SHA256:")][0]
        assert h1 == h2, f"STATEMENT_SHA256 changed after slicing: {h1} vs {h2}"
        print(f"  PASS: 14 -> 6 decls, certified, {h2}")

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
        if os.path.isfile(o_lvl_2):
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

    print("\nALL COMPREHENSION TESTS (CP-1 .. CP-6) PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
