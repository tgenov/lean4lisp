#!/usr/bin/env python3
"""scripts/mutate-decltt.py -- specification & bridge mutation testing (R-DECLTT-1).

Deletes one premise (or flips one semantic condition) of a rule in
`meta/proofs/DeclTT.lean` inside a temporary directory and requires:
  1. The mutated `DeclTT.lean` still type-checks on its own (valid spec mutant,
     not a syntax error).
  2. The bridge proof chain (`O_CORE`, `O_END_TO_END`, `DeclTTBridge`) FAILS
     to type-check ("killed").

If a mutated `DeclTT.lean` lets the entire bridge proof still compile
("SURVIVED"), then either the deleted premise is unneeded or `DeclTTBridge`
is vacuous at that point.

Requires `make meta-proofs-lean` to have built `build/*.olean` first.
Usage: python3 scripts/mutate-decltt.py [NAME-SUBSTRING]
"""
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile

LEAN_TOOLCHAIN = os.environ.get("LEAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")

# (name, old_text, new_text) in meta/proofs/DeclTT.lean
SPEC_MUTANTS = [
    # --- Typing rules (DeclHasType) ---
    ("decltt-t-sort-drop-wellscoped",
     "    | t_sort {E Δ : Val} {Γ : CtxData} {l : Val} :\n"
     "        DeclWellScoped Δ l →\n"
     "        DeclHasType E Δ Γ (Val.con \"Sort\" [l]) (Val.con \"Sort\" [Val.con \"Succ\" [l]])",
     "    | t_sort {E Δ : Val} {Γ : CtxData} {l : Val} :\n"
     "        DeclHasType E Δ Γ (Val.con \"Sort\" [l]) (Val.con \"Sort\" [Val.con \"Succ\" [l]])"),
    ("decltt-t-const-drop-arity",
     "        ls = encodeValList lsL → us = encodeValList usL → lsL.length = usL.length →\n"
     "        (∀ l ∈ lsL, DeclWellScoped Δ l) →",
     "        ls = encodeValList lsL → us = encodeValList usL →\n"
     "        (∀ l ∈ lsL, DeclWellScoped Δ l) →"),
    ("decltt-t-const-drop-level-scope",
     "        (∀ l ∈ lsL, DeclWellScoped Δ l) →\n"
     "        DeclZipPairs us ls subst →",
     "        DeclZipPairs us ls subst →"),
    ("decltt-t-pi-drop-dom-sort",
     "    | t_pi {E Δ : Val} {Γ : CtxData} {d b dt u ob bt v : Val} :\n"
     "        DeclHasType E Δ Γ d dt → DeclDefEq E Δ Γ dt (Val.con \"Sort\" [u]) →",
     "    | t_pi {E Δ : Val} {Γ : CtxData} {d b dt u ob bt v : Val} :\n"
     "        DeclHasType E Δ Γ d dt →"),
    ("decltt-t-lam-drop-dom-sort",
     "    | t_lam {E Δ : Val} {Γ : CtxData} {d b dt u ob bodyType absBT : Val} :\n"
     "        DeclHasType E Δ Γ d dt → DeclDefEq E Δ Γ dt (Val.con \"Sort\" [u]) →",
     "    | t_lam {E Δ : Val} {Γ : CtxData} {d b dt u ob bodyType absBT : Val} :\n"
     "        DeclHasType E Δ Γ d dt →"),
    ("decltt-t-app-drop-arg-conv",
     "        DeclHasType E Δ Γ a argType → DeclDefEq E Δ Γ dom argType →\n"
     "        DeclInstantiate cod a res →",
     "        DeclHasType E Δ Γ a argType →\n"
     "        DeclInstantiate cod a res →"),
    ("decltt-t-let-drop-val-conv",
     "        DeclHasType E Δ Γ v valType → DeclDefEq E Δ Γ t valType →\n"
     "        DeclOpenBody b Γ.depth ob →",
     "        DeclHasType E Δ Γ v valType →\n"
     "        DeclOpenBody b Γ.depth ob →"),
    ("decltt-t-proj-drop-field-bound",
     "        DeclCtorNumFields cinfo nf →\n"
     "        i < nf →\n"
     "        DeclConstUParams cinfo cus →",
     "        DeclCtorNumFields cinfo nf →\n"
     "        DeclConstUParams cinfo cus →"),
    ("decltt-t-proj-drop-projectable",
     "        DeclProjectable E sn\n"
     "          (Val.con \"InductiveK\" [Val.int p0, nidx, all, ctors, isRec, isRefl, lvl]) cinfo →\n"
     "        (args.length : Int) = p0 →",
     "        (args.length : Int) = p0 →"),
    ("decltt-t-natlit-drop-nat-shape",
     "    | t_natlit {E Δ : Val} {Γ : CtxData} {n : Val} :\n"
     "        DeclNatShapeOk E →\n"
     "        DeclHasType E Δ Γ (Val.con \"NatLit\" [n]) declNatTypeVal",
     "    | t_natlit {E Δ : Val} {Γ : CtxData} {n : Val} :\n"
     "        DeclHasType E Δ Γ (Val.con \"NatLit\" [n]) declNatTypeVal"),
    ("decltt-t-strlit-drop-str-shape",
     "    | t_strlit {E Δ : Val} {Γ : CtxData} {cs : Val} :\n"
     "        DeclStrShapeOk E →\n"
     "        DeclHasType E Δ Γ (Val.con \"StrLit\" [cs]) declStrTypeVal",
     "    | t_strlit {E Δ : Val} {Γ : CtxData} {cs : Val} :\n"
     "        DeclHasType E Δ Γ (Val.con \"StrLit\" [cs]) declStrTypeVal"),
    ("decltt-t-strlit32-drop-str-shape32",
     "    | t_strlit32 {E Δ : Val} {Γ : CtxData} {cs : Val} :\n"
     "        DeclStrShape32Ok E →\n"
     "        DeclHasType E Δ Γ (Val.con \"StrLit\" [cs]) declStrTypeVal",
     "    | t_strlit32 {E Δ : Val} {Γ : CtxData} {cs : Val} :\n"
     "        DeclHasType E Δ Γ (Val.con \"StrLit\" [cs]) declStrTypeVal"),
    ("decltt-t-bytearraylit-drop-shape",
     "    | t_bytearraylit {E Δ : Val} {Γ : CtxData} {bs : Val} :\n"
     "        DeclByteArrayShapeOk E →\n"
     "        DeclHasType E Δ Γ (Val.con \"ByteArrayLit\" [bs]) declByteArrayTypeVal",
     "    | t_bytearraylit {E Δ : Val} {Γ : CtxData} {bs : Val} :\n"
     "        DeclHasType E Δ Γ (Val.con \"ByteArrayLit\" [bs]) declByteArrayTypeVal"),

    # --- Reduction rules (DeclReduces) ---
    ("decltt-r-delta-drop-unfolds",
     "        DeclEnvLookup E name (some c) →\n"
     "        DeclUnfolds c →\n"
     "        DeclConstUParams c us →",
     "        DeclEnvLookup E name (some c) →\n"
     "        DeclConstUParams c us →"),
    ("decltt-r-proj-drop-field-bound",
     "        (wargs.length : Int) = np + nf →\n"
     "        i < nf → 0 ≤ np + i → wargs[(np + i).toNat]? = some r →",
     "        (wargs.length : Int) = np + nf →\n"
     "        0 ≤ np + i → wargs[(np + i).toNat]? = some r →"),
    ("decltt-r-quot-drop-qctor-check",
     "        DeclDefEq E Δ Γ m (applyArgs (Val.con \"Const\" [qc, qls]) margs) →\n"
     "        DeclLookupKind E qc (Val.con \"QuotK\" [Val.con \"QCtor\" []]) →",
     "        DeclDefEq E Δ Γ m (applyArgs (Val.con \"Const\" [qc, qls]) margs) →"),
    ("decltt-r-natop-drop-validated",
     "        DeclTypedConstIn E (declNatopName op) (declNatopTypeVal op) true →\n"
     "        (DeclConstValidated info ∨\n"
     "         ∃ xs, DeclEnvMode E (Val.con \"NatAssume\" [xs]) ∧\n"
     "               DeclMember (Val.con \"Ext\" [declNatopName op]) xs) →",
     "        DeclTypedConstIn E (declNatopName op) (declNatopTypeVal op) true →"),
    ("decltt-r-bytearray-size-drop-validated",
     "        DeclTypedConstIn E declNameByteArraySize\n"
     "          (Val.con \"Pi\" [declByteArrayTypeVal, declNatTypeVal]) true →\n"
     "        DeclConstValidated info →",
     "        DeclTypedConstIn E declNameByteArraySize\n"
     "          (Val.con \"Pi\" [declByteArrayTypeVal, declNatTypeVal]) true →"),
    ("decltt-r-bytearray-get-drop-uint8-validated",
     "        DeclConstValidated info →\n"
     "        DeclConstValidated uinfo →\n"
     "        DeclReduces E Δ Γ",
     "        DeclConstValidated info →\n"
     "        DeclReduces E Δ Γ"),

    # --- Conversion rules (DeclDefEq) ---
    ("decltt-c-proof-irrel-drop-zero",
     "        DeclDefEq E Δ Γ tta (Val.con \"Sort\" [u]) →\n"
     "        DeclLevelEquiv u (Val.con \"Zero\" []) →\n"
     "        DeclHasType E Δ Γ b tb →",
     "        DeclDefEq E Δ Γ tta (Val.con \"Sort\" [u]) →\n"
     "        DeclHasType E Δ Γ b tb →"),
    ("decltt-c-proof-irrel-flip-sort-succ",
     "        DeclDefEq E Δ Γ tta (Val.con \"Sort\" [u]) →\n"
     "        DeclLevelEquiv u (Val.con \"Zero\" []) →\n"
     "        DeclHasType E Δ Γ b tb →",
     "        DeclDefEq E Δ Γ tta (Val.con \"Sort\" [u]) →\n"
     "        DeclLevelEquiv u (Val.con \"Succ\" [Val.con \"Zero\" []]) →\n"
     "        DeclHasType E Δ Γ b tb →"),
    ("decltt-c-eta-drop-domain-conv",
     "        DeclDefEq E Δ Γ ft (Val.con \"Pi\" [fdom, fcod]) →\n"
     "        DeclDefEq E Δ Γ da fdom →\n"
     "        DeclOpenBody ba Γ.depth oa →",
     "        DeclDefEq E Δ Γ ft (Val.con \"Pi\" [fdom, fcod]) →\n"
     "        DeclOpenBody ba Γ.depth oa →"),
    ("decltt-c-eta-struct-drop-structure-like",
     "        DeclLookupKind E c (Val.con \"CtorK\" [sname, cidx, Val.int np, Val.int nf]) →\n"
     "        DeclStructureLike E sname k cinfo →\n"
     "        (args.length : Int) = np + nf →",
     "        DeclLookupKind E c (Val.con \"CtorK\" [sname, cidx, Val.int np, Val.int nf]) →\n"
     "        (args.length : Int) = np + nf →"),
    ("decltt-c-unit-drop-zero-fields",
     "        DeclStructureLike E n ind cinfo →\n"
     "        DeclCtorNumFields cinfo 0 →\n"
     "        DeclHasType E Δ Γ b tb → DeclDefEq E Δ Γ ta tb →",
     "        DeclStructureLike E n ind cinfo →\n"
     "        DeclHasType E Δ Γ b tb → DeclDefEq E Δ Γ ta tb →"),
    ("decltt-c-unit-flip-one-field",
     "        DeclStructureLike E n ind cinfo →\n"
     "        DeclCtorNumFields cinfo 0 →\n"
     "        DeclHasType E Δ Γ b tb → DeclDefEq E Δ Γ ta tb →",
     "        DeclStructureLike E n ind cinfo →\n"
     "        DeclCtorNumFields cinfo 1 →\n"
     "        DeclHasType E Δ Γ b tb → DeclDefEq E Δ Γ ta tb →"),
    ("decltt-r-iota-k-drop-index-conv",
     "        DeclHasType E Δ Γ kterm kt →\n"
     "        DeclDefEq E Δ Γ kt mtype →\n"
     "        DeclDefEq E Δ Γ m kterm",
     "        DeclHasType E Δ Γ kterm kt →\n"
     "        DeclDefEq E Δ Γ m kterm"),
    ("decltt-c-eta-struct-partial-drop-structure-like",
     "        DeclLookupKind E c (Val.con \"CtorK\" [sname, cidx, Val.int np, Val.int nf]) →\n"
     "        DeclStructureLike E sname k cinfo →\n"
     "        (args.length : Int) < np + nf →",
     "        DeclLookupKind E c (Val.con \"CtorK\" [sname, cidx, Val.int np, Val.int nf]) →\n"
     "        (args.length : Int) < np + nf →"),
    ("decltt-c-unit-like-drop-predicate",
     "        DeclHasType E Δ Γ a ta →\n"
     "        DeclUnitLikeTypeRel E Δ Γ ta →\n"
     "        DeclHasType E Δ Γ b tb →",
     "        DeclHasType E Δ Γ a ta →\n"
     "        DeclHasType E Δ Γ b tb →"),
]


def run_spec_mutant(args):
    root, name, old, new = args
    decltt_path = os.path.join(root, "meta", "proofs", "DeclTT.lean")
    text = open(decltt_path, encoding="utf-8").read()
    if text.count(old) != 1:
        return (name, "stale", f"pattern count = {text.count(old)}")
    mutated = text.replace(old, new, 1)

    with tempfile.TemporaryDirectory(prefix="l4l-decltt-mut-") as tmp:
        tmp_build = os.path.join(tmp, "build")
        os.makedirs(tmp_build)
        src_build = os.path.join(root, "build")
        # Symlink all prebuilt .olean files EXCEPT the 4 modules downstream of DeclTT.
        skip = {"DeclTT.olean", "O_CORE.olean", "O_END_TO_END.olean", "DeclTTBridge.olean"}
        for fname in os.listdir(src_build):
            if fname.endswith(".olean") and fname not in skip:
                os.symlink(os.path.join(src_build, fname), os.path.join(tmp_build, fname))

        mut_decltt = os.path.join(tmp, "DeclTT.lean")
        open(mut_decltt, "w", encoding="utf-8").write(mutated)
        env = dict(os.environ, LEAN_PATH=tmp_build)
        lean = ["elan", "run", LEAN_TOOLCHAIN, "lean"]

        # 1. Mutated DeclTT.lean must still compile on its own (valid spec mutant).
        r0 = subprocess.run(
            lean + ["-o", os.path.join(tmp_build, "DeclTT.olean"), mut_decltt],
            cwd=tmp, env=env, capture_output=True, text=True, timeout=180,
        )
        if r0.returncode != 0:
            return (name, "invalid-mutant", r0.stdout[-300:] + r0.stderr[-300:])

        # 2. Downstream bridge proof chain must FAIL to compile.
        chain = [
            ("O_CORE", os.path.join(root, "meta", "proofs", "O_CORE.lean")),
            ("O_END_TO_END", os.path.join(root, "meta", "proofs", "O_END_TO_END.lean")),
            ("DeclTTBridge", os.path.join(root, "meta", "proofs", "DeclTTBridge.lean")),
        ]
        for mod, src in chain:
            r = subprocess.run(
                lean + ["-o", os.path.join(tmp_build, f"{mod}.olean"), src],
                cwd=root, env=env, capture_output=True, text=True, timeout=300,
            )
            if r.returncode != 0:
                return (name, "killed", f"broken in {mod}")
        return (name, "survived", "DeclTTBridge compiled cleanly despite mutated DeclTT!")


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    need = ["KCBase.olean", "KCDefs.olean", "KCCoreSlice.olean", "KCModel.olean", "DeclTTBridge.olean"]
    missing = [f for f in need if not os.path.exists(os.path.join(root, "build", f))]
    if missing:
        print(f"error: missing prebuilt Lean oleans in build/: {missing}; run `make meta-proofs-lean` first",
              file=sys.stderr)
        sys.exit(2)

    filt = sys.argv[1] if len(sys.argv) > 1 else None
    jobs = max(1, int(os.environ.get("L4L_MUTANT_JOBS", "4")))
    work = [(root, n, o, nw) for (n, o, nw) in SPEC_MUTANTS if not filt or filt in n]
    failed = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
        for name, status, detail in ex.map(run_spec_mutant, work):
            if status == "killed":
                print(f"killed   {name} ({detail})", flush=True)
            else:
                print(f"{status.upper():8s} {name}: {detail}", flush=True)
                failed.append((name, status))
    print(f"{len(work) - len(failed)}/{len(work)} DeclTT spec mutants killed, {len(failed)} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
