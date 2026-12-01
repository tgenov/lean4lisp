#!/usr/bin/env python3
"""scripts/mutants.py -- curated mutation testing of the kernel.

Each mutant weakens one kernel rule, or one check of the verdict layer or
the export reader.  The test suite must FAIL for every
mutant ("killed").  A surviving mutant shows a gap in the feedback loop.
Mutants are applied to a copy of the repository in a temporary directory;
the working tree is never modified.

Usage: python3 scripts/mutants.py [NAME-SUBSTRING]
"""
import os, shutil, subprocess, sys, tempfile

# (name, file, old text, new text)
MUTANTS = [
    ("app-skip-conv", "src/kernel/infer.lisp",
     "   (conv dom arg-type))", "   (where ignored arg-type))"),
    ("pi-imax-to-max", "src/kernel/infer.lisp",
     "(mk-sort (mk-imax u v)))", "(mk-sort (mk-max u v)))"),
    ("sort-no-succ", "src/kernel/infer.lisp",
     "(mk-sort (mk-succ u)))", "(mk-sort u))"),
    ("sort-no-scope-check", "src/kernel/infer.lisp",
     "((side-condition (level-well-scoped-p u)", "((side-condition t"),
    ("const-no-arity-check", "src/kernel/infer.lisp",
     "(side-condition (= (length ls) (length us))", "(side-condition t"),
    ("let-skip-conv", "src/kernel/infer.lisp",
     "   (conv x-type val-type)", "   (where ignored val-type)"),
    ("lam-skip-domain-sort", "src/kernel/infer.lisp",
     "  ((sort-of dom => u)\n   (fresh (y dom) named x)\n   (infer (open body y) => body-type))",
     "  ((where u nil)\n   (fresh (y dom) named x)\n   (infer (open body y) => body-type))"),
    ("theorem-not-prop", "src/kernel/decl.lisp",
     "(unless (level-equiv u (level-zero))", "(unless t"),
    ("decl-no-fresh-check", "src/kernel/decl.lisp",
     "(when (env-lookup env name)", "(when nil"),
    ("decl-no-closed-check", "src/kernel/decl.lisp",
     "(unless (expr-closed-p e)", "(unless t"),
    ("decl-no-fvar-check", "src/kernel/decl.lisp",
     "(when (expr-has-fvar e)", "(when nil"),
    ("decl-dup-uparams", "src/kernel/decl.lisp",
     "(unless (= (length us) (length (remove-duplicates us :test #'eq)))", "(unless t"),
    ("defeq-sort-ignores-levels", "src/kernel/defeq.lisp",
     "(with-rule (conv-sort) (level-equiv (sort-level a) (sort-level b))))\n    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))\n     (binder-defeq-p a b))\n    (t",
     "(with-rule (conv-sort) t))\n    ((or (and (lam-p a) (lam-p b)) (and (pi-p a) (pi-p b)))\n     (binder-defeq-p a b))\n    (t"),
    ("defeq-const-ignores-name", "src/kernel/defeq.lisp",
     "(and (eq (const-name a) (const-name b))", "(and t"),
    ("defeq-binder-skips-domain", "src/kernel/defeq.lisp",
     "(and (defeq-p (binder-type a) (binder-type b))", "(and t"),
    ("defeq-app-skips-args", "src/kernel/defeq.lisp",
     "(every #'defeq-p args-a args-b)", "t"),
    ("level-leq-ignores-offsets", "src/kernel/level.lisp",
     "(and hit (>= (cdr hit) (cdr e)))", "hit"),
    ("level-leq-ignores-constant", "src/kernel/level.lisp",
     "(and (<= (car a) (reduce #'max (cdr b) :key #'cdr :initial-value (car b)))", "(and t"),
    ("level-imax-always-max", "src/kernel/level.lisp",
     "(level-imax (if (%definitely-zero-p (level-imax-rhs l))\n                    (cons 0 nil)",
     "(level-imax (if nil\n                    (cons 0 nil)"),
    ("instantiate-no-lift", "src/kernel/expr.lisp",
     "(lift (svref vec (- i off)) off)", "(svref vec (- i off))"),
    # --- Milestone 2: proof irrelevance (SPEC §6.1 C-PROOF-IRREL) ---
    ("proof-irrel-no-prop-check", "src/kernel/defeq.lisp",
     "(and (sort-p s) (level-equiv (sort-level s) (level-zero)))", "(sort-p s)"),
    ("proof-irrel-syntactic-zero", "src/kernel/defeq.lisp",
     "(level-equiv (sort-level s) (level-zero))", "(level-zero-p (sort-level s))"),
    ("proof-irrel-no-type-check", "src/kernel/defeq.lisp",
     "(defeq-p ta (infer-type b))", "(progn (infer-type b) t)"),
    # --- Milestone 2: opaque constants and delta scope (D-OPAQUE, Q-3) ---
    ("opaque-unfolds", "src/kernel/reduce.lisp",
     "(when (and info (eq (constant-kind info) :definition))",
     "(when (and info (member (constant-kind info) '(:definition :opaque)))"),
    ("theorem-unfolds", "src/kernel/reduce.lisp",
     "(when (and info (eq (constant-kind info) :definition))",
     "(when (and info (member (constant-kind info) '(:definition :theorem)))"),
    ("opaque-skips-value-check", "src/kernel/decl.lisp",
     "(with-rule (decl-opaque)\n           (ensure-sort (infer-type type))\n           (check-expr value type))",
     "(with-rule (decl-opaque)\n           (ensure-sort (infer-type type)))"),
    ("opaque-skips-type-check", "src/kernel/decl.lisp",
     "(with-rule (decl-opaque)\n           (ensure-sort (infer-type type))",
     "(with-rule (decl-opaque)"),
    # --- Milestone 2: reducibility hints (SPEC §7.3) ---
    ("hint-any-shape", "src/kernel/decl.lisp",
     "(or (member hint '(nil :opaque :abbrev))", "(or t"),
    ("hint-on-any-kind", "src/kernel/decl.lisp",
     "(when (and (decl-hint decl) (not (eq kind :definition)))", "(when nil"),
    # --- Milestone 2: conversion cache (SOUNDNESS.md R-CACHE-1) ---
    ("cache-key-ignores-second-term", "src/kernel/defeq.lisp",
     "(cdr (assoc b (gethash a *defeq-cache*) :test #'eq))",
     "(cdr (first (gethash a *defeq-cache*)))"),
    ("cache-failure-stored-as-success", "src/kernel/defeq.lisp",
     "(%cache-put a b (if result :equal :unequal))", "(%cache-put a b :equal)"),
    # --- Milestone 2: DAG memoisation keys (ADR-010) ---
    ("lift-memo-ignores-cutoff", "src/kernel/expr.lisp",
     "(t (%memo (memo e c) (walk-node e c)))", "(t (%memo (memo e 0) (walk-node e c)))"),
    ("instantiate-memo-ignores-offset", "src/kernel/expr.lisp",
     "(t (mk-bvar (- i n))))))\n                     (t (%memo (memo e off) (walk-node e off)))",
     "(t (mk-bvar (- i n))))))\n                     (t (%memo (memo e 0) (walk-node e off)))"),
    ("abstract-memo-ignores-offset", "src/kernel/expr.lisp",
     "(mk-bvar off) e))\n                     (t (%memo (memo e off) (walk-node e off)))",
     "(mk-bvar off) e))\n                     (t (%memo (memo e 0) (walk-node e off)))"),
    ("expr-equal-memo-ignores-second-node", "src/kernel/expr.lisp",
     "(member b (gethash a memo) :test #'eq)", "(gethash a memo)"),
    ("verdict-unsupported-accepts", "src/shell/verdict.lisp",
     "(unsupported-construct (c) (%fail :unknown :unsupported decl \"~A\" c))",
     "(unsupported-construct (c) (%make-verdict :accepted :ok (decl-name decl) \"\" nil))"),
    ("verdict-pending-not-failed", "src/shell/verdict.lisp",
     "(setf (gethash n failed) t)", "(identity n)"),
    ("reader-allow-duplicate-index", "src/shell/export.lisp",
     "(when (nth-value 1 (gethash index table))", "(when nil"),
    ("reader-allow-extra-fields", "src/shell/export.lisp",
     "(unless (= (length pairs) (length spec))", "(unless t"),
    ("reader-unsafe-axiom-checked", "src/shell/export.lisp",
     "(if (getf r :unsafe)", "(if nil"),
    ("reader-any-major-version", "src/shell/export.lisp",
     "(= (ascii-digits-to-integer (first parts)) 3)", "t"),
    ("json-allow-duplicate-keys", "src/shell/json.lisp",
     "(when (assoc k pairs :test #'string=)", "(when nil"),
    ("verdict-allow-name-reuse", "src/shell/verdict.lisp",
     "(when (gethash (decl-name decl) failed)\n    (return-from check-one\n      (%fail :rejected", "(when nil\n    (return-from check-one\n      (%fail :rejected"),
    ("verdict-resource-rejects", "src/shell/verdict.lisp",
     "(resource-exhausted (c) (%fail :unknown :resource decl \"~A\" c))",
     "(resource-exhausted (c) (%fail :rejected :resource decl \"~A\" c))"),
    # --- KC kernel (kernel/*.kc).  Killed by test/test-kc-kernel.lisp: the
    # differential tests against the CL kernel, and the direct cases. ---
    ("kc-app-skip-conv", "kernel/infer.kc",
     "(seq (ensure-defeq s dom arg-type)", "(seq (True)"),
    ("kc-let-skip-conv", "kernel/infer.kc",
     "(ok (ensure-defeq s t val-type))", "(ok (True))"),
    ("kc-pi-imax-to-max", "kernel/infer.kc",
     "(Sort (IMax u v))", "(Sort (Max u v))"),
    ("kc-sort-no-succ", "kernel/infer.kc",
     "(Sort (Succ l))", "(Sort l)"),
    ("kc-sort-no-scope-check", "kernel/infer.kc",
     "(if (well-scoped? s l)", "(if (True)"),
    ("kc-const-no-arity-check", "kernel/infer.kc",
     "((not (= (length ls) (length us)))", "((False)"),
    ("kc-theorem-not-prop", "kernel/decl.kc",
     "(if (level-equiv u (Zero))\n           (check-value", "(if (True)\n           (check-value"),
    ("kc-decl-no-fresh-check", "kernel/decl.kc",
     "((Some c) (abort (Reject) \"the constant is already declared\"))", "((Some c) (True))"),
    ("kc-decl-no-closed-check", "kernel/decl.kc",
     "((not (bvars-below? e 0))", "((False)"),
    ("kc-decl-no-fvar-check", "kernel/decl.kc",
     "((has-fvar? e) (abort", "((False) (abort"),
    ("kc-decl-dup-uparams", "kernel/decl.kc",
     "((not (distinct? us))", "((False)"),
    ("kc-hint-any-shape", "kernel/decl.kc",
     "((HintRegular n) (and (int? n) (not (< n 0))))", "((HintRegular n) (True))"),
    ("kc-opaque-unfolds", "kernel/env.kc",
     "(match (constant-kind c) ((DefK) (True)) (_ (False))))",
     "(match (constant-kind c) ((DefK) (True)) ((OpaqueK) (True)) (_ (False))))"),
    ("kc-theorem-unfolds", "kernel/env.kc",
     "(match (constant-kind c) ((DefK) (True)) (_ (False))))",
     "(match (constant-kind c) ((DefK) (True)) ((ThmK) (True)) (_ (False))))"),
    ("kc-defeq-sort-ignores-levels", "kernel/defeq.kc",
     "((Sort v) (level-equiv u v))                ; C-SORT", "((Sort v) (True))"),
    ("kc-defeq-const-ignores-name", "kernel/defeq.kc",
     "((Const m ms) (and (equal n m) (levels-equiv? ls ms)))", "((Const m ms) (levels-equiv? ls ms))"),
    ("kc-defeq-binder-skips-domain", "kernel/defeq.kc",
     "(and (defeq s da db)", "(and (True)"),
    ("kc-defeq-app-skips-args", "kernel/defeq.kc",
     "(args-defeq? s xs ys)))))", "(True)))))"),
    ("kc-proof-irrel-no-prop-check", "kernel/defeq.kc",
     "(and (proposition? s ta)", "(and (True)"),
    ("kc-proof-irrel-syntactic-zero", "kernel/defeq.kc",
     "((Sort u) (level-equiv u (Zero)))", "((Sort u) (equal u (Zero)))"),
    ("kc-no-zeta-fvar", "kernel/reduce.kc",
     "((LocalDef t v) (Some v))", "((LocalDef t v) (None))"),
    ("kc-instantiate-wrong-offset", "kernel/subst.kc",
     "((Lam d b) (Lam (instantiate-at d v off) (instantiate-at b v (+ off 1))))",
     "((Lam d b) (Lam (instantiate-at d v off) (instantiate-at b v off)))"),
    ("kc-abstract-wrong-index", "kernel/subst.kc",
     "((FVar j) (if (= j k) (BVar off) e))", "((FVar j) (if (= j k) (BVar 0) e))"),
    ("kc-level-leq-ignores-offsets", "kernel/level.kc",
     "((Some m) (int<= k m))", "((Some m) (True))"),
    ("kc-tag-outoffuel-rejects", "src/shell/verdict.lisp",
     "(\"OutOfFuel\" . resource-exhausted)", "(\"OutOfFuel\" . kernel-rejection)"),
    ("certify-ignores-differences", "src/shell/verdict.lisp",
     "unless (and (eq (verdict-status v) (verdict-status r))",
     "unless (or t (eq (verdict-status v) (verdict-status r))"),
    ("kc-bridge-pi-as-lam", "src/shell/kc-bridge.lisp",
     "(pi (kc-value \"Pi\"", "(pi (kc-value \"Lam\""),
]

def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    only = sys.argv[1] if len(sys.argv) > 1 else ""
    survived = []
    for name, rel, old, new in MUTANTS:
        if only and only not in name:
            continue
        with tempfile.TemporaryDirectory() as tmp:
            dst = os.path.join(tmp, "repo")
            shutil.copytree(root, dst, ignore=shutil.ignore_patterns(".git", "build"))
            path = os.path.join(dst, rel)
            text = open(path, encoding="utf-8").read()
            if text.count(old) != 1:
                print(f"STALE   {name}: pattern found {text.count(old)} times in {rel}")
                survived.append(name)
                continue
            open(path, "w", encoding="utf-8").write(text.replace(old, new))
            env = dict(os.environ, L4L_SEED="1", L4L_CASES="100",
                       XDG_CACHE_HOME=os.path.join(tmp, "cache"))
            r = subprocess.run(["sbcl", "--script", "scripts/test.lisp"], cwd=dst,
                               env=env, capture_output=True, text=True, timeout=900)
            if r.returncode == 0:
                print(f"SURVIVED {name}")
                survived.append(name)
            else:
                print(f"killed   {name}")
    print(f"{len(survived)} surviving or stale mutants")
    sys.exit(1 if survived else 0)

if __name__ == "__main__":
    main()
