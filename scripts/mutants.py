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
     "((and (const-p a) (const-p b) (eq (const-name a) (const-name b))", "((and (const-p a) (const-p b)"),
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
     "(member (constant-kind info) '(:definition :theorem))",
     "(member (constant-kind info) '(:definition :theorem :opaque))"),
    # Q-3 revisited in M3: theorems unfold (SPEC §10 Q-3).
    ("theorem-does-not-unfold", "src/kernel/reduce.lisp",
     "(member (constant-kind info) '(:definition :theorem))",
     "(member (constant-kind info) '(:definition))"),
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
     "(dolist (n (pending-item-names item))\n    (setf (gethash n failed) (if (pending-item-unsafe item) :unsafe t)))",
     "(dolist (n (pending-item-names item))\n    (identity n))"),
    ("verdict-unsafe-dependency-not-rejected", "src/shell/verdict.lisp",
     "(remove-if-not (lambda (c) (eq (gethash c failed) :unsafe))", "(remove-if-not (lambda (c) (and c nil))"),
    ("reader-allow-duplicate-index", "src/shell/export.lisp",
     "(when (nth-value 1 (gethash index table))", "(when nil"),
    ("reader-allow-extra-fields", "src/shell/export.lisp",
     "(unless (= (length pairs) (length spec))", "(unless t"),
    ("reader-unsafe-axiom-checked", "src/shell/export.lisp",
     "(if (getf r :unsafe)", "(if nil"),
    ("reader-unsafe-opaque-checked", "src/shell/export.lisp",
     "(if (not (getf r :unsafe))", "(if t"),
    ("reader-any-major-version", "src/shell/export.lisp",
     "(= (ascii-digits-to-integer (first parts)) 3)", "t"),
    ("json-allow-duplicate-keys", "src/shell/json.lisp",
     "(when (assoc k pairs :test #'string=)", "(when nil"),
    ("verdict-allow-name-reuse", "src/shell/verdict.lisp",
     "(when reused", "(when nil"),
    # --- Milestone 3: inductive declarations (SPEC §7.7) ---
    ("ind-no-negative-occurrence-check", "src/kernel/inductive.lisp",
     "(when (%occurs-p (binder-type wt) (iw-names w))", "(when nil"),
    ("ind-no-universe-check", "src/kernel/inductive.lisp",
     "(unless (or (%level-zero-equiv-p (iw-level w)) (level<= s (iw-level w)))", "(unless t"),
    ("ind-k-claim-not-compared", "src/kernel/inductive.lisp",
     "(%claim= (format nil \"k of ~A\" n) (rec-claim-k rc) k)", "nil"),
    ("ind-k-ignores-fields", "src/kernel/inductive.lisp",
     "(null (cw-fields (first (itw-ctors (first types)))))", "t"),
    ("ind-k-ignores-prop", "src/kernel/inductive.lisp",
     "(and (%level-zero-equiv-p (iw-level w))\n           (= (length types) 1)", "(and t\n           (= (length types) 1)"),
    ("ind-rhs-not-compared", "src/kernel/inductive.lisp",
     "(%claimed-expr= (format nil \"the rhs of the rule ~A\" (%nm ctor))",
     "(list (format nil \"the rhs of the rule ~A\" (%nm ctor))"),
    ("ind-claim-not-type-checked", "src/kernel/inductive.lisp",
     "(unless (defeq-p (infer-type claimed) rule-type)", "(unless (progn rule-type t)"),
    ("ind-rec-type-not-compared", "src/kernel/inductive.lisp",
     "(%claimed-expr= (format nil \"the type of ~A\" n) (rec-claim-type rc) (gr-type g))", "nil"),
    ("ind-elim-always-large", "src/kernel/inductive.lisp",
     "(or (level<= (level-of-nat 1) (iw-level w))", "(or t"),
    ("ind-elim-ignores-data-fields", "src/kernel/inductive.lisp",
     "(or (%level-zero-equiv-p (ensure-sort (infer-type (fvar-type x))))", "(or t"),
    ("ind-elim-any-field-is-index", "src/kernel/inductive.lisp",
     "(member x result-args :test #'eq)))", "t))"),
    ("ind-mutual-levels-not-compared", "src/kernel/inductive.lisp",
     "(unless (level-equiv l level)", "(unless t"),
    ("ind-mutual-params-not-compared", "src/kernel/inductive.lisp",
     "(unless (defeq-p (binder-type wt) (fvar-type x))", "(unless t"),
    ("ind-ctor-params-not-compared", "src/kernel/inductive.lisp",
     "(unless (defeq-p (binder-type ty) (fvar-type x))", "(unless t"),
    ("ind-occurrence-params-not-checked", "src/kernel/inductive.lisp",
     "(unless (every #'expr-equal (subseq args 0 p) (iw-params w))", "(unless t"),
    ("ind-occurrence-levels-not-checked", "src/kernel/inductive.lisp",
     "(every #'level-equal levels (iw-level-args w)))", "t)"),
    ("ind-index-occurrence-allowed", "src/kernel/inductive.lisp",
     "(when (some (lambda (a) (%occurs-p a (iw-names w))) (nthcdr p args))", "(when nil"),
    ("ind-result-head-not-checked", "src/kernel/inductive.lisp",
     "(unless (and (const-p head) (eq (const-name head) (ind-type-spec-name (itw-spec tw))))",
     "(unless (const-p head)"),
    ("ind-fresh-not-checked", "src/kernel/inductive.lisp",
     "(when (env-lookup env n) (reject", "(when nil (reject"),
    ("ind-duplicates-allowed", "src/kernel/inductive.lisp",
     "(unless (= (length all) (length (remove-duplicates all :test #'eq)))", "(unless t"),
    ("ind-num-fields-not-compared", "src/kernel/inductive.lisp",
     "(%claim= (format nil \"numFields of ~A\" n) (ctor-claim-num-fields cc)",
     "(list (format nil \"numFields of ~A\" n) (ctor-claim-num-fields cc)"),
    ("ind-ctor-count-not-compared", "src/kernel/inductive.lisp",
     "(unless (= (length (inductive-claims-ctors claims)) (length all-ctors))", "(unless t"),
    ("ind-rec-name-not-checked", "src/kernel/inductive.lisp",
     "(remove (gr-name g) (inductive-claims-recs claims)\n                            :key #'rec-claim-name :test-not #'eq)",
     "(inductive-claims-recs claims)"),
    ("ind-is-rec-per-type", "src/kernel/inductive.lisp",
     "(setf (itw-is-rec tw) block-rec", "(setf (itw-is-rec tw) (and (some #'cw-rec-fields (itw-ctors tw)) t)"),
    ("structure-like-one-type-only", "src/kernel/env.lisp",
     "(not (inductive-val-is-rec iv))", "(not (inductive-val-is-rec iv)) (= (length (inductive-val-all iv)) 1)"),
    ("ind-is-rec-not-compared", "src/kernel/inductive.lisp",
     "(%claim= (format nil \"isRec of ~A\" n) (type-claim-is-rec tc) (itw-is-rec tw))", "nil"),
    # --- Milestone 3 stage 2: iota (SPEC §5.1 R-IOTA, R-IOTA-K) ---
    ("iota-disabled", "src/kernel/reduce.lisp",
     "(or (iota-reduce e) (quot-reduce e))", "(or nil (quot-reduce e))"),
    ("iota-k-no-index-check", "src/kernel/reduce.lisp",
     "(if (defeq-p (infer-type k) mtype) k major)", "k"),
    ("iota-k-disabled", "src/kernel/reduce.lisp",
     "(setf major (%k-major rv major)))", "(setf major major))"),
    ("iota-drops-extra-args", "src/kernel/reduce.lisp",
     "(nthcdr (1+ mi) args)", "nil"),
    ("iota-wrong-field-offset", "src/kernel/reduce.lisp",
     "(nthcdr p margs)", "margs"),
    # --- Milestone 3 stage 3: projections, structure eta, unit eta ---
    ("proj-no-prop-field-check", "src/kernel/infer.lisp",
     "(when (and prop (not (proposition-p field-type)))", "(when nil"),
    ("proj-no-dependent-data-check", "src/kernel/infer.lisp",
     "(when (and prop (plusp (expr-lbr (binder-body r)))", "(when (and nil"),
    ("proj-no-range-check", "src/kernel/infer.lisp",
     "(unless (< idx nf)", "(unless t"),
    ("proj-reduce-ignores-params", "src/kernel/reduce.lisp",
     "(nth (+ p (proj-index e)) args)", "(nth (proj-index e) args)"),
    ("proj-congruence-disabled", "src/kernel/defeq.lisp",
     "(with-rule (conv-proj) (defeq-p (proj-struct a) (proj-struct b)))", "nil"),
    ("proj-congruence-ignores-index", "src/kernel/defeq.lisp",
     "(= (proj-index a) (proj-index b))", "t"),
    ("eta-struct-disabled-left", "src/kernel/defeq.lisp",
     "((eta-struct-p a b) t)", "(nil t)"),
    ("eta-struct-disabled-right", "src/kernel/defeq.lisp",
     "((eta-struct-p b a) t)", "(nil t)"),
    ("eta-struct-for-propositions", "src/kernel/defeq.lisp",
     "(and (not (struct-instance-prop-p ty))", "(and t"),
    ("unit-eta-disabled", "src/kernel/defeq.lisp",
     "((unit-like-p a b) t)", "(nil t)"),
    ("unit-eta-ignores-fields", "src/kernel/defeq.lisp",
     "(zerop (constructor-val-num-fields (constant-extra cinfo)))", "t"),
    ("structure-like-allows-indices", "src/kernel/env.lisp",
     "(zerop (inductive-val-num-indices iv))", "t"),
    ("structure-like-allows-recursion", "src/kernel/env.lisp",
     "(not (inductive-val-is-rec iv))", "t"),
    ("iota-eta-disabled", "src/kernel/reduce.lisp",
     "(setf major (%struct-eta-major rv major)))", "(setf major major))"),
    ("iota-eta-for-propositions", "src/kernel/reduce.lisp",
     "(not (struct-instance-prop-p mtype)))", "t)"),
    # --- Milestone 3 stage 4: quotients (SPEC §7.6 Q-INIT, §5.1 R-QUOT) ---
    ("quot-type-not-compared", "src/kernel/quot.lisp",
     "(unless (expr-equal (quot-decl-type decl) (quot-fixed-type kind us))", "(unless t"),
    ("quot-name-not-checked", "src/kernel/quot.lisp",
     "(unless (eq name (quot-fixed-name kind))", "(unless t"),
    ("quot-eq-not-checked", "src/kernel/quot.lisp",
     "(%check-eq-shape env)", "nil"),
    ("quot-eq-type-not-checked", "src/kernel/quot.lisp",
     "(expr-equal (constant-type eq) (%mk-pis (list alpha a b) (mk-sort (level-zero))))", "t"),
    ("quot-level-count-not-checked", "src/kernel/quot.lisp",
     "(= (length us) (if (eq kind :lift) 2 1))", "t"),
    ("quot-type-not-inferred", "src/kernel/quot.lisp",
     "(ensure-sort (infer-type (quot-decl-type decl)))", "nil"),
    ("quot-reduce-disabled", "src/kernel/reduce.lisp",
     "(or (iota-reduce e) (quot-reduce e))", "(or (iota-reduce e) nil)"),
    ("quot-reduce-wrong-function", "src/kernel/reduce.lisp",
     "(mk-app (nth 3 args) (app-arg mk))", "(mk-app (nth 2 args) (app-arg mk))"),
    ("env-lookup-ignores-parent", "src/kernel/env.lisp",
     "(loop for e = env then (environment-parent e)", "(loop for e = env then nil"),
    ("verdict-resource-rejects", "src/shell/verdict.lisp",
     "(resource-exhausted (c) (%fail :unknown :resource decl \"~A\" c))",
     "(resource-exhausted (c) (%fail :rejected :resource decl \"~A\" c))"),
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
