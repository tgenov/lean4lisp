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
