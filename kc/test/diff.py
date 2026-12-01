"""kc/test/diff.py -- differential test of the three KC paths.

The paths are: the CL reference interpreter (kc/ref/interp.lisp), the Python
reference interpreter (kc/ref/interp.py) and the SBCL compiled path
(kc/compile.lisp).  For each test case, all three printed results
(calculus.md section 11) must be byte-identical.  If a case gives an expected
result, the results must also be equal to it.

Test cases come from the KC files in kc/test/programs and kc/test/reject.
A file states its cases in comment lines:
    ;;@include PATH                  also load PATH (relative to the repository)
    ;;@ [FUEL] (FN ARG...) [=> RESULT]
It also generates random closed programs (seeded, deterministic).

Usage: python3 -I kc/test/diff.py [--seed N] [--random N] [--keep DIR]
Exit status 0 iff every case agrees.
"""
import os
import random
import re
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
PY_INTERP = os.path.join(ROOT, "kc", "ref", "interp.py")
DEFAULT_FUEL = 1000000000


def split_call(text):
    """Split '(FN ARG...) rest' into (FN, ARGS-TEXT, rest)."""
    depth, i, in_str = 0, 0, False
    while i < len(text):
        c = text[i]
        if in_str:
            if c == "\\":
                i += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                break
        i += 1
    inner = text[1:i].strip()
    fn = inner.split(None, 1)[0]
    return fn, inner[len(fn):].strip(), text[i + 1:].strip()


def file_cases(path):
    includes, cases = [], []
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith(";;@include "):
                includes.append(os.path.join(ROOT, line.split(None, 1)[1].strip()))
            elif line.startswith(";;@ "):
                rest = line[4:].strip()
                m = re.match(r"(\d+)\s+(.*)$", rest)
                fuel = int(m.group(1)) if m else DEFAULT_FUEL
                if m:
                    rest = m.group(2)
                fn, args, tail = split_call(rest)
                expected = tail[2:].strip() if tail.startswith("=>") else None
                cases.append((fn, args, fuel, expected))
    files = includes + [path]
    return [("%s#%d:%s" % (os.path.relpath(path, ROOT), k, fn), files, fn, args, fuel, exp)
            for k, (fn, args, fuel, exp) in enumerate(cases)]


# ------------------------------------------------------------------
# Random closed programs over integers and lists.  They are not always
# well-behaved: TypeError, MatchFailure, abort and OutOfFuel results are
# compared too.  Fuel is always bounded, because (call w w) can loop.
LIBRARY = """
(define (len xs) (match xs ((Nil) 0) ((Cons h t) (+ 1 (len t)))))
(define (mapf f xs) (match xs ((Nil) (Nil)) ((Cons h t) (Cons (call f h) (mapf f t)))))
(define (foldl f acc xs) (match xs ((Nil) acc) ((Cons h t) (foldl f (call f acc h) t))))
(define (app xs ys) (match xs ((Nil) ys) ((Cons h t) (Cons h (app t ys)))))
(define (rev xs) (foldl (lambda (acc x) (Cons x acc)) (Nil) xs))
"""


class Gen:
    def __init__(self, rng):
        self.rng, self.n = rng, 0

    def fresh(self):
        self.n += 1
        return "v%d" % self.n

    def expr(self, d, scope):
        r = self.rng
        if d <= 0 or r.random() < 0.15:
            choices = ["int", "int", "nil"] + (["var", "var", "var"] if scope else [])
            k = r.choice(choices)
            if k == "int":
                return str(r.choice([0, 1, 2, 3, -1, 7, 10, -13, 2 ** 70, -(3 ** 45), r.randint(-100, 100)]))
            if k == "nil":
                return "(Nil)"
            return r.choice(scope)
        e = lambda: self.expr(d - 1, scope)
        k = r.randrange(22)
        if k < 3:
            return "(%s %s %s)" % (r.choice(["+", "-", "*", "div", "mod"]), e(), e())
        if k == 3:
            return "(%s %s %s)" % (r.choice(["<", "=", "equal"]), e(), e())
        if k == 4:
            return "(int? %s)" % e()
        if k == 5:
            return "(if %s %s %s)" % (self.cond(d - 1, scope), e(), e())
        if k == 6:
            x = self.fresh()
            return "(let %s %s %s)" % (x, e(), self.expr(d - 1, scope + [x]))
        if k == 7:
            x = self.fresh()
            return "(call (lambda (%s) %s) %s)" % (x, self.expr(d - 1, scope + [x]), e())
        if k == 8:
            return "(list %s)" % " ".join(e() for _ in range(r.randrange(4)))
        if k == 9:
            return "(Cons %s %s)" % (e(), e())
        if k == 10:
            h, t = self.fresh(), self.fresh()
            return "(match %s ((Nil) %s) ((Cons %s %s) %s))" % (e(), e(), h, t, self.expr(d - 1, scope + [h, t]))
        if k == 11:
            return "(match %s ((Cons a b) a) (_ %s))" % (e(), e()) if not scope else \
                   "(match %s ((True) %s) (_ %s))" % (e(), e(), e())
        if k == 12:
            return "(len %s)" % e()
        if k == 13:
            x = self.fresh()
            return "(mapf (lambda (%s) %s) %s)" % (x, self.expr(d - 1, scope + [x]), self.listy(d - 1, scope))
        if k == 14:
            a, x = self.fresh(), self.fresh()
            return "(foldl (lambda (%s %s) %s) %s %s)" % (a, x, self.expr(d - 1, scope + [a, x]), e(),
                                                       self.listy(d - 1, scope))
        if k == 15:
            return "(app %s %s)" % (self.listy(d - 1, scope), self.listy(d - 1, scope))
        if k == 16:
            return "(rev %s)" % self.listy(d - 1, scope)
        if k == 17:
            return "(abort %s %s)" % (r.choice(["(Nil)", "(True)", "1"]), e()) if r.random() < 0.3 else e()
        if k == 18:
            return "(%s %s %s)" % (r.choice(["and", "or"]), self.cond(d - 1, scope), self.cond(d - 1, scope))
        if k == 19:
            return "(cond (%s %s) (else %s))" % (self.cond(d - 1, scope), e(), e())
        if k == 20:
            return '"%s"' % "".join(r.choice('abλ\\"') .replace("\\", "\\\\").replace('"', '\\"')
                                     for _ in range(r.randrange(4)))
        x = self.fresh()
        return "(let* ((%s %s)) (call (lambda () %s)))" % (x, e(), self.expr(d - 1, scope + [x]))

    def cond(self, d, scope):
        if self.rng.random() < 0.95:
            return "(%s %s %s)" % (self.rng.choice(["<", "=", "equal"]), self.expr(d, scope), self.expr(d, scope))
        return self.expr(d, scope)

    def listy(self, d, scope):
        if self.rng.random() < 0.7:
            return "(list %s)" % " ".join(self.expr(d, scope) for _ in range(self.rng.randrange(5)))
        return self.expr(d, scope)


def random_cases(seed, count, outdir):
    cases = []
    for i in range(count):
        rng = random.Random(seed * 1000003 + i)
        body = Gen(rng).expr(rng.randrange(2, 7), [])
        path = os.path.join(outdir, "random-%d.kc" % i)
        with open(path, "w", encoding="utf-8") as f:
            f.write("; generated by kc/test/diff.py, seed %d case %d\n%s(define (main) %s)\n" % (seed, i, LIBRARY, body))
        fuel = rng.choice([5, 20, 100, 100000, 100000])
        cases.append(("random-%d" % i, [path], "main", "", fuel, None))
    return cases


def generated_cases(outdir):
    """Cases whose source must not pass through git: raw CR characters and a
    long string literal (deep nesting after desugaring, C-12)."""
    cr = os.path.join(outdir, "cr.kc")
    with open(cr, "w", encoding="utf-8", newline="") as f:
        f.write('; a lone CR does not end a comment\r(define (main) 1)\n(define (crlf) "x\r\ny")\n')
    deep = os.path.join(outdir, "longlit.kc")
    with open(deep, "w", encoding="utf-8", newline="") as f:
        f.write("(define (len xs) (match xs ((Nil) 0) ((Cons h t) (+ 1 (len t)))))\n"
                '(define (main) (len "%s"))\n' % ("a" * 30000))
    return [("gen-cr-main", [cr], "main", "", DEFAULT_FUEL, "(static-error)"),
            ("gen-crlf", [cr], "crlf", "", DEFAULT_FUEL, "(value (Cons 120 (Cons 13 (Cons 10 (Cons 121 (Nil))))))"),
            ("gen-longlit", [deep], "main", "", DEFAULT_FUEL, "(value 30000)")]


def run_python(files, fn, args, fuel):
    cmd = [sys.executable, "-I", PY_INTERP] + files + ["--call", fn, "--args", args, "--fuel", str(fuel)]
    return subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8").stdout.strip()


def main(argv):
    seed, count, keep = 1, 300, None
    i = 0
    while i < len(argv):
        if argv[i] == "--seed":
            seed = int(argv[i + 1])
        elif argv[i] == "--random":
            count = int(argv[i + 1])
        elif argv[i] == "--keep":
            keep = argv[i + 1]
        i += 2
    work = keep or tempfile.mkdtemp(prefix="kc-diff-")
    os.makedirs(work, exist_ok=True)
    cases = []
    for sub in ("programs", "reject"):
        d = os.path.join(ROOT, "kc", "test", sub)
        for name in sorted(os.listdir(d)):
            if name.endswith(".kc"):
                cases += file_cases(os.path.join(d, name))
    cases += generated_cases(work)
    cases += random_cases(seed, count, work)
    tsv, out = os.path.join(work, "cases.tsv"), os.path.join(work, "lisp-results.tsv")
    with open(tsv, "w", encoding="utf-8") as f:
        for cid, files, fn, args, fuel, _ in cases:
            f.write("\t".join([cid, "|".join(files), fn, args, str(fuel)]) + "\n")
    t0 = time.time()
    # The kernel program (kernel/*.kc) is compiled once per case; SBCL's
    # compiler needs more than the default heap for it since M2-LIT and
    # I-NESTED (the executable uses 4 GiB too).
    lisp = subprocess.run(["sbcl", "--dynamic-space-size", "4096", "--script",
                           os.path.join(ROOT, "kc", "test", "run-cases.lisp"), tsv, out],
                          capture_output=True, text=True)
    if lisp.returncode != 0:
        sys.stdout.write(lisp.stdout + lisp.stderr)
        print("FAIL: the Lisp runner failed")
        return 1
    t1 = time.time()
    lisp_results = {}
    with open(out, encoding="utf-8") as f:
        for line in f:
            cid, ref, comp = line.rstrip("\n").split("\t")
            lisp_results[cid] = (ref, comp)
    failures, counts = 0, {}
    for cid, files, fn, args, fuel, expected in cases:
        py = run_python(files, fn, args, fuel)
        ref, comp = lisp_results.get(cid, ("<missing>", "<missing>"))
        kind = py.split(" ", 1)[0].strip("()")
        counts[kind] = counts.get(kind, 0) + 1
        bad = not (py == ref == comp) or (expected is not None and py != expected)
        if bad:
            failures += 1
            print("FAIL %s\n  python:   %s\n  lisp-ref: %s\n  compiled: %s\n  expected: %s"
                  % (cid, py[:300], ref[:300], comp[:300], expected))
    print("kc-diff: %d cases (%s), %d random (seed %d), %d failures; lisp %.1fs, python %.1fs"
          % (len(cases), ", ".join("%s %d" % kv for kv in sorted(counts.items())), count, seed, failures,
             t1 - t0, time.time() - t1))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
