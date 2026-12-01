#!/usr/bin/env python3
"""scripts/probe-natops.py -- probe which Nat operations the official kernel
computes by name (doc/research/literals-v4.36.md).

Each generated export takes the small prelude of the arena test
bugs/nat-log2-not-native, adds a FAKE `Nat.op` with the right type (body
`fun a b => a`, or `Bool.false` for beq) and states

    t_op : Nat.op 6 3 = <the true result>  :=  Eq.refl _ <the true result>

The official kernel accepts it if and only if it computes Nat.op natively,
by name, instead of unfolding the fake body.

Usage:
  python3 -I scripts/probe-natops.py corpus/arena/good/bugs/nat-log2-not-native.ndjson OUTDIR [guard]
  for f in OUTDIR/op-*.ndjson; do
    elan run leanprover/lean4:v4.36.0 leanchecker --from-export "$f"; done

With the third argument `guard`, it writes the size-guard probes instead.
The base file is untrusted arena data; the script only reads it (run it with
python3 -I).  The generated files are derived from arena data: do not commit
them.
"""
import json, os, sys

base_path, outdir = sys.argv[1], sys.argv[2]
base = [json.loads(l) for l in open(base_path, encoding="utf-8")]
mx = {"in": 0, "il": 0, "ie": 0}
nm = {0: ""}
for d in base:
    for k in mx:
        if k in d:
            mx[k] = max(mx[k], d[k])
    if "in" in d:
        s = d.get("str") or d["num"]
        p = nm[s["pre"]]
        nm[d["in"]] = (p + "." if p else "") + str(s.get("str", s.get("i")))
idx = {v: k for k, v in nm.items()}


def run(op, args, native, typ="nat", tag=""):
    # Drop the existing definition of the op, if the prelude has one.
    out = [d for d in base if not ("def" in d and nm[d["def"]["name"]] == "Nat." + op)]
    c = dict(mx)

    def name(s):
        if s in idx and not s.startswith("Nat." + op) and s != "t_op":
            return idx[s]
        pre, _, last = s.rpartition(".")
        p = name(pre) if pre else 0
        c["in"] += 1
        out.append({"in": c["in"], "str": {"pre": p, "str": last}})
        return c["in"]

    def e(rec):
        c["ie"] += 1
        rec["ie"] = c["ie"]
        out.append(rec)
        return c["ie"]

    def pi(dom, body):
        return e({"forallE": {"binderInfo": "default", "name": an, "type": dom, "body": body}})

    def lam(dom, body):
        return e({"lam": {"binderInfo": "default", "name": an, "type": dom, "body": body}})

    nat = e({"const": {"name": idx["Nat"], "us": []}})
    boolc = e({"const": {"name": idx["Bool"], "us": []}})
    res = nat if typ == "nat" else boolc
    opn = name("Nat." + op)
    an = idx["a"] if "a" in idx else name("a")
    if len(args) == 1:
        t = pi(nat, res)
        v = lam(nat, e({"bvar": 0}))
    else:
        t = pi(nat, pi(nat, res))
        body = e({"bvar": 1}) if typ == "nat" else e({"const": {"name": idx["Bool.false"], "us": []}})
        v = lam(nat, lam(nat, body))
    out.append({"def": {"all": [opn], "hints": "abbrev", "levelParams": [], "name": opn,
                        "safety": "safe", "type": t, "value": v}})
    lhs = e({"const": {"name": opn, "us": []}})
    for a in args:
        lhs = e({"app": {"fn": lhs, "arg": e({"natVal": str(a)})}})
    if typ == "nat":
        rhs = e({"natVal": str(native)})
    else:
        rhs = e({"const": {"name": idx["Bool." + ("true" if native else "false")], "us": []}})
    c["il"] += 1
    one = c["il"]
    out.append({"il": one, "succ": 0})
    eq = e({"const": {"name": idx["Eq"], "us": [one]}})
    ty = e({"app": {"fn": e({"app": {"fn": e({"app": {"fn": eq, "arg": res}}), "arg": lhs}}), "arg": rhs}})
    refl = e({"const": {"name": idx["Eq.refl"], "us": [one]}})
    val = e({"app": {"fn": e({"app": {"fn": refl, "arg": res}}), "arg": rhs}})
    tn = name("t_op")
    out.append({"thm": {"all": [tn], "levelParams": [], "name": tn, "type": ty, "value": val}})
    with open(os.path.join(outdir, "op-%s%s.ndjson" % (op, tag)), "w", encoding="utf-8") as f:
        for d in out:
            f.write(json.dumps(d, ensure_ascii=False) + "\n")


if len(sys.argv) > 3 and sys.argv[3] == "guard":
    # The stated result is the value of the FAKE body: accepted means "not
    # computed natively".
    run("pow", [6, 2**24 + 1], 6, tag="-guard-above")
    run("pow", [6, 2**24], 6, tag="-guard-at")
    run("shiftLeft", [6, 2**24 + 1], 6, tag="-guard-above")
    run("shiftLeft", [6, 2**24], 6, tag="-guard-at")
    run("shiftLeft", [6, 2**64], 6, tag="-huge")
    sys.exit(0)

cases = {"add": 9, "sub": 3, "mul": 18, "div": 2, "mod": 0, "gcd": 3, "land": 2, "lor": 7,
         "xor": 5, "shiftLeft": 48, "shiftRight": 0, "pow": 216}
for op, r in cases.items():
    run(op, [6, 3], r)
run("log2", [8], 3)
run("pred", [8], 7)
run("sqrt", [16], 4)
run("beq", [6, 6], True, typ="bool")
run("ble", [3, 6], True, typ="bool")
