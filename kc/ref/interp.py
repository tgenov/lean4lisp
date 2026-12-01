"""kc/ref/interp.py -- an independent reference interpreter for KC.

It implements doc/design/calculus.md sections 1-4 and the clarifications of
section 10, and prints results in the format of section 11.  It uses the
Python 3 standard library only and does not depend on Lisp.

Parts: (a) reader  (b) desugaring  (c) static check  (d) CEK machine
       (e) primitives  (f) printer  (g) command line.

Values: integer -> int; <C v1..vk> -> tuple (C, v1, .., vk) with C a str;
        closure -> Closure(params, body, env).
Environments are association lists: None or a tuple (name, value, rest).

Correspondence (section 7).  The machine has a control (an expression to
evaluate, or a value to return), an environment and a stack of frames.
  VAR    eval x              -> return env(x)
  INT    eval n              -> return n
  LAM    eval (lambda xs e)  -> return Closure(xs, e, env)
  CON, PRIM, GLOBAL, CALL, ABORT
         eval (h e1..ek)     -> push ARGS(h, done=(), todo=e1..ek, env)
         NEXT, todo e:rest   -> replace frame by ARGS(h, done, rest); eval e
         return v to ARGS    -> append v to done; NEXT
         NEXT, todo empty    -> pop; CON returns (C, v..); PRIM returns
                                prim(v..) or aborts; ABORT aborts (v1, v2);
                                GLOBAL charges fuel (C-9) and evals the body
                                in [xi -> vi]; CALL aborts (TypeError, v0) if
                                v0 is not a closure of arity k (CALLERR), else
                                charges fuel and evals the body in env'[xi -> vi]
  LET    eval (let x e1 e2)  -> push LET(x, e2, env); eval e1
         return v to LET     -> pop; eval e2 in env[x -> v]
  MATCH  eval (match e cl..) -> push MATCH(cl.., env); eval e
         return v to MATCH   -> pop; first matching clause: eval its body with
                                the bindings; none: abort (MatchFailure, v)
  An abort discards every frame (the implicit abort companion of each rule).
Strategies (section 7, ADR-016), part (h): S-1 hash-consing (equal values
are usually the same object; equal and the closure scan use that) and S-2
define-memo (a table from the complete argument tuple, compared with
kc_equal, to the value, for one run).  Both are invisible.
"""
import sys
import threading
import time

DEFAULT_FUEL = 1000000000                       # C-9
DIGITS = set("0123456789")
SYMBOL_CHARS = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_!?*<>=+-") | DIGITS
WHITESPACE = set(" \t\n\r\f")
BUILTIN = """(data Bool (False) (True)) (data List (Nil) (Cons head tail))
             (data Fault (TypeError) (MatchFailure) (OutOfFuel))"""
PRIMS = {"+": 2, "-": 2, "*": 2, "div": 2, "mod": 2, "<": 2, "=": 2, "equal": 2, "int?": 1}
KEYWORDS = ["data", "define", "define-memo", "lambda", "call", "let", "match", "abort",
            "if", "let*", "and", "or", "cond", "else", "list", "_"]

class KCError(Exception):
    """A read, desugaring or static-check error: the run does not start."""

class Sym(str):
    """A symbol of the source text.  A string literal is a Str, not a Sym."""

class Str:
    def __init__(self, text):
        self.text = text

class Closure:
    def __init__(self, params, body, env):
        self.params, self.body, self.env = params, body, env

def fail(msg):
    raise KCError("KC static error: " + msg)

# (a) Reader: the token grammar of C-1.  An explicit stack builds the lists.
def read_source(text):
    i, n, stack, top = 0, len(text), [], []
    while i < n:
        c = text[i]
        if c in WHITESPACE: i += 1
        elif c == ";":
            while i < n and text[i] != "\n": i += 1
        elif c == "(":
            stack.append(top)
            top, i = [], i + 1
        elif c == ")":
            if not stack: fail("unbalanced )")
            done, top, i = top, stack.pop(), i + 1
            top.append(done)
        elif c == '"':
            i, chars = i + 1, []
            while True:
                if i >= n: fail("unterminated string")
                if text[i] == '"': break
                if text[i] == "\\":
                    if i + 1 >= n or text[i + 1] not in '"\\': fail("bad string escape")
                    i += 1
                chars.append(text[i])
                i += 1
            top.append(Str("".join(chars)))
            i += 1
        elif c in SYMBOL_CHARS:
            j = i
            while j < n and text[j] in SYMBOL_CHARS: j += 1
            top.append(token(text[i:j]))
            i = j
        else: fail("character %r is not allowed" % c)
    if stack: fail("unbalanced (")
    return top

def token(tok):
    digits = tok[1:] if tok[0] == "-" else tok
    if digits and all(ch in DIGITS for ch in digits): return int(tok)
    if tok[0] in DIGITS or (len(tok) > 1 and tok[0] in "+-" and tok[1] in DIGITS): fail("bad token " + tok)
    return Sym(tok)

# (b) Desugaring: the derived forms of section 2, and nothing else.
def is_sym(x):
    return isinstance(x, Sym)

def head_is(e, name):
    return isinstance(e, list) and len(e) > 0 and is_sym(e[0]) and e[0] == name

def desugar(e):
    if isinstance(e, Str): return desugar([Sym("list")] + [ord(ch) for ch in e.text])
    if not isinstance(e, list) or not e: return e
    args, n, S = e[1:], len(e) - 1, Sym
    def need(k):
        if n != k: fail("%s needs %d arguments" % (e[0], k))
        return True
    if head_is(e, "if") and need(3):
        return desugar([S("match"), args[0], [[S("True")], args[1]], [[S("False")], args[2]]])
    if head_is(e, "and") and need(2):
        return desugar([S("if"), args[0], args[1], [S("False")]])
    if head_is(e, "or") and need(2):
        return desugar([S("if"), args[0], [S("True")], args[1]])
    if head_is(e, "let*"):
        need(2)
        bs = args[0]
        if bs == []: return desugar(args[1])
        if isinstance(bs, list) and isinstance(bs[0], list) and len(bs[0]) == 2:
            return desugar([S("let"), bs[0][0], bs[0][1], [S("let*"), bs[1:], args[1]]])
        fail("bad let* bindings")
    if head_is(e, "cond"):
        c = args[0] if n >= 1 else None
        if not (isinstance(c, list) and len(c) == 2): fail("bad cond clause")
        if head_is(c, "else"):
            if n == 1: return desugar(c[1])
            fail("else must be last")
        if n == 1: fail("cond must end with else")
        return desugar([S("if"), c[0], c[1], [S("cond")] + args[1:]])
    if head_is(e, "list"):
        acc = [S("Nil")]
        for x in reversed([desugar(a) for a in args]):
            acc = [S("Cons"), x, acc]
        return acc
    if head_is(e, "lambda") and n == 2: return [e[0], args[0], desugar(args[1])]
    if head_is(e, "let") and n == 3: return [e[0], args[0], desugar(args[1]), desugar(args[2])]
    if head_is(e, "match") and n >= 1:
        return [e[0], desugar(args[0])] + [[c[0], desugar(c[1])] if isinstance(c, list) and len(c) == 2
                                           else c for c in args[1:]]
    return [e[0]] + [desugar(a) for a in args]

# (c) Static check.  A program maps a name to an entry:
#   ("keyword",) ("prim", k) ("type",) ("ctor", k) ("global", params, body)
# check_expr returns a core node:
#   ("int", n) ("var", x) ("con", C, args) ("global", g, args) ("prim", p, args)
#   ("lam", xs, e) ("call", None, args) ("let", x, e1, e2) ("abort", None, args)
#   ("match", e, clauses), clause = (C, xs, e) or (None, None, e) for the default
def check_var(prog, x):
    if not is_sym(x) or x in prog: fail("%r cannot be a variable" % (x,))
    return x

def check_params(prog, xs):
    if not isinstance(xs, list): fail("bad parameter list")
    for i, x in enumerate(xs):
        check_var(prog, x)
        if x in xs[i + 1:]: fail("%s occurs twice" % x)
    return xs

def check_expr(prog, e, scope):
    if isinstance(e, int): return ("int", e)
    if is_sym(e):
        if e in scope: return ("var", e)
        fail("unbound variable " + e)
    if not isinstance(e, list) or not e or not is_sym(e[0]): fail("not an expression")
    h, args, n = e[0], e[1:], len(e) - 1
    kind = prog.get(h, ("none",))
    def need(k):
        if n != k: fail("%s needs %d arguments" % (h, k))
        return True
    def subs(xs):
        return [check_expr(prog, x, scope) for x in xs]
    if kind[0] == "ctor" and need(kind[1]):
        return ("con", str(h), subs(args))
    if kind[0] in ("global", "prim") and need(len(kind[1]) if kind[0] == "global" else kind[1]):
        return (kind[0], h, subs(args))
    if kind[0] != "keyword": fail("%s is not a constructor or function" % h)
    if h == "lambda":
        need(2)
        xs = check_params(prog, args[0])
        return ("lam", xs, check_expr(prog, args[1], xs + scope))
    if h == "call":
        if n < 1: fail("call needs a function")
        return ("call", None, subs(args))
    if h == "let":
        need(3)
        x = check_var(prog, args[0])
        return ("let", x, check_expr(prog, args[1], scope), check_expr(prog, args[2], [x] + scope))
    if h == "abort" and need(2):
        return ("abort", None, subs(args))
    if h == "match":
        if n < 1: fail("match needs an expression")
        return ("match", check_expr(prog, args[0], scope), [check_clause(prog, c, scope) for c in args[1:]])
    fail("%s is not allowed here" % h)

def check_clause(prog, c, scope):
    if not (isinstance(c, list) and len(c) == 2): fail("bad clause")
    pat = c[0]
    if is_sym(pat) and pat == "_": return (None, None, check_expr(prog, c[1], scope))
    if isinstance(pat, list) and pat and is_sym(pat[0]) and prog.get(pat[0], ("none",))[0] == "ctor":
        xs = check_params(prog, pat[1:])
        if len(xs) != prog[pat[0]][1]: fail("bad arity in pattern")
        return (str(pat[0]), xs, check_expr(prog, c[1], xs + scope))
    fail("bad pattern")

def declare(prog, s, info):
    if not is_sym(s): fail("bad name")
    if s in prog: fail("%s is declared twice" % s)
    prog[s] = info

def declare_decl(prog, d):
    """Pass 1: enter the names of declaration d."""
    if head_is(d, "data") and len(d) >= 3:
        declare(prog, d[1], ("type",))
        for c in d[2:]:
            if not (isinstance(c, list) and c and all(is_sym(x) for x in c)): fail("bad constructor")
            if len(set(c[1:])) != len(c) - 1: fail("field twice")
            declare(prog, c[0], ("ctor", len(c) - 1))
    elif (head_is(d, "define") or head_is(d, "define-memo")) and len(d) == 3 and isinstance(d[1], list) and d[1]:
        declare(prog, d[1][0], ("global", d[1][1:], d[2], head_is(d, "define-memo")))
    else: fail("bad declaration")

def load_program(paths):
    prog = {Sym(k): ("keyword",) for k in KEYWORDS}
    prog.update({Sym(p): ("prim", k) for p, k in PRIMS.items()})
    decls = read_source(BUILTIN)
    for p in paths:
        with open(p, encoding="utf-8", newline="") as f:     # no newline translation
            decls += read_source(f.read())
    for d in decls:
        declare_decl(prog, d)
    for g, info in list(prog.items()):              # pass 2: check bodies
        if info[0] == "global":
            xs = check_params(prog, info[1])
            prog[g] = ("global", xs, check_expr(prog, desugar(info[2]), xs), info[3])
    return prog

def parse_values(prog, text):
    """C-11: argument values written as closed constant expressions."""
    def const(node):
        if node[0] == "int": return node[1]
        if node[0] == "con": return (node[1],) + tuple(const(a) for a in node[2])
        fail("an argument must be a constant value")
    return [const(check_expr(prog, desugar(f), [])) for f in read_source(text)]

# (d) The CEK machine.
def kc_list(items):
    acc = ("Nil",)
    for x in reversed(items):
        acc = ("Cons", x, acc)
    return acc

def bind(xs, vs, env):
    for x, v in zip(xs, vs):
        env = (x, v, env)
    return env

def lookup(x, env):
    while env[0] != x: env = env[2]
    return env[1]

OUT_OF_FUEL = ("abort", ("OutOfFuel",), 0)

def machine(prog, ctl, env, fuel):
    """Evaluate core expression ctl in env with fuel; return ("value", v) or ("abort", t, p)."""
    mode, val, stack = "eval", None, []
    while True:
        if mode == "eval":
            k = ctl[0]
            if k == "int": val, mode = ctl[1], "ret"
            elif k == "var": val, mode = lookup(ctl[1], env), "ret"
            elif k == "lam": val, mode = Closure(ctl[1], ctl[2], env), "ret"
            elif k == "let": stack.append(("let", ctl[1], ctl[3], env)); ctl = ctl[2]
            elif k == "match": stack.append(("match", ctl[2], env)); ctl = ctl[1]
            else: stack.append(("args", ctl, (), ctl[2], env)); mode = "next"
        elif mode == "next":
            _, node, vals, todo, fenv = stack[-1]
            if todo:
                stack[-1] = ("args", node, vals, todo[1:], fenv)
                ctl, env, mode = todo[0], fenv, "eval"
                continue
            stack.pop()
            k = node[0]
            if k == "con": val, mode = hc((node[1],) + vals), "ret"
            elif k == "prim":
                r = apply_prim(node[1], list(vals))
                if r[0] == "abort": return r
                val, mode = r[1], "ret"
            elif k == "abort": return ("abort", vals[0], vals[1])
            elif k == "global":
                if fuel <= 0: return OUT_OF_FUEL
                fuel, d = fuel - 1, prog[node[1]]
                hit, h = memo_find(node[1], vals) if d[3] else (None, None)
                if hit is not None:                         # S-2 hit
                    val, mode = hit[2], "ret"
                    continue
                if h is not None: stack.append(("memo", node[1], vals, h))
                ctl, env, mode = d[2], bind(d[1], vals, None), "eval"
            else:                                           # call
                f, xs = vals[0], vals[1:]
                if not (isinstance(f, Closure) and len(f.params) == len(xs)):
                    return ("abort", ("TypeError",), f)
                if fuel <= 0: return OUT_OF_FUEL
                fuel, ctl, env, mode = fuel - 1, f.body, bind(f.params, xs, f.env), "eval"
        else:                                               # ret
            if not stack: return ("value", val)
            fr = stack[-1]
            if fr[0] == "args":
                stack[-1], mode = ("args", fr[1], fr[2] + (val,), fr[3], fr[4]), "next"
                continue
            stack.pop()
            if fr[0] == "memo": memo_store(fr[1], fr[2], fr[3], val)
            elif fr[0] == "let": ctl, env, mode = fr[2], (fr[1], val, fr[3]), "eval"
            else:
                for c in fr[1]:
                    if c[0] is None or (isinstance(val, tuple) and val[0] == c[0]): break
                else: return ("abort", ("MatchFailure",), val)
                ctl, mode = c[2], "eval"
                env = fr[2] if c[0] is None else bind(c[1], val[1:], fr[2])

def run(prog, name, args, fuel=DEFAULT_FUEL):
    """Call global function name on args.  The entry call is a GLOBAL step (C-9)."""
    d = prog.get(Sym(name))
    if not (d and d[0] == "global" and len(d[1]) == len(args)): fail("bad entry call %s/%d" % (name, len(args)))
    memo_clear()
    if fuel <= 0: return OUT_OF_FUEL
    return machine(prog, d[2], bind(d[1], [hc_value(a) for a in args], None), fuel - 1)

# (e) Primitives (section 3, C-7, C-8).  Work lists, no recursion (C-12).
def is_int(v):
    return type(v) is int

def has_closure(v):
    return type(v) is not int and info(v)[1]

def kc_equal(a, b):
    """S-1: an identical pair is equal (no closure inside: scanned first,
    C-8); a pair with different structural hashes is not; a pair already
    compared in this call is not compared again."""
    todo, seen = [(a, b)], set()
    while todo:
        x, y = todo.pop()
        if x is y: continue
        if is_int(x):
            if not (is_int(y) and x == y): return False
        elif not (isinstance(y, tuple) and len(x) == len(y) and x[0] == y[0]
                  and info(x)[0] == info(y)[0]): return False
        elif (id(x), id(y)) not in seen:
            seen.add((id(x), id(y)))
            todo.extend(zip(x[1:], y[1:]))
    return True

ARITH = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
         "<": lambda a, b: ("True",) if a < b else ("False",),
         "=": lambda a, b: ("True",) if a == b else ("False",),
         "div": lambda a, b: a // b, "mod": lambda a, b: a % b}   # floor division and remainder

def apply_prim(p, vals):
    if p == "int?": return ("value", ("True",) if is_int(vals[0]) else ("False",))
    a, b = vals
    if p == "equal":
        if not (has_closure(a) or has_closure(b)):
            return ("value", ("True",) if kc_equal(a, b) else ("False",))
    elif is_int(a) and is_int(b) and not (p in ("div", "mod") and b == 0): return ("value", ARITH[p](a, b))
    return ("abort", ("TypeError",), kc_list(vals))

# (f) Canonical printer (section 11), with a work list (C-12).
def show_value(v, out):
    todo = [v]
    while todo:
        x = todo.pop()
        if isinstance(x, str): out.append(x)
        elif is_int(x): out.append(str(x))
        elif isinstance(x, Closure): out.append("#<closure %d>" % len(x.params))
        else:
            out.append("(" + x[0])
            todo.append(")")
            for item in reversed(x[1:]): todo.extend((item, " "))

def show_result(r):
    out = ["(" + r[0]]
    for v in r[1:]: out.append(" "); show_value(v, out)
    return "".join(out) + ")"

# (h) Strategies (section 7, ADR-016; this part is the whole of them).
# S-1 Hash-consing.  info(x) = (hash, closure-p, size, x) for a node or
#     closure: a structural hash, whether a closure occurs in it, and its
#     tree size (constructed nodes, at most 1000), computed once,
#     bottom up, with a work list (C-12); x is kept so that its id stays
#     unique.  hc returns the node in HC with the same hash, constructor and
#     fields (ints by value, other values by identity), else it enters the
#     new node; one node per hash, so a collision only leaves a copy.  INFO
#     and HC are emptied when INFO reaches INFO_LIMIT entries (memory
#     bound); the hash is structural, so MEMO stays valid.
#     hc_value gives an argument value canonical nodes.
# S-2 define-memo.  For a call of a memo function whose arguments contain no
#     closure and one of which has a tree size of at least MEMO_MIN_SIZE,
#     MEMO maps the complete argument tuple (compared with
#     kc_equal: a structural key) to the value.  A hit costs the GLOBAL fuel
#     unit and skips the body; a miss stores the value when the body
#     returns.  An abort is never stored.  MEMO lives for one run, and it is
#     emptied when it holds MEMO_LIMIT entries (memory bound).
INFO, HC, MEMO, MASK, MEMO_LIMIT = {}, {}, {}, (1 << 61) - 1, 500000
MEMO_COUNT, INFO_LIMIT, MEMO_MIN_SIZE = [0], 2000000, 8

def memo_clear():
    MEMO.clear()
    MEMO_COUNT[0] = 0

def memo_store(g, vals, h, val):
    if MEMO_COUNT[0] >= MEMO_LIMIT: memo_clear()
    MEMO_COUNT[0] += 1
    MEMO.setdefault(h, []).append((g, vals, val))

def mix(h, x):
    return hash((h, x)) & MASK

def info(x):
    if id(x) in INFO: return INFO[id(x)]
    if len(INFO) >= INFO_LIMIT:
        INFO.clear()
        HC.clear()
    todo = [x]
    while todo:
        y = todo[-1]
        new = [f for f in y[1:] if not is_int(f) and id(f) not in INFO] if isinstance(y, tuple) else []
        if new:
            todo.extend(new)
            continue
        todo.pop()
        h, c, n = (7, True, 1) if isinstance(y, Closure) else (hash(y[0]), False, 1)
        for f in (y[1:] if isinstance(y, tuple) else ()):
            fh, fc, fn = (hash(f), False, 0) if is_int(f) else INFO[id(f)][:3]
            h, c, n = mix(h, fh), c or fc, min(1000, n + fn)
        INFO[id(y)] = (h, c, n, y)
    return INFO[id(x)]

def same_fields(a, b):
    return len(a) == len(b) and a[0] == b[0] and all(
        (x == y if is_int(x) and is_int(y) else x is y) for x, y in zip(a[1:], b[1:]))

def hc(v):
    h = info(v)[0]
    old = HC.get(h)
    if old is not None and same_fields(old, v): return old
    HC[h] = v
    return v

def hc_value(v):
    done, todo = {}, [v]
    while todo:
        y = todo[-1]
        if not isinstance(y, tuple) or id(y) in done: todo.pop(); continue
        if HC.get(info(y)[0]) is y:
            done[id(y)] = y; todo.pop(); continue
        new = [f for f in y[1:] if isinstance(f, tuple) and id(f) not in done]
        if new:
            todo.extend(new)
            continue
        todo.pop()
        done[id(y)] = hc((y[0],) + tuple(done[id(f)] if isinstance(f, tuple) else f for f in y[1:]))
    return done[id(v)] if isinstance(v, tuple) else v

def memo_find(g, vals):
    """The entry (g, vals, value) of a memo call, or None; and its hash (None: no memo)."""
    if any(has_closure(v) for v in vals): return None, None
    if max([info(v)[2] for v in vals if not is_int(v)] or [0]) < MEMO_MIN_SIZE: return None, None
    h = hash(g)
    for v in vals: h = mix(h, hash(v) if is_int(v) else info(v)[0])
    for e in MEMO.get(h, ()):
        if e[0] == g and all(a is b or kc_equal(a, b) for a, b in zip(e[1], vals)): return e, h
    return None, h

# (g) Command line:
#   interp.py PROGRAM.kc... --call FN [--args TEXT | --args-file PATH] [--fuel N] [--time]
def main(argv):
    files, opts, i = [], {"--args": ""}, 0
    while i < len(argv):
        if argv[i] in ("--call", "--args", "--args-file", "--fuel") and i + 1 < len(argv):
            opts[argv[i]], i = argv[i + 1], i + 2
        elif argv[i] == "--time": opts["--time"], i = True, i + 1
        else: files, i = files + [argv[i]], i + 1
    if "--call" not in opts:
        return sys.stderr.write("usage: interp.py PROGRAM.kc... --call FN [--args TEXT] [--fuel N] [--time]\n")
    fuel = int(opts.get("--fuel", DEFAULT_FUEL))
    try:
        text = opts["--args"]
        if "--args-file" in opts:
            with open(opts["--args-file"], encoding="utf-8", newline="") as f:
                text = f.read()
        prog = load_program(files)
        args = parse_values(prog, text)
        run(prog, opts["--call"], args, 0)       # checks the entry call only
    except (KCError, RecursionError, OSError, UnicodeDecodeError) as e:
        sys.stderr.write("%s\n" % e)
        print("(static-error)")
        return
    start = time.perf_counter()
    result = run(prog, opts["--call"], args, fuel)
    if "--time" in opts: sys.stderr.write("eval-seconds %.6f\n" % (time.perf_counter() - start))
    print(show_result(result))

if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)   # unbounded integers
    sys.setrecursionlimit(1000000)               # static phases recurse on source depth (C-12)
    threading.stack_size(1024 * 1024 * 1024)     # so that thread gets a large host stack
    worker = threading.Thread(target=main, args=(sys.argv[1:],))
    worker.start()
    worker.join()
