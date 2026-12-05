"""kc/ref/interp.py -- an independent reference interpreter for KC.

It implements doc/design/calculus.md sections 1-4 and the clarifications of
section 10, and prints results in the format of section 11.  It uses the
Python 3 standard library only and does not depend on Lisp.
Parts: (a) reader, C-1  (b) desugaring, section 2  (c) static check, sections 2
       and 10  (d) CEK machine, section 4 and C-9  (e) primitives, section 3
       (f) printer, section 11  (g) strategies, ADR-016 and C-13  (h) command line
       (i) JSON step, C-14 (assumption A-JSON)
Size (section 7: at most 460 lines without part i; 50 lines between the marker
lines of part g, 90 of part i): this file has 517 lines; part (g) has 50 lines; part (i) has 55 lines.
Values: integer -> int; <C v1..vk> -> tuple (C, v1, .., vk) with C a str;
closure -> Closure(params, body, env).
Environments are association lists: None or a tuple (name, value, rest).

Correspondence (section 7).  The machine has a control (an expression to
eval, or a value to return), an environment env and a stack of frames:
  VAR    eval x               -> return env(x)
  INT    eval n               -> return n
  LAM    eval (lambda xs e)   -> return Closure(xs, e, env)
  CON, PRIM, GLOBAL, CALL, ABORT
         eval (h e1..ek)      -> push ARGS(h, done=[], todo=e1..ek, env); NEXT
         NEXT, todo = e:rest  -> set todo to rest; eval e in the env of the frame
         return v to ARGS     -> append v to done; NEXT
         NEXT, todo = []      -> pop the frame; conclude the rule:
           CON    return (C, v1, .., vk)
           PRIM   return prim(v1..vk), or abort (section 3, C-7)
           ABORT  abort (v1, v2)
           GLOBAL charge fuel (C-9); eval body in [xi -> vi]
           CALL   v0 not a closure of arity k: abort (TypeError, v0) (CALLERR);
                  else charge fuel (C-9); eval body in env'[xi -> vi]
  LET    eval (let x e1 e2)   -> push LET(x, e2, env); eval e1
         return v to LET      -> pop; eval e2 in env[x -> v]
  MATCH  eval (match e cl..)  -> push MATCH(cl.., env); eval e
         return v to MATCH    -> pop; eval the body of the first matching clause
                                 with its bindings; none: abort (MatchFailure, v)
  An abort discards every frame (the implicit abort companion of each rule).
  A value returned to the empty stack is the final result.

Strategies (part g; invisible, because KC values have no identity and KC
functions are pure).  S-1 hash-consing: hc replaces a new node by the node in
HC with the same structural hash, constructor and fields (ints by value, other
values by identity; one node per hash).  info(x) = (hash, closure-p, x), made
once, bottom up (C-12); x stays in the entry, so that its id stays unique.
kc_equal skips identical pairs and rejects different hashes.  S-2 memoisation:
a define-memo call whose arguments have no closure looks up the complete
argument tuple (compared with kc_equal) in MEMO.  A hit costs the GLOBAL fuel
unit and skips the body; a miss stores the value of the body, never an abort.
MEMO lives for one run.  Memory bounds: MEMO is emptied at MEMO_LIMIT entries;
INFO and HC are emptied when INFO has INFO_LIMIT entries.
"""
import re
import sys
import threading
import time
from functools import reduce

DEFAULT_FUEL = 10000000000                      # C-9 (10^10, ADR-034)
BUILTIN = """(data Bool (False) (True)) (data List (Nil) (Cons head tail))
             (data Fault (TypeError) (MatchFailure) (OutOfFuel))"""
PRIMS = {"+": 2, "-": 2, "*": 2, "div": 2, "mod": 2, "<": 2, "=": 2, "equal": 2, "int?": 1}
KEYWORDS = ["data", "define", "define-memo", "lambda", "call", "let", "match", "abort",
            "if", "let*", "and", "or", "cond", "else", "list", "_"]

class KCError(Exception):
    """A read, desugaring or static-check error: the run does not start."""

class Sym(str):
    """A symbol of the source text.  A string literal is a Str, not a Sym."""

class Str(str):
    """A string literal of the source text."""

class Closure:
    def __init__(self, params, body, env):
        self.params, self.body, self.env = params, body, env

def fail(msg):
    raise KCError("KC static error: " + msg)

# (a) Reader: the token grammar of C-1, with explicit ASCII classes.  Group 1
# is the text of a string literal, group 2 an integer or symbol token.  An
# explicit stack builds the lists.
TOKEN = re.compile(r'[ \t\n\r\f]+|;[^\n]*|[()]|"((?:[^"\\]|\\["\\])*)"|([A-Za-z0-9_!?*<>=+-]+)')

def read_source(text):
    i, stack, top = 0, [], []
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m: fail("bad character, string or escape at offset %d" % i)
        i, tok = m.end(), m.group()
        if tok == "(":
            stack.append(top)
            top = []
        elif tok == ")":
            if not stack: fail("unbalanced )")
            stack[-1].append(top)
            top = stack.pop()
        elif m.group(1) is not None: top.append(Str(re.sub(r'\\(.)', r'\1', m.group(1))))
        elif m.group(2): top.append(token(tok))
    if stack: fail("unbalanced (")
    return top

def token(tok):
    """An integer or a symbol.  A token that starts like an integer must be one."""
    if re.fullmatch(r"-?[0-9]+", tok): return int(tok)
    if re.match(r"[+-]?[0-9]", tok): fail("bad token " + tok)
    return Sym(tok)

def read_file(path):
    with open(path, encoding="utf-8", newline="") as f:     # no newline translation
        return f.read()

# (b) Desugaring: the derived forms of section 2, and nothing else.
def is_sym(x): return isinstance(x, Sym)
def head_is(e, name): return isinstance(e, list) and len(e) > 0 and is_sym(e[0]) and e[0] == name

def desugar(e):
    if isinstance(e, Str): return desugar([Sym("list")] + [ord(ch) for ch in e])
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
    if head_is(e, "let*") and need(2):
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
        return reduce(lambda acc, x: [S("Cons"), x, acc], reversed([desugar(a) for a in args]), [S("Nil")])
    if head_is(e, "lambda") and n == 2: return [e[0], args[0], desugar(args[1])]
    if head_is(e, "let") and n == 3: return [e[0], args[0], desugar(args[1]), desugar(args[2])]
    if head_is(e, "match") and n >= 1:                      # a pattern is not desugared
        return [e[0], desugar(args[0])] + [[c[0], desugar(c[1])] if isinstance(c, list) and len(c) == 2
                                           else c for c in args[1:]]
    return [e[0]] + [desugar(a) for a in args]

# (c) Static check.  A program maps a name to an entry:
#   ("keyword",) ("prim", k) ("type",) ("ctor", k) ("global", params, body, memo-p)
# check_expr returns a core node:
#   ("int", n) ("var", x) ("con", C, args) ("global", g, args) ("prim", p, args)
#   ("lam", xs, e) ("call", None, args) ("let", x, e1, e2) ("abort", None, args)
#   ("match", e, clauses), clause = (C, xs, e) or (None, None, e) for the default
def check_params(prog, xs):
    """xs, if it is a list of distinct variables (C-4)."""
    if not isinstance(xs, list): fail("bad parameter list")
    for i, x in enumerate(xs):
        if not is_sym(x) or x in prog: fail("%r cannot be a variable" % (x,))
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
    if h == "lambda" and need(2):
        xs = check_params(prog, args[0])
        return ("lam", xs, check_expr(prog, args[1], xs + scope))
    if h == "call":
        if n < 1: fail("call needs a function")
        return ("call", None, subs(args))
    if h == "let" and need(3):
        x = check_params(prog, [args[0]])[0]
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

def declare_decl(prog, d):
    """Pass 1: enter the names of declaration d.  No name is declared twice (C-3)."""
    def declare(s, info):
        if not is_sym(s) or s in prog: fail("bad or repeated name %r" % (s,))
        prog[s] = info
    if head_is(d, "data") and len(d) >= 3:
        declare(d[1], ("type",))
        for c in d[2:]:
            if not (isinstance(c, list) and c and all(is_sym(x) for x in c)): fail("bad constructor")
            if len(set(c[1:])) != len(c) - 1: fail("field twice")
            declare(c[0], ("ctor", len(c) - 1))
    elif (head_is(d, "define") or head_is(d, "define-memo")) and len(d) == 3 and isinstance(d[1], list) and d[1]:
        declare(d[1][0], ("global", d[1][1:], d[2], head_is(d, "define-memo")))
    else: fail("bad declaration")

def load_program(paths):
    """Read, desugar and check the KC files paths.  Return the program."""
    prog = {Sym(k): ("keyword",) for k in KEYWORDS}
    prog.update({Sym(p): ("prim", k) for p, k in PRIMS.items()})
    texts = [read_file(p) for p in paths]
    for d in read_source(BUILTIN) + [d for t in texts for d in read_source(t)]:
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
OUT_OF_FUEL = ("abort", ("OutOfFuel",), 0)
def kc_list(items): return reduce(lambda acc, x: ("Cons", x, acc), reversed(items), ("Nil",))

def bind(xs, vs, env):
    for x, v in zip(xs, vs):
        env = (x, v, env)
    return env

def lookup(x, env):
    while env[0] != x: env = env[2]
    return env[1]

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
            else: stack.append(["args", ctl, [], ctl[2][::-1], env]); mode = "next"
        elif mode == "next":                    # the top frame is ARGS(node, done, todo reversed, env)
            _, node, vals, todo, fenv = stack[-1]
            if todo:
                ctl, env, mode = todo.pop(), fenv, "eval"
                continue
            stack.pop()
            k, h = node[0], node[1]
            if k == "con": val, mode = hc((h,) + tuple(vals)), "ret"
            elif k == "prim":
                r = apply_prim(h, vals)
                if r[0] == "abort": return r
                val, mode = r[1], "ret"
            elif k == "abort": return ("abort", vals[0], vals[1])
            elif k == "global":
                if fuel <= 0: return OUT_OF_FUEL
                fuel, d = fuel - 1, prog[h]
                hit, key = memo_find(h, vals) if d[3] else (None, None)
                if hit is not None:                         # S-2 hit
                    val, mode = hit[2], "ret"
                    continue
                if key is not None: stack.append(("memo", h, vals, key))     # S-2 miss
                ctl, env, mode = d[2], bind(d[1], vals, None), "eval"
            else:                                           # call
                f, xs = vals[0], vals[1:]
                if not (isinstance(f, Closure) and len(f.params) == len(xs)):
                    return ("abort", ("TypeError",), f)     # CALLERR
                if fuel <= 0: return OUT_OF_FUEL
                fuel, ctl, env, mode = fuel - 1, f.body, bind(f.params, xs, f.env), "eval"
        elif not stack: return ("value", val)               # mode "ret" from here on
        elif stack[-1][0] == "args":
            stack[-1][2].append(val)
            mode = "next"
        else:
            fr = stack.pop()
            if fr[0] == "memo": memo_store(fr[1], fr[2], fr[3], val)
            elif fr[0] == "let": ctl, env, mode = fr[2], (fr[1], val, fr[3]), "eval"
            else:
                c = next((c for c in fr[1] if c[0] is None or (isinstance(val, tuple) and val[0] == c[0])), None)
                if c is None: return ("abort", ("MatchFailure",), val)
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
def is_int(v): return type(v) is int
def kc_bool(b): return ("True",) if b else ("False",)

def kc_equal(a, b):
    """Structural equality of closure-free values.  A pair is compared once per call.
    The closure scan comes first (C-8), so an identical pair has no closure and is equal."""
    todo, seen = [(a, b)], set()
    while todo:
        x, y = todo.pop()
        if x is y: continue
        if is_int(x):
            if not (is_int(y) and x == y): return False
        elif not (isinstance(y, tuple) and len(x) == len(y) and x[0] == y[0] and code(x) == code(y)):
            return False
        elif (id(x), id(y)) not in seen:
            seen.add((id(x), id(y)))
            todo.extend(zip(x[1:], y[1:]))
    return True

ARITH = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
         "<": lambda a, b: kc_bool(a < b), "=": lambda a, b: kc_bool(a == b),
         "div": lambda a, b: a // b, "mod": lambda a, b: a % b}   # floor division and remainder

def apply_prim(p, vals):
    """("value", v), or the TypeError abort of C-7 with the argument list as payload."""
    if p == "int?": return ("value", kc_bool(is_int(vals[0])))
    a, b = vals
    if p == "equal":
        if not (has_closure(a) or has_closure(b)): return ("value", kc_bool(kc_equal(a, b)))
    elif is_int(a) and is_int(b) and not (p in ("div", "mod") and b == 0): return ("value", ARITH[p](a, b))
    return ("abort", ("TypeError",), kc_list(vals))

# (f) Canonical printer (section 11), with a work list (C-12).  A result
# ("value", v) or ("abort", t, p) prints like a constructed value.
def show(v):
    out, todo = [], [v]
    while todo:
        x = todo.pop()
        if isinstance(x, str): out.append(x)
        elif is_int(x): out.append(str(x))
        elif isinstance(x, Closure): out.append("#<closure %d>" % len(x.params))
        else:
            out.append("(" + x[0])
            todo.append(")")
            for item in reversed(x[1:]): todo.extend((item, " "))
    return "".join(out)

# ---- (g) Strategies S-1 and S-2 (documented in the header): start ----
INFO, HC, MEMO = {}, {}, {}             # id(x) -> (hash, closure-p, x); hash -> node; hash -> entries
INFO_LIMIT, MEMO_LIMIT, MASK = 2000000, 2000000, (1 << 61) - 1
MEMO_COUNT = [0]                        # the number of entries in MEMO
def mix(h, x): return hash((h, x)) & MASK
def code(x): return hash(x) if type(x) in (int, str) else info(x)[0]
def parts(y): return [f for f in y[1:] if not is_int(f)] if isinstance(y, tuple) else []
def has_closure(v): return not is_int(v) and info(v)[1]
def post_order(x, done, visit):
    """Call visit on x and on each part below it, parts first, but not on what is done (C-12)."""
    todo = [] if done(x) else [x]
    while todo:
        new = [f for f in parts(todo[-1]) if not done(f)]
        if new: todo.extend(new)
        else: visit(todo.pop())

def info(x):
    if id(x) not in INFO:
        if len(INFO) >= INFO_LIMIT: INFO.clear(); HC.clear()
        post_order(x, lambda f: id(f) in INFO, set_info)
    return INFO[id(x)]
def set_info(y):
    if isinstance(y, Closure): INFO[id(y)] = (7, True, y)
    else: INFO[id(y)] = (reduce(mix, map(code, y)), any(has_closure(f) for f in parts(y)), y)

def hc(v):
    old = HC.get(code(v))
    if old is None or len(old) != len(v) or not all(
            a is b or (type(a) in (int, str) and a == b) for a, b in zip(old, v)): HC[code(v)] = old = v
    return old

def hc_value(v):                        # it does not descend into a node that is canonical
    done = {}
    def get(f):
        if isinstance(f, tuple) and id(f) not in done and HC.get(code(f)) is f: done[id(f)] = f
        return done.get(id(f)) if isinstance(f, tuple) else f
    def visit(y): done[id(y)] = hc(tuple(map(get, y)))
    post_order(v, lambda f: get(f) is not None, visit)
    return get(v)

def memo_clear():
    MEMO.clear()
    MEMO_COUNT[0] = 0
def memo_store(g, vals, h, val):
    if MEMO_COUNT[0] >= MEMO_LIMIT: memo_clear()
    MEMO_COUNT[0] += 1
    MEMO.setdefault(h, []).append((g, vals, val))
def memo_find(g, vals):                 # the entry (g, vals, value) or None, and the hash (None: no memo)
    if any(has_closure(v) for v in vals): return None, None
    h = reduce(mix, map(code, vals), hash(g))
    return next((e for e in MEMO.get(h, ()) if e[0] == g and all(map(kc_equal, e[1], vals))), None), h
# ---- (g) Strategies S-1 and S-2: end ----

# ---- (i) JSON step, C-14 (calculus.md section 9 item 6a, assumption A-JSON): start ----
# One token per match: group 1 punctuation, 2 a literal name, 3 an integer
# (ASCII digits only), 4 the text of a string; whitespace after it is skipped.
JSON_TOKEN = re.compile(r'(?:([][{},:])|(true|false|null)|(-?(?:0|[1-9][0-9]*))'
                        r'|"((?:[^"\\\x00-\x1f]|\\["\\/bfnrt]|\\u[0-9a-fA-F]{4})*)")[ \t\n\r]*')
JSON_WORDS = {"true": ("JTrue",), "false": ("JFalse",), "null": ("JNull",)}
JSON_ESCAPES = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}

def json_lines(data):
    """The KC list of the line values of data (bytes): split at each byte 10; no last empty line."""
    pieces = data.split(b"\n")
    if pieces[-1] == b"": pieces.pop()
    return kc_list([json_line(p) for p in pieces])

def json_line(raw):
    """The KC value of one line, or (JBad): not strict UTF-8, not one JSON value, depth above 512."""
    try:
        text, toks = raw.decode("utf-8"), []
        i = len(text) - len(text.lstrip(" \t\r\n"))
        while i < len(text):
            m = JSON_TOKEN.match(text, i)
            if not m: return ("JBad",)
            toks.append(m)
            i = m.end()
        v, k = json_value(toks, 0, 0)
        return v if k == len(toks) else ("JBad",)
    except (ValueError, KeyError, IndexError):     # UnicodeDecodeError is a ValueError
        return ("JBad",)

def json_str(body):
    """Code points of a string body; a lone surrogate escape raises UnicodeDecodeError."""
    s = re.sub(r"\\(u....|.)", lambda m: chr(int(m.group(1)[1:], 16)) if len(m.group(1)) > 1
               else JSON_ESCAPES[m.group(1)], body)
    return kc_list([ord(c) for c in s.encode("utf-16-le", "surrogatepass").decode("utf-16-le")])

def json_value(toks, k, depth):
    """The value that starts at token k, and the index of the token after it."""
    if depth > 512: raise ValueError("nested too deep")
    p, w, n, s = toks[k].groups()
    if w: return JSON_WORDS[w], k + 1
    if n: return ("JInt", int(n)), k + 1
    if s is not None: return ("JStr", json_str(s)), k + 1
    close, items, k = {"[": "]", "{": "}"}[p], [], k + 1
    if toks[k].group(1) != close:
        while True:
            if p == "{":
                if toks[k].group(4) is None or toks[k + 1].group(1) != ":": raise ValueError("bad field")
                v, j = json_value(toks, k + 2, depth + 1)
                items, k = items + [("JField", json_str(toks[k].group(4)), v)], j
            else:
                v, k = json_value(toks, k, depth + 1)
                items.append(v)
            if toks[k].group(1) != ",": break
            k += 1
        if toks[k].group(1) != close: raise ValueError("bad end")
    return ("JArr" if p == "[" else "JObj", kc_list(items)), k + 1
# ---- (i) JSON step: end ----

# (h) Command line:
#   interp.py PROGRAM.kc... --call FN [--args TEXT | --args-file PATH] [--json-file PATH] [--fuel N] [--time]
#   --json-file: the line values of the file (C-14) are one more, last argument.
def main(argv):
    files, opts, i = [], {"--args": ""}, 0
    while i < len(argv):
        if argv[i] in ("--call", "--args", "--args-file", "--json-file", "--fuel") and i + 1 < len(argv):
            opts[argv[i]], i = argv[i + 1], i + 2
        elif argv[i] == "--time": opts["--time"], i = True, i + 1
        else: files, i = files + [argv[i]], i + 1
    if "--call" not in opts:
        return sys.stderr.write("usage: interp.py PROGRAM.kc... --call FN [--args TEXT] [--fuel N] [--time]\n")
    fuel = int(opts.get("--fuel", DEFAULT_FUEL))
    try:
        text = read_file(opts["--args-file"]) if "--args-file" in opts else opts["--args"]
        prog = load_program(files)
        args = parse_values(prog, text)
        if "--json-file" in opts:
            with open(opts["--json-file"], "rb") as f: args.append(json_lines(f.read()))
        run(prog, opts["--call"], args, 0)       # checks the entry call only
    except (KCError, RecursionError, OSError, UnicodeDecodeError) as e:
        sys.stderr.write("%s\n" % e)
        print("(static-error)")
        return
    start = time.perf_counter()
    result = run(prog, opts["--call"], args, fuel)
    if "--time" in opts: sys.stderr.write("eval-seconds %.6f\n" % (time.perf_counter() - start))
    print(show(result))

if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)   # unbounded integers
    sys.setrecursionlimit(1000000)               # static phases recurse on source depth (C-12)
    threading.stack_size(1024 * 1024 * 1024)     # so that thread gets a large host stack
    worker = threading.Thread(target=main, args=(sys.argv[1:],))
    worker.start()
    worker.join()
