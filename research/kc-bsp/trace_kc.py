"""Offline KC evaluator with value provenance. Decisions have no verdict authority."""
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "kc" / "ref"))
import interp as kc


class NodeLimit(Exception):
    pass


class Trace:
    def __init__(self, limit):
        self.limit = limit
        self.nodes = []
        self.repeated = Counter()
        self.keys = {}
        self.memo_origins = {}
        self.environment_probes = set()

    def emit(self, op, gate=-1, data=(), memo=-1, size=0):
        if len(self.nodes) == self.limit:
            raise NodeLimit
        index = len(self.nodes)
        self.nodes.append((op, gate, tuple(sorted(set(data) - {-1})), memo, size))
        return index

    def value(self, op, raw, gate, data=(), memo=-1):
        # Shallow logical slots, with integer magnitude in 64-bit limbs.
        size = (1 + (raw.bit_length() + 63) // 64 if kc.is_int(raw)
                else len(raw) if isinstance(raw, tuple) else 3)
        return raw, self.emit(op, gate, data, memo, size)

    def observe_call(self, name, args):
        # Exact equality after hash bucketing. Closures have no KC equality.
        if any(kc.has_closure(arg) for arg in args):
            return
        bucket = self.keys.setdefault((name, tuple(map(kc.code, args))), [])
        self.repeated["eligible"] += 1
        if any(all(kc.kc_equal(a, b) for a, b in zip(args, old)) for old in bucket):
            self.repeated["repeated"] += 1
        else:
            bucket.append(args)


def run(program, name, args, fuel, trace):
    """Follow reference order and fuel. Keep provenance in bindings and frames."""
    definition = program[kc.Sym(name)]
    kc.memo_clear()
    if fuel <= 0:
        return kc.OUT_OF_FUEL

    control = definition[2]
    inputs = [kc.hc_value(x) for x in args]
    environment = kc.bind(definition[1], [(x, -1) for x in inputs], None)
    gate = trace.emit("entry:" + name)
    fuel -= 1
    stack = []
    mode = "eval"
    peak_stack = 0

    def finish(result, deps=()):
        trace.emit("finish:" + result[0], gate, deps)
        trace.peak_stack = peak_stack
        return result

    while True:
        peak_stack = max(peak_stack, len(stack))
        if mode == "eval":
            kind = control[0]
            if kind == "int":
                value, mode = trace.value("int", control[1], gate), "return"
            elif kind == "var":
                raw, origin = kc.lookup(control[1], environment)
                value, mode = trace.value("var", raw, gate, (origin,)), "return"
            elif kind == "lam":
                value = trace.value("lambda", kc.Closure(control[1], control[2], environment), gate)
                mode = "return"
            elif kind == "let":
                stack.append(("let", control[1], control[3], environment, gate))
                control = control[2]
            elif kind == "match":
                stack.append(("match", control[2], environment, gate))
                control = control[1]
            else:
                stack.append(("args", control, [], iter(control[2]), environment, gate))
                mode = "args"
        elif mode == "args":
            _, node, values, remaining, environment, gate = stack[-1]
            control = next(remaining, None)
            if control is not None:
                mode = "eval"
                continue
            stack.pop()
            raw = tuple(v for v, _ in values)
            deps = tuple(i for _, i in values)
            kind = node[0]
            mode = "return"
            if kind == "con":
                value = trace.value("con:" + node[1], kc.hc((node[1],) + raw), gate, deps)
            elif kind == "prim":
                result = kc.apply_prim(node[1], raw)
                value = trace.value("prim:" + node[1], result[-1], gate, deps)
                if result[0] == "abort":
                    return finish(result, (value[1],))
            elif kind == "abort":
                return finish(("abort", *raw), deps)
            else:
                if kind == "call":
                    closure = raw[0]
                    if not isinstance(closure, kc.Closure) or len(closure.params) != len(raw) - 1:
                        return finish(("abort", ("TypeError",), closure), deps)
                if fuel <= 0:
                    return finish(kc.OUT_OF_FUEL, deps)
                fuel -= 1
                if kind == "global":
                    name = node[1]
                    definition = program[name]
                    if name == "env-lookup" and len(raw) == 2 and inputs and raw[0] is inputs[0]:
                        fields = []
                        kc.show_value(raw[1], fields)
                        trace.environment_probes.add("".join(fields))
                    trace.observe_call(name, raw)
                    hit, key = kc.memo_find(name, raw) if definition[3] else (None, None)
                    if hit is not None:
                        value = trace.value("hit:" + name, hit[2], gate, deps, trace.memo_origins[id(hit)])
                        trace.repeated["memo_hits"] += 1
                        continue
                    if key is not None:
                        stack.append(("memo", name, raw, key))
                    gate = trace.emit("call:" + name, gate, deps)
                    control, environment = definition[2], kc.bind(definition[1], values, None)
                else:
                    gate = trace.emit("apply", gate, deps)
                    control = closure.body
                    environment = kc.bind(closure.params, values[1:], closure.env)
                mode = "eval"
        else:
            if not stack:
                return finish(("value", value[0]), (value[1],))
            frame = stack[-1]
            kind = frame[0]
            if kind == "args":
                frame[2].append(value)
                mode = "args"
                continue
            stack.pop()
            if kind == "memo":
                _, name, raw, key = frame
                if kc.MEMO_COUNT[0] >= kc.MEMO_LIMIT:
                    trace.memo_origins.clear()
                kc.memo_store(name, raw, key, value[0])
                trace.memo_origins[id(kc.MEMO[key][-1])] = value[1]
            elif kind == "let":
                _, name, control, environment, gate = frame
                environment = (name, value, environment)
                # Conservative strict-let control edge. Siblings in :args
                # share a gate, but the let body starts after its initializer.
                gate = trace.emit("let", gate, (value[1],))
                mode = "eval"
            else:
                _, clauses, environment, gate = frame
                raw, origin = value
                for tag, params, body in clauses:
                    if tag is None or (isinstance(raw, tuple) and raw[0] == tag):
                        break
                else:
                    return finish(("abort", ("MatchFailure",), raw), (origin,))
                gate = trace.emit("match:" + (tag or "default"), gate, (origin,))
                if tag is not None:
                    environment = kc.bind(params, [(x, origin) for x in raw[1:]], environment)
                control, mode = body, "eval"
