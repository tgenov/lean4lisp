"""Analyze topologically ordered traces and simulate barrier schedules."""
import argparse
import heapq
import json
import math
from collections import Counter
from pathlib import Path


def predecessors(nodes, model):
    for i, (op, gate, data, memo, _) in enumerate(nodes):
        deps = set(data if model != "relaxed-let" or op != "let" else ())
        deps.update(x for x in (gate, memo) if x != -1)
        if model == "serial" and i:
            deps.add(i - 1)
        if any(not isinstance(x, int) or not 0 <= x < i for x in deps):
            raise ValueError(f"invalid predecessor for node {i}")
        yield deps


def analyze(nodes, deps):
    levels, histogram, families, last_use = [], Counter(), Counter(), [0] * len(nodes)
    widths, step_families = Counter(), {}
    for i, ((op, _, _, _, _), incoming) in enumerate(zip(nodes, deps)):
        level = 1 + max((levels[j] for j in incoming), default=0)
        levels.append(level)
        widths[level] += 1
        family = op.split(":")[0]
        histogram[op] += 1
        families[family] += 1
        step_families.setdefault(level, Counter())[family] += 1
        for parent in incoming:
            last_use[parent] = max(last_use[parent], level)

    delta = Counter()
    for (_, _, _, _, size), first, last in zip(nodes, levels, last_use):
        delta[first] += size
        delta[max(first, last) + 1] -= size
    live = peak = 0
    for step in range(1, len(widths) + 1):
        live += delta[step]
        peak = max(peak, live)

    work, span = len(nodes), len(widths)
    return {
        "work": work, "span": span, "work_over_span": work / span if span else None,
        "width_histogram": dict(sorted(Counter(widths.values()).items())),
        "peak_width": max(widths.values(), default=0),
        "largest_same_family_frontier": max((max(c.values()) for c in step_families.values()), default=0),
        "frontiers_at_least_80pct_one_family": sum(
            max(c.values()) * 5 >= sum(c.values()) * 4 for c in step_families.values()),
        "work_on_levels_with_same_family_batch_128": sum(
            widths[level] for level, counts in step_families.items() if max(counts.values()) >= 128),
        "operations": dict(histogram), "families": dict(families),
        "peak_live_shallow_slots": peak, "edges": sum(map(len, deps)),
    }


def simulate(deps, processors, barrier):
    """Unit-duration nodes, longest remaining path first, barrier after each wave."""
    if processors < 1 or barrier < 0 or not math.isfinite(barrier):
        raise ValueError("processors must be positive and barrier finite and nonnegative")
    children = [[] for _ in deps]
    for i, parents in enumerate(deps):
        for p in parents:
            children[p].append(i)
    height = [1] * len(deps)
    for i in reversed(range(len(deps))):
        height[i] += max((height[j] for j in children[i]), default=0)
    remaining = list(map(len, deps))
    ready = [(-height[i], i) for i, count in enumerate(remaining) if not count]
    heapq.heapify(ready)
    waves = 0
    while ready:
        batch = [heapq.heappop(ready)[1] for _ in range(min(processors, len(ready)))]
        waves += 1
        for i in batch:
            for j in children[i]:
                remaining[j] -= 1
                if remaining[j] == 0:
                    heapq.heappush(ready, (-height[j], j))
    return schedule_result(len(deps), processors, barrier, waves)


def schedule_result(work, processors, barrier, waves):
    time = waves + max(0, waves - 1) * barrier
    return {"processors": processors, "barrier": barrier, "waves": waves, "time": time,
            "speedup_vs_serial_work": work / time if time else None,
            "occupancy": work / (processors * waves) if waves else None}


def summary(nodes, processors, barriers):
    result = {}
    for model in ("serial", "flow", "relaxed-let"):
        deps = list(predecessors(nodes, model))
        result[model] = analyze(nodes, deps)
        if model != "serial":
            # Schedule once per P. Barrier cost changes time, not priority.
            result[model]["schedules"] = []
            for p in processors:
                if p == 1:
                    waves = len(nodes)
                elif p >= result[model]["peak_width"]:
                    waves = result[model]["span"]
                else:
                    waves = simulate(deps, p, 0)["waves"]
                for b in barriers:
                    result[model]["schedules"].append(schedule_result(len(nodes), p, b, waves))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--processors", type=int, nargs="+", default=[1, 8, 32, 256])
    parser.add_argument("--barriers", type=float, nargs="+", default=[0, 0.1, 1])
    args = parser.parse_args()
    if min(args.processors) < 1 or any(b < 0 or not math.isfinite(b) for b in args.barriers):
        parser.error("invalid processor count or barrier cost")
    trace = json.loads(args.trace.read_text())
    if trace["schema"] != 1:
        parser.error("unsupported trace schema")
    print(json.dumps(summary(trace["nodes"], args.processors, args.barriers), indent=2))


if __name__ == "__main__":
    main()
