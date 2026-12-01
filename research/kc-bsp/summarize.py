"""Reduce raw benchmark output to comparable workload metrics and sample rows."""
import argparse
import json
import statistics
from collections import Counter
from pathlib import Path


def distribution(values):
    return {"min": min(values), "median": statistics.median(values), "max": max(values)} if values else None


def ratio(numerator, denominator):
    return numerator / denominator if denominator else None


def metrics(rows):
    flow = [row["graphs"]["flow"] for row in rows]
    relaxed = [row["graphs"]["relaxed-let"] for row in rows]
    work = sum(graph["work"] for graph in flow)
    if not work:
        return None
    schedules, relaxed_schedules = Counter(), Counter()
    widths = Counter()
    repetition, families = Counter(), Counter()
    probes = Counter()
    for row, graph, alternative in zip(rows, flow, relaxed):
        widths.update({int(k): v for k, v in graph["width_histogram"].items()})
        repetition.update(row["repetition"])
        families.update(graph["families"])
        probes.update(row.get("environment_probes", {}))
        for target, model in ((schedules, graph), (relaxed_schedules, alternative)):
            for schedule in model["schedules"]:
                target[(schedule["processors"], schedule["barrier"])] += schedule["time"]
    return {
        "items": len(rows), "work": work, "flow_span_sum": sum(g["span"] for g in flow),
        "work_over_span": distribution([g["work_over_span"] for g in flow]),
        "fraction_work_at_ratio_ge_4": ratio(sum(g["work"] for g in flow if g["work_over_span"] >= 4), work),
        "median_relative_span_drop_from_relaxing_let": statistics.median(
            (g["span"] - r["span"]) / g["span"] for g, r in zip(flow, relaxed)),
        "asap_width_histogram": dict(sorted(widths.items())),
        "peak_width": distribution([g["peak_width"] for g in flow]),
        "max_same_family_width": max(g["largest_same_family_frontier"] for g in flow),
        "fraction_work_on_levels_with_batch_128": (
            ratio(sum(g["work_on_levels_with_same_family_batch_128"] for g in flow), work)
            if "work_on_levels_with_same_family_batch_128" in flow[0] else None),
        "logical_peak_slots": distribution([g["peak_live_shallow_slots"] for g in flow]),
        "peak_cek_frames": distribution([row["peak_cek_frames"] for row in rows]),
        "repetition": dict(repetition),
        "operation_families": dict(families),
        "environment_probes": dict(probes),
        "simulated_speedup": {f"{p}/{b}": ratio(work, elapsed)
                              for (p, b), elapsed in sorted(schedules.items())},
        "relaxed_let_simulated_speedup": {
            f"{p}/{b}": ratio(work, elapsed)
            for (p, b), elapsed in sorted(relaxed_schedules.items())},
    }


def workload(case):
    rows = case["traces"]
    completed = [row for row in rows if not row["censored"]]
    matched = [row for row in completed if row["agrees"]]
    successful = [row for row in matched if row["outcome"] == "Ok"]
    cpu = lambda selected: sum(row.get("paired_reference_cpu_s", 0) for row in selected)
    return {
        "path": case["path"], "sha256": case["sha256"], "declarations": case["declarations"],
        "stride": case["stride"], "baseline": case["baseline"],
        "syntax": {key: case["syntax"][key] for key in (
            "work", "span", "work_over_span", "peak_width", "edges", "unresolved_references")},
        "sampled": len(rows), "completed": len(completed),
        "censored": len(rows) - len(completed),
        "matched": len(matched),
        "completed_paired_cpu_fraction": ratio(cpu(completed), cpu(rows)),
        "sampled_outcomes": dict(Counter(row["outcome"] for row in rows)),
        "censored_items": [{key: row[key] for key in (
            "name", "index", "outcome", "recorded_nodes")} for row in rows if row["censored"]],
        "mismatched_items": [row["name"] for row in completed if not row["agrees"]],
        "all_matched": metrics(matched), "matched_ok": metrics(successful),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    raw = json.loads(args.results.read_text())
    print(json.dumps(dict(raw, workloads=[workload(case) for case in raw["workloads"]]), indent=2))


if __name__ == "__main__":
    main()
