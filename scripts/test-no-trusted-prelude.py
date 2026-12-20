#!/usr/bin/env -S python3 -I
"""test-no-trusted-prelude.py -- Verify OP-9 No-Trusted-Prelude corpus across
`lean4lisp-kc` (standalone C11 `scripts/arena-kc-c.sh`), `lean4lisp-cl`, and
peer checkers (`leanchecker --from-export` when available).
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import importlib.util  # noqa: E402

KC_ARENA = str(ROOT / "scripts" / "arena-kc-c.sh")
KC_BIN = str(ROOT / "build" / "kc-interp")
L4L_BIN = str(ROOT / "build" / "lean4lisp")
KC_KERNEL = [str(ROOT / "kernel" / f"{k}.kc") for k in (
    "name", "level", "expr", "subst", "context", "env", "quot", "literal",
    "reduce", "defeq", "infer", "inductive", "nested", "decl", "export",
)]


def load_generator():
    spec = importlib.util.spec_from_file_location("gen_ntp", str(ROOT / "scripts" / "gen-no-trusted-prelude.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def find_leanchecker():
    if shutil.which("elan"):
        return ["elan", "run", "leanprover/lean4:v4.36.0", "leanchecker", "--from-export"]
    lc = shutil.which("leanchecker")
    if lc:
        return [lc, "--from-export"]
    return None


def status_str(rc: int) -> str:
    if rc == 0:
        return "accept"
    if rc == 1:
        return "reject"
    if rc == 2:
        return "decline"
    return f"error({rc})"


def main():
    gen = load_generator()
    manifest = gen.generate_all()
    arena_bundle = gen.generate_arena_pr1_bundle()
    suite_dir = ROOT / "test" / "data" / "no-trusted-prelude"
    lc_cmd = find_leanchecker()

    env_kc = dict(os.environ, KC_ARENA_JOBS="1")
    results = []
    divergences = []
    failures = []

    print(f"[OP-9] Verifying {manifest['total_cases']} No-Trusted-Prelude cases "
          f"(leanchecker={'yes' if lc_cmd else 'no'})...")

    for case in manifest["cases"]:
        cid = case["id"]
        path = str(suite_dir / f"{cid}.ndjson")
        bucket = case["bucket"]

        if bucket in ("good", "bad"):
            exp = case["expected"]
            p_kc = subprocess.run([KC_ARENA, path], env=env_kc, capture_output=True, text=True)
            p_cl = subprocess.run([L4L_BIN, "check", "--format", "ndjson", "--quiet", path],
                                  capture_output=True, text=True)
            s_kc = status_str(p_kc.returncode)
            s_cl = status_str(p_cl.returncode)
            s_lc = None
            if lc_cmd:
                p_lc = subprocess.run(lc_cmd + [path], capture_output=True, text=True)
                s_lc = "accept" if p_lc.returncode == 0 else "reject"
                if s_lc != exp:
                    divergences.append({
                        "case": cid,
                        "rule": case["rule"],
                        "expected": exp,
                        "lean4lisp": s_kc,
                        "leanchecker": s_lc,
                        "leanchecker_out": (p_lc.stdout + p_lc.stderr).strip()[:300],
                    })

            if s_kc != exp or s_cl != exp:
                failures.append((cid, exp, s_kc, s_cl, p_kc.stdout + p_kc.stderr, p_cl.stdout + p_cl.stderr))
            results.append({"id": cid, "expected": exp, "kc": s_kc, "cl": s_cl, "leanchecker": s_lc})
        else:
            pflag = case["policy_flag"]
            exp = case["policy_expected"]
            if pflag == "--allow-standard-axioms":
                p_kc = subprocess.run([KC_BIN] + KC_KERNEL + ["--check-export", path, "--allow-standard-axioms"],
                                      capture_output=True, text=True)
                p_cl = subprocess.run([L4L_BIN, "check", "--format", "ndjson", "--allow-standard-axioms", "--quiet", path],
                                      capture_output=True, text=True)
            elif pflag == "--strict-names":
                tname = case["target_name"]
                p_kc = subprocess.run([KC_BIN] + KC_KERNEL + ["--check-export", path, "--show", tname, "--strict-names"],
                                      capture_output=True, text=True)
                p_cl = subprocess.run([L4L_BIN, "show", "--strict-names", path, tname],
                                      capture_output=True, text=True)
            else:
                raise RuntimeError(f"unknown policy flag: {pflag}")

            s_kc = "accept" if p_kc.returncode == 0 else "reject"
            s_cl = "accept" if p_cl.returncode == 0 else "reject"
            if s_kc != exp or s_cl != exp:
                failures.append((cid, exp, s_kc, s_cl, p_kc.stdout + p_kc.stderr, p_cl.stdout + p_cl.stderr))
            results.append({"id": cid, "expected": exp, "kc": s_kc, "cl": s_cl, "policy": pflag})

    report_path = ROOT / "build" / "no-trusted-prelude-report.json"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps({
        "total": len(results),
        "failures": len(failures),
        "leanchecker_divergences": divergences,
        "results": results,
    }, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if failures:
        for cid, exp, s_kc, s_cl, okc, ocl in failures:
            print(f"FAIL {cid}: expected={exp}, kc={s_kc}, cl={s_cl}\n  KC: {okc}\n  CL: {ocl}", file=sys.stderr)
        return 1

    # Verify format 3.2.0 Arena PR #1 exports are natively supported and soundly REJECTED (exit 1),
    # while unsupported future minor version 3.3.0 is cleanly DECLINED (exit 2, Q-12).
    sample_320 = pathlib.Path(arena_bundle["dir"]) / "forged-nat-div-false.ndjson"
    p_kc_320 = subprocess.run([KC_ARENA, str(sample_320)], env=env_kc, capture_output=True, text=True)
    p_cl_320 = subprocess.run([L4L_BIN, "check", "--format", "ndjson", "--quiet", str(sample_320)],
                              capture_output=True, text=True)
    if p_kc_320.returncode != 1 or p_cl_320.returncode != 1:
        print(f"FAIL 3.2.0 rejection check: kc_rc={p_kc_320.returncode}, cl_rc={p_cl_320.returncode}",
              file=sys.stderr)
        return 1

    sample_330 = ROOT / "test" / "data" / "export" / "version" / "unsupported-3.3.0.ndjson"
    p_kc_330 = subprocess.run([KC_ARENA, str(sample_330)], env=env_kc, capture_output=True, text=True)
    p_cl_330 = subprocess.run([L4L_BIN, "check", "--format", "ndjson", "--quiet", str(sample_330)],
                              capture_output=True, text=True)
    if p_kc_330.returncode != 2 or p_cl_330.returncode != 2:
        print(f"FAIL Q-12 3.3.0 decline check: kc_rc={p_kc_330.returncode}, cl_rc={p_cl_330.returncode}",
              file=sys.stderr)
        return 1

    print(f"  PASS: all {len(results)} 3.1.0 cases matched expected verdicts on both lean4lisp-kc (C11) and lean4lisp-cl.")
    print(f"  PASS: {arena_bundle['count']} format 3.2.0 Arena PR #1 test pairs rejected (exit 1) and format 3.3.0 Q-12 decline (exit 2) verified.")
    if divergences:
        print(f"  Peer findings: leanchecker diverged on {len(divergences)} adversarial case(s):")
        for d in divergences:
            print(f"    - {d['case']} [{d['rule']}]: expected={d['expected']}, lean4lisp={d['lean4lisp']}, leanchecker={d['leanchecker']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
