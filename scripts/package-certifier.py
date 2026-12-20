#!/usr/bin/env -S python3 -I
"""package-certifier.py -- Build & self-test standalone zero-dependency certifier tarball (M3).

Bundles:
  - bin/kc-interp, bin/kc-native, bin/kc-variant-*, bin/ndjson-fast
  - bin/l4l-grade, bin/l4l-referee, bin/l4l-propose-outline, bin/l4l-census, bin/l4l-certify
  - kernel/*.kc, kc/ref/interp.c
  - scripts/comprehension.py, scripts/census.py
  - test/data/export/poly-id.ndjson

Zero SBCL, zero Lean 4 runtime, and zero `elan` required on target machines.
"""

import argparse
import hashlib
import json
import os
import pathlib
import platform
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

KC_KERNEL_ORDER = [
    "name", "level", "expr", "subst", "context", "env",
    "reduce", "defeq", "literal", "infer", "decl",
    "inductive", "nested", "quot", "export",
]

VARIANT_NAMES = [
    "no-proof-irrel",
    "no-eta",
    "no-k-iota",
    "no-struct-eta",
    "no-unit-eta",
    "no-natop",
    "no-quot-reduce",
    "no-impredicative-prop",
    "no-prop-singleton-elim",
    "profile-hott",
    "profile-rocq",
    "profile-agda",
    "profile-pure-mltt",
]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def ensure_binaries_built():
    if not (ROOT / "build" / "kc-interp").is_file():
        subprocess.run(["make", "kc-c"], cwd=ROOT, check=True)
    if not (ROOT / "build" / "kc-native").is_file():
        subprocess.run(["make", "kc-native"], cwd=ROOT, check=True)
    if not (ROOT / "build" / "ndjson-fast").is_file():
        subprocess.run(["make", "ndjson-fast"], cwd=ROOT, check=True)

    import importlib.util
    spec = importlib.util.spec_from_file_location("l4l_census", str(ROOT / "scripts" / "census.py"))
    census_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(census_mod)
    census_mod.ensure_all_variants()
    for vn in VARIANT_NAMES:
        census_mod.compile_one_variant(vn)


def copy_executable(src: pathlib.Path, dst: pathlib.Path, *, do_strip: bool = True):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
    if do_strip and shutil.which("strip"):
        subprocess.run(["strip", "--strip-all", str(dst)], capture_output=True)
    dst.chmod(dst.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def write_wrapper(dst: pathlib.Path, body: str):
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(body, encoding="utf-8")
    dst.chmod(0o755)


def build_bundle(out_tarball: pathlib.Path) -> dict:
    ensure_binaries_built()
    out_tarball.parent.mkdir(parents=True, exist_ok=True)

    bundle_name = out_tarball.name
    if bundle_name.endswith(".tar.gz"):
        bundle_name = bundle_name[:-7]
    elif bundle_name.endswith(".tgz"):
        bundle_name = bundle_name[:-4]

    with tempfile.TemporaryDirectory(prefix="l4l-dist-") as td:
        stage = pathlib.Path(td) / bundle_name
        bin_dir = stage / "bin"
        k_dir = stage / "kernel"
        kc_ref_dir = stage / "kc" / "ref"
        sc_dir = stage / "scripts"
        td_dir = stage / "test" / "data" / "export"

        for d in (bin_dir, k_dir, kc_ref_dir, sc_dir, td_dir):
            d.mkdir(parents=True, exist_ok=True)

        # 1. Stripped C11 binaries
        copy_executable(ROOT / "build" / "kc-interp", bin_dir / "kc-interp")
        copy_executable(ROOT / "build" / "kc-native", bin_dir / "kc-native")
        copy_executable(ROOT / "build" / "ndjson-fast", bin_dir / "ndjson-fast")
        for vn in VARIANT_NAMES:
            copy_executable(ROOT / "build" / f"kc-variant-{vn}", bin_dir / f"kc-variant-{vn}")

        # 2. KC kernel sources + C11 reference interpreter source (for referee-packet verify.sh)
        for k in KC_KERNEL_ORDER:
            shutil.copy2(ROOT / "kernel" / f"{k}.kc", k_dir / f"{k}.kc")
        shutil.copy2(ROOT / "kc" / "ref" / "interp.c", kc_ref_dir / "interp.c")

        # 3. Zero-dependency Python 3 driver scripts + smoke fixture
        shutil.copy2(ROOT / "scripts" / "comprehension.py", sc_dir / "comprehension.py")
        shutil.copy2(ROOT / "scripts" / "census.py", sc_dir / "census.py")
        shutil.copy2(ROOT / "test" / "data" / "export" / "poly-id.ndjson", td_dir / "poly-id.ndjson")

        # 4. Zero-SBCL executable CLI wrappers
        write_wrapper(bin_dir / "l4l-grade", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 -I "$ROOT/scripts/comprehension.py" grade "$@"
""")
        write_wrapper(bin_dir / "l4l-referee", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 -I "$ROOT/scripts/comprehension.py" referee-packet "$@"
""")
        write_wrapper(bin_dir / "l4l-propose-outline", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 -I "$ROOT/scripts/comprehension.py" propose-outline "$@"
""")
        write_wrapper(bin_dir / "l4l-census", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec "$ROOT/bin/ndjson-fast" census --bin-dir "$ROOT/bin" "$@"
""")
        write_wrapper(bin_dir / "l4l-port-plan", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec "$ROOT/bin/ndjson-fast" port-plan --bin-dir "$ROOT/bin" "$@"
""")
        write_wrapper(bin_dir / "l4l-badge", """#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
exec "$ROOT/bin/ndjson-fast" badge --bin-dir "$ROOT/bin" "$@"
""")
        kfiles_rel = " ".join(f'"$ROOT/kernel/{k}.kc"' for k in KC_KERNEL_ORDER)
        write_wrapper(bin_dir / "l4l-certify", f"""#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
if [ "$#" -lt 1 ]; then
  echo "usage: l4l-certify (check | check-ref | show | port-plan | badge | grade | propose-outline | referee-packet | check-outline | check-spec | slice | opaque-slice | opaque-probe | axiom-strata | bottlenecks | census) [args...]" >&2
  exit 4
fi
CMD="$1"
shift
case "$CMD" in
  check)
    exec "$ROOT/bin/kc-native" --check-export "$@"
    ;;
  check-ref)
    exec "$ROOT/bin/kc-interp" {kfiles_rel} --check-export "$@"
    ;;
  show)
    if [ "$#" -lt 2 ]; then
      echo "usage: l4l-certify show FILE.ndjson NAME [--hashes] [--strict-names]" >&2
      exit 4
    fi
    FILE="$1"; NAME="$2"; shift 2
    exec "$ROOT/bin/kc-interp" {kfiles_rel} --check-export "$FILE" --show "$NAME" "$@"
    ;;
  port-plan|badge|census)
    exec "$ROOT/bin/ndjson-fast" "$CMD" --bin-dir "$ROOT/bin" "$@"
    ;;
  grade|propose-outline|referee-packet|check-outline|check-spec|slice|opaque-slice|opaque-probe|axiom-strata|bottlenecks)
    exec python3 -I "$ROOT/scripts/comprehension.py" "$CMD" "$@"
    ;;
  *)
    echo "error: unknown l4l-certify subcommand: $CMD" >&2
    exit 4
    ;;
esac
""")

        (stage / "README.md").write_text(
            "# Lean4Lisp Portable Certifier, Grader & Referee Suite\n\n"
            "Standalone zero-SBCL, zero-Lean-runtime, zero-`elan` C11 + Python 3 verification appliance.\n\n"
            "## Entry Points (`bin/`)\n\n"
            "- `bin/l4l-grade`: Zero-trust AI / contest proof submission grader (`PASS` / `SPOOF_DETECTED` / `AXIOM_VIOLATION` / `KERNEL_REJECTED`).\n"
            "- `bin/l4l-propose-outline`: Automatic narrow-waist milestone outline discovery (`Cooper-Harvey-Kennedy` dominator partitioning).\n"
            "- `bin/l4l-referee`: Self-contained Referee Packet generator (`REFEREE.md`, `manifest.json`, `verify.sh`).\n"
            "- `bin/l4l-census`: Certified 9-variant Foundational Census & Badge profiler (`--target THM [--opaque-prune]`).\n"
            "- `bin/l4l-port-plan`: Pure C11 Foundational Portability & What-If Shim Surgery Planner (`--profile hott|rocq|agda|constructive|pure-mltt`).\n"
            "- `bin/l4l-badge`: Pure C11 CI Foundational Scorecard, Pollack SHA-256 Pin Verifier & SVG/Markdown Badge Emitter.\n"
            "- `bin/l4l-certify`: Unified zero-SBCL CLI (`check`, `check-ref`, `show`, `port-plan`, `badge`, `grade`, `propose-outline`, `referee-packet`, `census`, ...).\n",
            encoding="utf-8",
        )

        # Record per-file SHA-256 manifest
        files_manifest = []
        for p in sorted(stage.rglob("*")):
            if p.is_file():
                rel = str(p.relative_to(stage))
                files_manifest.append({
                    "path": rel,
                    "bytes": p.stat().st_size,
                    "sha256": sha256_file(p),
                })
        manifest = {
            "format": "lean4lisp-certifier-dist-1.0",
            "bundle": bundle_name,
            "file_count": len(files_manifest),
            "files": files_manifest,
        }
        (stage / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        # Create deterministic gzipped tarball (-9 compression)
        with open(out_tarball, "wb") as raw_out:
            import gzip
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw_out, compresslevel=9, mtime=0) as gz:
                with tarfile.open(mode="w", fileobj=gz) as tf:
                    for p in sorted(stage.rglob("*")):
                        arcname = f"{bundle_name}/{p.relative_to(stage)}"
                        ti = tf.gettarinfo(str(p), arcname=arcname)
                        ti.uid = 0
                        ti.gid = 0
                        ti.uname = "root"
                        ti.gname = "root"
                        ti.mtime = 0
                        if p.is_file():
                            with open(p, "rb") as pf:
                                tf.addfile(ti, pf)
                        else:
                            tf.addfile(ti)

    tar_bytes = out_tarball.stat().st_size
    tar_sha = sha256_file(out_tarball)
    sha_path = pathlib.Path(str(out_tarball) + ".sha256")
    sha_path.write_text(f"{tar_sha}  {out_tarball.name}\n", encoding="utf-8")
    print(f"[dist-certifier] Built {out_tarball} ({tar_bytes / (1024 * 1024):.2f} MiB, sha256={tar_sha[:16]}...)")
    if tar_bytes >= 6 * 1024 * 1024:
        raise RuntimeError(f"tarball exceeds 6 MiB budget (16 C11 binaries): {tar_bytes} bytes")
    return {"tarball": str(out_tarball), "bytes": tar_bytes, "sha256": tar_sha, "bundle": bundle_name}


def self_test_bundle(tarball: pathlib.Path, bundle_name: str):
    """Unpack tarball into an isolated temp dir with SBCL/Lean/elan masked out of PATH and test all tools."""
    print("[dist-certifier] Running zero-SBCL / zero-Lean isolated self-test...")
    with tempfile.TemporaryDirectory(prefix="l4l-dist-test-") as td:
        td_path = pathlib.Path(td)
        with tarfile.open(tarball, "r:gz") as tf:
            tf.extractall(td_path)
        broot = td_path / bundle_name

        # Build a restricted PATH symlink directory excluding sbcl, lean, lake, elan
        safe_bin = td_path / "safe-path"
        safe_bin.mkdir()
        for tool in ("sh", "env", "python3", "cc", "gcc", "clang", "ld", "as", "ar", "rm", "mkdir", "cp", "dirname"):
            real = shutil.which(tool)
            if real:
                (safe_bin / tool).symlink_to(real)
        env = dict(os.environ)
        env["PATH"] = str(safe_bin)
        for k in ("L4L_KC_C_INTERP", "L4L_KC_C_NATIVE", "L4L_NDJSON_FAST", "L4L_VARIANT_DIR"):
            env.pop(k, None)

        poly = str(broot / "test" / "data" / "export" / "poly-id.ndjson")

        # 1. l4l-certify check & check-ref
        for sub in ("check", "check-ref"):
            p = subprocess.run([str(broot / "bin" / "l4l-certify"), sub, poly],
                               cwd=td_path, env=env, capture_output=True, text=True)
            assert p.returncode == 0, f"l4l-certify {sub} failed:\n{p.stdout}\n{p.stderr}"

        # 2. l4l-census on poly-id.ndjson (declares axiom P, axiom p, def id, thm id_p: 4/4 accepted across all 6 variants)
        c_out = td_path / "census.json"
        pc = subprocess.run([str(broot / "bin" / "l4l-census"), poly, "-o", str(c_out), "--jobs", "2"],
                            cwd=td_path, env=env, capture_output=True, text=True)
        assert pc.returncode == 0, f"l4l-census failed:\n{pc.stdout}\n{pc.stderr}"
        cdata = json.loads(c_out.read_text(encoding="utf-8"))
        assert cdata["corpora"][0]["baseline"]["accepted"] == 4, cdata
        assert cdata["corpora"][0]["badges"]["hott_k_free"] is True, cdata
        assert cdata["corpora"][0]["badges"]["natop_free"] is True, cdata

        # 3. Build a synthetic theorem + spoofed submission and verify l4l-grade + l4l-referee + verify.sh
        prob = td_path / "prob.ndjson"
        good_sub = td_path / "good.ndjson"
        bad_sub = td_path / "bad.ndjson"
        prob_lines = [
            {"meta": {"format": {"version": "3.1.0"}, "exporter": {"name": "t", "version": "1"}, "lean": {"version": "4.36.0", "githash": "0"}}},
            {"in": 1, "str": {"pre": 0, "str": "P"}},
            {"in": 2, "str": {"pre": 0, "str": "x"}},
            {"in": 3, "str": {"pre": 0, "str": "Goal"}},
            {"in": 4, "str": {"pre": 0, "str": "sorryAx"}},
            {"ie": 0, "sort": 0},
            {"ie": 1, "bvar": 0},
            {"ie": 2, "bvar": 1},
            {"ie": 3, "forallE": {"name": 2, "type": 1, "body": 2, "binderInfo": "default"}},
            {"ie": 4, "forallE": {"name": 1, "type": 0, "body": 3, "binderInfo": "default"}},
            {"ie": 5, "const": {"name": 1, "us": []}},
            {"ie": 6, "forallE": {"name": 2, "type": 5, "body": 5, "binderInfo": "default"}},
            {"ie": 7, "lam": {"name": 2, "type": 5, "body": 1, "binderInfo": "default"}},
            {"ie": 8, "const": {"name": 4, "us": []}},
            {"def": {"name": 1, "levelParams": [], "type": 0, "value": 4, "hints": {"regular": 1}, "safety": "safe", "all": [1]}},
        ]
        prob.write_text(
            "\n".join(json.dumps(x, separators=(",", ":")) for x in (
                prob_lines + [
                    {"axiom": {"name": 4, "levelParams": [], "type": 6, "isUnsafe": False}},
                    {"thm": {"name": 3, "levelParams": [], "type": 6, "value": 8, "all": [3]}},
                ]
            )) + "\n",
            encoding="utf-8",
        )
        good_sub.write_text(
            "\n".join(json.dumps(x, separators=(",", ":")) for x in (
                prob_lines + [
                    {"thm": {"name": 3, "levelParams": [], "type": 6, "value": 7, "all": [3]}},
                ]
            )) + "\n",
            encoding="utf-8",
        )
        # Tampered submission: changes `def P` to `axiom P`!
        bad_sub.write_text(
            "\n".join(json.dumps(x, separators=(",", ":")) for x in (
                prob_lines[:-1] + [
                    {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
                    {"thm": {"name": 3, "levelParams": [], "type": 6, "value": 7, "all": [3]}},
                ]
            )) + "\n",
            encoding="utf-8",
        )

        g_good = td_path / "grade-good.json"
        pg1 = subprocess.run(
            [str(broot / "bin" / "l4l-grade"), "--problem", str(prob), "--submission", str(good_sub),
             "--theorem", "Goal", "-o", str(g_good)],
            cwd=td_path, env=env, capture_output=True, text=True,
        )
        assert pg1.returncode == 0, f"l4l-grade good failed:\n{pg1.stdout}\n{pg1.stderr}"
        assert json.loads(g_good.read_text(encoding="utf-8"))["verdict"] == "PASS"

        g_bad = td_path / "grade-bad.json"
        pg2 = subprocess.run(
            [str(broot / "bin" / "l4l-grade"), "--problem", str(prob), "--submission", str(bad_sub),
             "--theorem", "Goal", "-o", str(g_bad)],
            cwd=td_path, env=env, capture_output=True, text=True,
        )
        assert pg2.returncode == 1, f"l4l-grade bad unexpectedly passed:\n{pg2.stdout}"
        assert json.loads(g_bad.read_text(encoding="utf-8"))["verdict"] in ("AXIOM_VIOLATION", "SPOOF_DETECTED")

        # 4. Propose outline + build Referee Packet + run standalone verify.sh with zero SBCL/Lean!
        out_sexp = td_path / "auto.sexp"
        po = subprocess.run(
            [str(broot / "bin" / "l4l-propose-outline"), str(good_sub), "Goal", "-o", str(out_sexp)],
            cwd=td_path, env=env, capture_output=True, text=True,
        )
        assert po.returncode == 0, f"l4l-propose-outline failed:\n{po.stdout}\n{po.stderr}"
        rp_dir = td_path / "pkt"
        prp = subprocess.run(
            [str(broot / "bin" / "l4l-referee"), str(good_sub), str(out_sexp), "-o", str(rp_dir), "--with-census"],
            cwd=td_path, env=env, capture_output=True, text=True,
        )
        assert prp.returncode == 0, f"l4l-referee failed:\n{prp.stdout}\n{prp.stderr}"
        assert (rp_dir / "REFEREE.md").is_file()
        pv = subprocess.run(["sh", str(rp_dir / "verify.sh")], cwd=td_path, env=env, capture_output=True, text=True)
        assert pv.returncode == 0 and "REFEREE PACKET VERIFIED" in pv.stdout, f"verify.sh failed:\n{pv.stdout}\n{pv.stderr}"

        # 5. Pure C11 l4l-port-plan test with python3, sbcl, lean, AND cc completely absent from PATH!
        no_py_bin = td_path / "no-python-path"
        no_py_bin.mkdir()
        for tool in ("sh", "dirname"):
            real = shutil.which(tool)
            if real:
                (no_py_bin / tool).symlink_to(real)
        env_no_py = dict(env)
        env_no_py["PATH"] = str(no_py_bin)
        pp_json = td_path / "pp-nopy.json"
        ppp = subprocess.run(
            [str(broot / "bin" / "l4l-port-plan"), str(good_sub), "--target", "Goal",
             "--profile", "hott", "--jobs", "2", "-o", str(pp_json)],
            cwd=td_path, env=env_no_py, capture_output=True, text=True,
        )
        assert ppp.returncode == 0, f"zero-Python l4l-port-plan failed:\n{ppp.stdout}\n{ppp.stderr}"
        pp_rep = json.loads(pp_json.read_text(encoding="utf-8"))
        assert pp_rep["engine"] == "ndjson-fast-c11" and pp_rep["status"] == "ALREADY_PORTABLE", pp_rep

        # 6. Pure C11 l4l-badge test (SVG + BADGES.md + Pollack STATEMENT_SHA256 pin check) with zero Python!
        bd_dir = td_path / "badges-nopy"
        pbd = subprocess.run(
            [str(broot / "bin" / "l4l-badge"), str(good_sub), "--target", "Goal",
             "--no-axioms", "--strict-names", "--out-dir", str(bd_dir), "--jobs", "2"],
            cwd=td_path, env=env_no_py, capture_output=True, text=True,
        )
        assert pbd.returncode == 0, f"zero-Python l4l-badge failed:\n{pbd.stdout}\n{pbd.stderr}"
        sc = json.loads((bd_dir / "scorecard.json").read_text(encoding="utf-8"))
        assert (
            sc["verdict"] == "CERTIFIED"
            and sc["badges"]["hott_ready"] is True
            and sc["badges"]["rocq_ready"] is True
            and sc["badges"]["predicative_prop"] is False  # `def P : Prop := ∀ P : Prop, P -> P` is impredicative!
        ), sc
        assert (bd_dir / "BADGES.md").is_file() and (bd_dir / "agda.svg").is_file()
        # Verify Pollack pin mismatch rejection (exit 1)
        pbd_bad = subprocess.run(
            [str(broot / "bin" / "l4l-badge"), str(good_sub), "--target", "Goal",
             "--expect-statement-sha256", "0" * 64, "--jobs", "2"],
            cwd=td_path, env=env_no_py, capture_output=True, text=True,
        )
        assert pbd_bad.returncode == 1 and "SPOOF_DETECTED" in pbd_bad.stderr, pbd_bad.stderr

        # 7. Pure C11 l4l-census test with zero Python in PATH!
        cn_json = td_path / "census-nopy.json"
        pcn = subprocess.run(
            [str(broot / "bin" / "l4l-census"), poly, "-o", str(cn_json), "--jobs", "2"],
            cwd=td_path, env=env_no_py, capture_output=True, text=True,
        )
        assert pcn.returncode == 0, f"zero-Python l4l-census failed:\n{pcn.stdout}\n{pcn.stderr}"
        cnd = json.loads(cn_json.read_text(encoding="utf-8"))
        assert cnd["engine"] == "ndjson-fast-c11" and cnd["corpora"][0]["badges"]["predicative_prop"] is True, cnd

    print("[dist-certifier] PASS: isolated zero-SBCL / zero-Lean self-test verified all bundled tools.")


def main():
    mach = platform.machine().lower() or "x86_64"
    sysname = platform.system().lower() or "linux"
    default_out = ROOT / "dist" / f"lean4lisp-certifier-{sysname}-{mach}.tar.gz"

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("-o", "--output", default=str(default_out), help="output .tar.gz path")
    ap.add_argument("--self-test", action="store_true", help="run isolated zero-SBCL/Lean self-test on tarball")
    args = ap.parse_args()

    out_path = pathlib.Path(args.output).resolve()
    info = build_bundle(out_path)
    if args.self_test:
        self_test_bundle(out_path, info["bundle"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
