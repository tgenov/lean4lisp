# KC-BSP

Can KC-dependent type checking expose useful bulk-synchronous parallelism while preserving the audit boundary?

The performance investigation is paused. See the [restart gates](SPECIFICATION.md#restart-gates).

- [Original mandate](MANDATE.md)
- [Research specification and falsifiable hypotheses](SPECIFICATION.md)
- [Literature review](LITERATURE.md)
- [Instrumentation and metrics](INSTRUMENTATION.md)
- [Bulk-synchronous machine proposal and proof obligations](MACHINE.md)
- [Initial experimental report](REPORT.md)

## Reproduce

Requires Python 3.11 or later and SBCL. Run from the repository root. The pilot used Python 3.12.6 and SBCL 2.6.11. Allow several minutes and memory for the input encoding, interpreter tables and trace analysis. Use a fresh output directory per run.

```sh
mkdir -p research/kc-bsp/runs/pilot
curl -fLsS https://arena.lean-lang.org/round/2026-09/lean-arena-tests.tar.gz \
  -o research/kc-bsp/runs/arena-2026-09.tar.gz
PYTHONHASHSEED=0 python3 research/kc-bsp/bench.py \
  research/kc-bsp/runs/arena-2026-09.tar.gz research/kc-bsp/runs/pilot \
  --repeats 1 --save-traces
python3 research/kc-bsp/summarize.py research/kc-bsp/runs/pilot/results.json \
  > research/kc-bsp/runs/pilot/summary.json
```

The archive and selected members are identified in [corpus.json](corpus.json). The runner verifies the archive before reading it. The report records the exact core revision and input hashes. Use `--sbcl /path/to/sbcl` for a specific installation. Increase `--repeats` for timing comparisons and `--fuel` or `--node-limit` for a separately labeled resource-limit sensitivity run. To smoke test, append `--match 107_proof`. The repository's [cross-engine baseline](../../kc/test/kernel-bench.lisp) can be run separately with `make kc-kernel-bench ARENA_DIR=...` on a directory of extracted NDJSON inputs.

The offline analyzer and simulator accept a single saved graph. Processor counts can be any positive integers. Barrier costs are nonnegative fractions of a unit work step.

```sh
python3 research/kc-bsp/graph.py \
  research/kc-bsp/runs/pilot/good/tutorial/107_proofIrrelevanceUnderBinder/00006.json \
  --processors 1 8 32 256 1024 --barriers 0 0.1 1
python3 research/kc-bsp/test_research.py
```

The [production checkout](../../) supplies the input reader, bridge and canonical KC program. This directory uses the existing Python and Common Lisp toolchains and has no production entry point.
