# Research notes: export format and Lean Kernel Arena

Status: research record, 2026-11-30. Sources read at these revisions:

- `leanprover/lean4export` HEAD 26cd00e (2026-11-30). Deprecated. Since Lean v4.35.0 the exporter is in core (`leanexport` binary, `src/LeanExport/Basic.lean`). Output is identical.
- `leanprover/lean-kernel-arena` HEAD e38a7d3 (2026-11-30).
- https://lean-lang.org/doc/reference/latest/External-Kernels/ and `ValidatingProofs/`.

## Export format version 3.1.0

The file is NDJSON. Line 1 is the header:

```
{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"…","version":"4.36.0"}}}
```

Key order is not fixed. Hand-made files use other exporter names (for example `"handcrafted"`).

### Index tables

| Table | Key | Predefined |
|---|---|---|
| Names | `"in"` | 0 = anonymous |
| Levels | `"il"` | 0 = zero |
| Exprs | `"ie"` | none |

- A duplicate index definition must be rejected.
- A definition must come before every use.
- A use of an undefined index must be rejected.
- Indices can be sparse and out of order (arena tests `other/sparse-name-index`, `other/level-index-out-of-order`). Use hash tables.

### Records

Names: `{"str":{"pre":N,"str":S},"in":k}`, `{"num":{"pre":N,"i":int},"in":k}`.

Levels: `{"succ":L,"il":k}`, `{"max":[L1,L2],"il":k}`, `{"imax":[L1,L2],"il":k}`, `{"param":NameIdx,"il":k}`.

Exprs:

- `{"bvar":int,"ie":k}`
- `{"sort":L,"ie":k}`
- `{"const":{"name":N,"us":[L…]},"ie":k}`
- `{"app":{"fn":E,"arg":E},"ie":k}`
- `{"lam":{"name":N,"type":E,"body":E,"binderInfo":B},"ie":k}`; `forallE` has the same fields. `B` ∈ `default|implicit|strictImplicit|instImplicit`.
- `{"letE":{"name":N,"type":E,"value":E,"body":E,"nondep":bool},"ie":k}`
- `{"proj":{"typeName":N,"idx":int,"struct":E},"ie":k}`
- `{"natVal":"123","ie":k}` (decimal string)
- `{"strVal":"…","ie":k}`
- `{"mdata":{"expr":E,"data":{…}},"ie":k}` (only with `--export-mdata`)

No fvars, no mvars.

Declarations (no index key):

- `{"axiom":{"name","levelParams","type","isUnsafe"}}`
- `{"def":{"name","levelParams","type","value","hints","safety","all"}}`; `hints` ∈ `"opaque"|"abbrev"|{"regular":int}`; `safety` ∈ `unsafe|safe|partial`.
- `{"thm":{"name","levelParams","type","value","all"}}`
- `{"opaque":{"name","levelParams","type","value","isUnsafe","all"}}`
- `{"quot":{"name","levelParams","type","kind"}}`; `kind` ∈ `type|ctor|lift|ind`. The exporter emits `Eq` first, then `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`.
- `{"inductive":{"types":[…],"ctors":[…],"recs":[…]}}`, one record per mutual group.
  - InductiveVal: `name, levelParams, type, numParams, numIndices, all, ctors, numNested, isRec, isReflexive, isUnsafe`
  - ConstructorVal: `name, levelParams, type, induct, cidx, numParams, numFields, isUnsafe`
  - RecursorVal: `name, levelParams, type, all, numParams, numIndices, numMotives, numMinors, rules, k, isUnsafe`
  - RecursorRule: `{"ctor":N,"nfields":int,"rhs":E}`

Version trap: format 3.0.0 used `inductiveVals`, `constructorVals`, `recursorVals`.

## Arena checker contract

- Registration: `checkers/<name>.yaml`, schema `schemas/checker.json`. Required: `run`, `language`. Common Lisp is not in the `language` enum (needs a schema PR).
- `build` and `run` are shell commands in the checker's `src` directory. `$IN` is the `.ndjson` path.
- Exit codes: 0 = accepted, 1 = rejected, 2 = declined (not counted), other = error.
- A timeout gives status `timeout` (scored like error). Do not wrap `run` in `timeout`.
- Ranking: (1) fewest wrong accepts, (2) fewest wrong rejects, (3) mathlib time, (4) fewest declines.

Note: a file holds many declarations, but the arena verdict is one exit code for the whole file.

## Test categories

Tests are built with Lean v4.36.0: tutorial, bugs, corner-cases (outcome `either`), perf, other, and large corpora (init-prelude, init, std, mathlib, …).

Notable reject tests: `orphan-ctor`, `orphan-rec`, `inductive-forged-all`, `inductive-split-all`, `extra-rec`, `nat-rec-k-lie`, `rec-k-lie`, `nat-rec-rules`, `rec-rule-wrong-arg`, `rec-missing-ih`, `unit-rec-rule`, `nested-rec-hijack`, `nested-rec-rule-nfields`, `ctor-num-fields`, `inductive-undeclared-universe`, `const-level-arity`, `constlevels`, `loose-bvar-value`, `quot-bad-type`, `large-elim-param`, `large-elim-prop-bool`, `proj-non-structure`, `proj-of-prop`, `level-imax-leq`, `level-imax-normalization`, `nat-shift-huge`, `nat-log2-not-native`, `nat-lit-add-bad`, `str-lit-utf8-bad`, `nested-name-capture`, `open-term-cache-context`, `pi-closure-context`, `closure-level-subst`.

Conclusion: export data that is redundant (recursors, `all`, `k`, `isRec`, `cidx`, counts) is untrusted. Regenerate or verify it.

Init.Prelude: the arena promises that its declarations are absent or come from an official release. A checker may use this to identify `Nat` and `String` for the literal extensions.

## Axioms

`ValidatingProofs/`: expected axioms are `propext`, `Classical.choice`, `Quot.sound`. `sorryAx` means an incomplete proof. Native evaluation adds axioms with `_native` in the name (v4.35.0 and later).

## Local toolchains

- `lean --version` = 4.11.0 (elan `stable`).
- `leanprover--lean4---v4.34.1` is installed. It has no `leanexport`.
- For exports: install `leanprover/lean4:v4.36.0`, then `lake env "$(elan which leanexport)" Mod > out.ndjson`. Reference verdict: `leanchecker --from-export out.ndjson`.

## Evidence log

- 2026-12-01: `tutorial/Tutorial.lean` has `bad_decl nonPropThm` ("The type of a theorem has to be a proposition", type `Sort 0`). This confirms D-THM.
