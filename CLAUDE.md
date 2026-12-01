# Lean4Lisp: instructions for development agents

Mission: an independent Lean 4 kernel designed to minimise the intellectual burden of trusting a machine-verified proof.

The order of priority is: soundness (a hard constraint), then auditability (the primary goal), then performance.

## Feedback loop (run before every commit)

```sh
make test            # must print "0 failures, 0 errors"
make traceability    # then: git diff --exit-code doc/TRACEABILITY.md
make tcb-size        # report any increase of the trusted code in the commit message
make mutants         # when you change kernel code: every mutant must be killed;
                     # add a mutant for each new rule or check
```

## Rules for kernel code (`src/kernel/`, plus `src/shell/verdict.lisp`)

- The kernel signals conditions. It never catches them. Only `verdict.lisp` maps conditions to verdicts.
- ACCEPTED has exactly one construction site, in `verdict.lisp`.
- Do not use `(safety 0)`, `equalp`, `ignore-errors`, `handler-case` or `handler-bind`. `test/test-tcb.lisp` enforces this.
- Write every typing rule as a `defrule` with a judgment string and a `SPEC §… TAG` reference. Write every reduction or conversion rule as a `defrule-doc` plus `with-rule`.
- The tag must exist in `SPECIFICATION.md`. A test checks this.
- In a rule, do not use variable names that differ only by case. The CL reader folds case, so `a` and `A` are the same variable. Use names such as `dom`, `body`, `arg`.
- An unsupported construct must call `unsupported`, so its verdict is UNKNOWN. Never approximate it.
- Do not add an infer-only mode or a cache unless a property test shows cache transparency.
- Every soundness defect gets a permanent regression test. Name the test after the risk ID in `SOUNDNESS.md`.

## Where things are

| Topic | Location |
|---|---|
| Rules and tags | `SPECIFICATION.md` |
| Decisions | `ARCHITECTURE.md` (ADR-NNN) |
| Risks and the TCB | `SOUNDNESS.md` |
| Plan | `ROADMAP.md` |
| Research notes | `doc/research/` |

## Tests

| Item | Description |
|---|---|
| Test framework | `test/framework.lisp`. Write `(deftest name () ...)`. Use `check` and `check-signals`. |
| Property tests | Write them with `for-all`. Replay a failure with `L4L_SEED=<n> L4L_TEST=<name> make test`. |
| Generators | `test/gen.lisp`. They build well-typed terms by construction; that discipline is the oracle. |

## Git

- Commits are signed through 1Password. If signing fails, stop and report. Never use `--no-gpg-sign` and never change the git configuration.
- Work on the `dev` branch or on a worktree branch. Do not push.
