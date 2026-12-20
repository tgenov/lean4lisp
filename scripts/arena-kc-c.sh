#!/bin/sh
# scripts/arena-kc-c.sh -- Standalone C11 + KC Lean Kernel Arena runner (OP-9).
#
# Zero SBCL, zero Lean, zero external library dependencies: runs the certified
# C11 CEK reference interpreter (`build/kc-interp`) directly on the 15 verified
# `kernel/*.kc` source files.
#
# Accepts the file path as $1, or via $IN (Lean Kernel Arena contract), or
# reads NDJSON from stdin when neither is given (or when path is "-").
#
# Exit codes (Lean Kernel Arena contract):
#   0 = ACCEPTED
#   1 = REJECTED
#   2 = DECLINED / UNKNOWN (unsupported feature or resource limit)
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
BIN="${KC_BIN:-$ROOT/build/kc-interp}"
JOBS="${KC_ARENA_JOBS:-4}"

INPUT="${1:-${IN:-}}"
TMPFILE=""
cleanup() {
    if [ -n "$TMPFILE" ] && [ -f "$TMPFILE" ]; then
        rm -f -- "$TMPFILE"
    fi
}
trap cleanup EXIT INT TERM

if [ -z "$INPUT" ] || [ "$INPUT" = "-" ]; then
    TMPFILE=$(mktemp "${TMPDIR:-/tmp}/l4l-arena-kc.XXXXXXXX.ndjson") || exit 3
    cat > "$TMPFILE"
    INPUT="$TMPFILE"
fi

set +e
"$BIN" \
    "$ROOT/kernel/name.kc" \
    "$ROOT/kernel/level.kc" \
    "$ROOT/kernel/expr.kc" \
    "$ROOT/kernel/subst.kc" \
    "$ROOT/kernel/context.kc" \
    "$ROOT/kernel/env.kc" \
    "$ROOT/kernel/quot.kc" \
    "$ROOT/kernel/literal.kc" \
    "$ROOT/kernel/reduce.kc" \
    "$ROOT/kernel/defeq.kc" \
    "$ROOT/kernel/infer.kc" \
    "$ROOT/kernel/inductive.kc" \
    "$ROOT/kernel/nested.kc" \
    "$ROOT/kernel/decl.kc" \
    "$ROOT/kernel/export.kc" \
    --check-export "$INPUT" \
    --jobs "$JOBS" \
    --shelve-theorems
RC=$?
set -e

case "$RC" in
    0) exit 0 ;;
    1) exit 1 ;;
    2) exit 2 ;;
    *) exit 2 ;;
esac
