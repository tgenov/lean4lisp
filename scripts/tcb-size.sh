#!/bin/sh
# scripts/tcb-size.sh -- report the size of the trusted computing base.
# Counts code lines: non-blank lines that are not pure ;-comments.
# The TCB is src/kernel/*.lisp plus src/shell/verdict.lisp (SOUNDNESS.md §2).
set -eu
cd "$(dirname "$0")/.."
count() { awk '!/^[[:space:]]*$/ && !/^[[:space:]]*;/' "$1" | wc -l | tr -d ' '; }
total=0
printf '%-32s %6s\n' "TCB file" "code"
for f in $(fd -e lisp . src/kernel | sort) src/shell/verdict.lisp; do
  n=$(count "$f"); total=$((total + n))
  printf '%-32s %6s\n' "$f" "$n"
done
printf '%-32s %6s\n' "TOTAL (trusted)" "$total"
shell=0
for f in $(fd -e lisp . src/shell | rg -v verdict.lisp | sort); do
  shell=$((shell + $(count "$f")))
done
printf '%-32s %6s\n' "untrusted shell" "$shell"
