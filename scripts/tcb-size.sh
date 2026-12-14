#!/bin/sh
# scripts/tcb-size.sh -- report the size of the trusted computing base.
# Counts code lines: non-blank lines that are not pure ;-comments.
# The TCB is src/kernel/*.lisp plus src/shell/verdict.lisp, json.lisp and
# export.lisp (SOUNDNESS.md §2.1).
set -eu
cd "$(dirname "$0")/.."
count() { awk '!/^[[:space:]]*$/ && !/^[[:space:]]*;/' "$1" | wc -l | tr -d ' '; }
total=0
printf '%-32s %6s\n' "TCB file" "code"
for f in $(fd -e lisp . src/kernel | sort) src/shell/verdict.lisp src/shell/json.lisp src/shell/export.lisp; do
  n=$(count "$f"); total=$((total + n))
  printf '%-32s %6s\n' "$f" "$n"
done
printf '%-32s %6s\n' "TOTAL (trusted)" "$total"
shell=0
for f in $(fd -e lisp . src/shell | rg -v 'verdict|json|export' | sort); do
  shell=$((shell + $(count "$f")))
done
printf '%-32s %6s\n' "untrusted shell" "$shell"

# Second report: the certified path TCB (doc/design/calculus.md §9).  It is
# every kernel/*.kc file plus ONE reference interpreter.  All three interpreters
# are shown; a reader trusts one of them.  Python lines count if they are not
# blank and not pure #-comments; C lines count if they are not blank and not
# pure //- or /*-comment lines.  Docstrings count as code (conservative).
countpy() { awk '!/^[[:space:]]*$/ && !/^[[:space:]]*#/' "$1" | wc -l | tr -d ' '; }
countc()  { awk '!/^[[:space:]]*$/ && !/^[[:space:]]*(\/\/|\/\*|\*)/' "$1" | wc -l | tr -d ' '; }
echo
printf '%-32s %6s\n' "certified path TCB" "code"
kc=0
for f in $(fd -e kc . kernel | sort); do
  n=$(count "$f"); kc=$((kc + n))
  printf '%-32s %6s\n' "$f" "$n"
done
printf '%-32s %6s\n' "TOTAL kernel/*.kc" "$kc"
nl=$(count kc/ref/interp.lisp)
np=$(countpy kc/ref/interp.py)
nc=$(countc kc/ref/interp.c)
printf '%-32s %6s\n' "kc/ref/interp.lisp" "$nl"
printf '%-32s %6s\n' "kc/ref/interp.py" "$np"
printf '%-32s %6s\n' "kc/ref/interp.c" "$nc"
printf '%-32s %6s\n' "TOTAL with interp.lisp" "$((kc + nl))"
printf '%-32s %6s\n' "TOTAL with interp.py" "$((kc + np))"
printf '%-32s %6s\n' "TOTAL with interp.c (no CL)" "$((kc + nc))"

# Third report: the parts of the certified trust chain that are still in
# Common Lisp (SOUNDNESS.md §2.4, items 6 and 7): the driver that passes
# values between KC runs (kc-driver.lisp) and the verdict mapping.  Since
# ADR-024 the reader is kernel/export.kc (counted above) after the JSON step
# of the interpreter (part i, counted above); json.lisp, export.lisp and
# kc-bridge.lisp are the differential oracle only.
echo
printf '%-32s %6s\n' "certified path, CL dependencies" "code"
cl=0
for f in src/shell/kc-driver.lisp src/shell/verdict.lisp; do
  n=$(count "$f"); cl=$((cl + n))
  printf '%-32s %6s\n' "$f" "$n"
done
printf '%-32s %6s\n' "TOTAL CL dependencies" "$cl"
printf '%-32s %6s\n' "TOTAL certified (interp.lisp)" "$((kc + nl + cl))"
