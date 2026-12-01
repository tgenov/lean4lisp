#!/bin/sh
# scripts/kc-diff.sh -- differential test of the three KC paths (kc/test/diff.py).
# Every test case and every generated program must give byte-identical
# results on the CL reference, the Python reference and the compiled path.
set -eu
cd "$(dirname "$0")/.."
exec python3 -I kc/test/diff.py "$@"
