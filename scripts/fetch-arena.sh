#!/bin/sh
# fetch-arena.sh -- download the Lean Kernel Arena test corpus into corpus/arena/.
#
# The script:
#   1. downloads lean-arena-tests.tar.gz and results.json;
#   2. stops if a tar member is not a regular file at good/... or bad/...;
#   3. extracts into a temporary directory;
#   4. stops if the corpus digest is not equal to the pinned value;
#   5. checks each test file against the per-test sha256 and outcome in
#      results.json;
#   6. only then replaces corpus/arena/, writes corpus/arena/SHA256 and
#      prints it.
#
# On a second run, the script verifies corpus/arena/SHA256 and the corpus
# digest, and does not download again. Use FORCE=1 to download again.
#
# The downloaded files are untrusted data. The script does not execute them.
#
# The pin is on the content, not on the bytes of the download. The arena
# rebuilds the live tarball and results.json on each push, so their bytes
# change (tar mtimes, commit URLs, other checkers' results) when no test
# changes. Upstream has no immutable URL for the live test set: the only
# release is the closed round
#   https://arena.lean-lang.org/round/2026-09/lean-arena-tests.tar.gz
# (GitHub release round-2026-09), a smaller, older test set.
#
# The corpus digest is the sha256 of the lines "<sha256>  <path>\n", one for
# each file under good/ and bad/, sorted by path (bytes). The directory is
# the expected outcome, so the digest covers each test file and its expected
# verdict. Shell equivalent, in the corpus directory:
#   find good bad -type f | LC_ALL=C sort | xargs sha256sum | sha256sum
# If the digest check fails, the tests changed upstream: diff the new tests
# against the pinned corpus (added, removed, changed, expected verdicts),
# then update CORPUS_DIGEST and doc/research/arena-corpus.md.
#
# Override for a different snapshot (the byte pins are optional):
#   ARENA_TARBALL_URL=... ARENA_RESULTS_URL=... ARENA_CORPUS_DIGEST=... \
#   [ARENA_TARBALL_SHA256=... ARENA_RESULTS_SHA256=...] scripts/fetch-arena.sh

set -eu

TARBALL_URL=${ARENA_TARBALL_URL:-https://arena.lean-lang.org/lean-arena-tests.tar.gz}
RESULTS_URL=${ARENA_RESULTS_URL:-https://arena.lean-lang.org/results.json}
# 238 tests (140 good, 98 bad); arena revisions e38a7d3f (2026-11-30) and
# 215fcdc4 (2026-12-03) have this same content.
CORPUS_DIGEST=${ARENA_CORPUS_DIGEST:-5a6c139b6b44774a6a4ae7f23840a6aa70c82f840fc79bfecfef5bb260b2704e}
TARBALL_SHA256=${ARENA_TARBALL_SHA256:-}
RESULTS_SHA256=${ARENA_RESULTS_SHA256:-}

ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST="$ROOT/corpus/arena"

sha256() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | cut -d' ' -f1
    else
        sha256sum "$1" | cut -d' ' -f1
    fi
}

fail() {
    echo "fetch-arena: ERROR: $*" >&2
    exit 1
}

# The corpus digest of directory $1 (see the header).
corpus_digest() {
    python3 -I - "$1" <<'EOF'
import hashlib, pathlib, sys
d = pathlib.Path(sys.argv[1])
lines = []
for top in ("good", "bad"):
    if not (d / top).is_dir() or (d / top).is_symlink():
        sys.exit(f"fetch-arena: ERROR: {top}/ missing in {d}")
    for p in (d / top).rglob("*"):
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            sys.exit(f"fetch-arena: ERROR: {p} is not a regular file or directory")
        if p.is_file():
            rel = p.relative_to(d).as_posix()
            lines.append((rel.encode(), f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {rel}\n"))
lines.sort()
print(hashlib.sha256("".join(l for _, l in lines).encode()).hexdigest())
EOF
}

check_digest() {
    got=$(corpus_digest "$1") || exit 1
    [ "$got" = "$CORPUS_DIGEST" ] || fail "corpus digest is $got, pinned $CORPUS_DIGEST.
The tests changed upstream. Examine the new tests, then update the pin in $0."
}

# --- Re-run: verify what is there. ---------------------------------------
if [ -f "$DEST/SHA256" ] && [ "${FORCE:-0}" != 1 ]; then
    echo "fetch-arena: $DEST exists; verifying (FORCE=1 downloads again)"
    while read -r sum file; do
        [ -f "$DEST/$file" ] || fail "missing $DEST/$file"
        [ "$(sha256 "$DEST/$file")" = "$sum" ] || fail "sha256 mismatch for $file"
    done < "$DEST/SHA256"
    check_digest "$DEST"
    cat "$DEST/SHA256"
    echo "fetch-arena: OK (corpus digest $CORPUS_DIGEST)"
    exit 0
fi

# --- Download into a new, empty temporary directory. ---------------------
TMP=$(mktemp -d "${TMPDIR:-/tmp}/fetch-arena.XXXXXX")
trap 'rm -rf "$TMP"' EXIT INT TERM
NEW="$TMP/arena"
mkdir "$NEW"

echo "fetch-arena: downloading $TARBALL_URL"
curl --fail --silent --show-error --location -o "$TMP/lean-arena-tests.tar.gz" "$TARBALL_URL"
echo "fetch-arena: downloading $RESULTS_URL"
curl --fail --silent --show-error --location -o "$TMP/results.json" "$RESULTS_URL"

if [ -n "$TARBALL_SHA256" ]; then
    got=$(sha256 "$TMP/lean-arena-tests.tar.gz")
    [ "$got" = "$TARBALL_SHA256" ] || fail "tarball sha256 is $got, pinned $TARBALL_SHA256"
fi
if [ -n "$RESULTS_SHA256" ]; then
    got=$(sha256 "$TMP/results.json")
    [ "$got" = "$RESULTS_SHA256" ] || fail "results.json sha256 is $got, pinned $RESULTS_SHA256"
fi

# --- Check the tar members before extraction. ----------------------------
# Every member must be a regular file ('-' in the mode column) or a
# directory, with a safe relative path under good/ or bad/.
tar -tvzf "$TMP/lean-arena-tests.tar.gz" | cut -c1 | sort -u | while read -r t; do
    case "$t" in
        -|d) ;;
        *) fail "tarball has a member of type '$t' (not a regular file)" ;;
    esac
done
bad_names=$(tar -tzf "$TMP/lean-arena-tests.tar.gz" \
    | LC_ALL=C awk '!/^(good|bad)(\/[A-Za-z0-9._-]+)*\/?$/ || /(^|\/)\.\.?(\/|$)/' )
[ -z "$bad_names" ] || fail "tarball has unsafe member names:
$bad_names"

# --- Extract into the temporary directory and check the content. ---------
tar -xzf "$TMP/lean-arena-tests.tar.gz" -C "$NEW"
mv "$TMP/lean-arena-tests.tar.gz" "$TMP/results.json" "$NEW/"
check_digest "$NEW"

# --- Check each test file against its sha256 in results.json. ------------
python3 -I - "$NEW" <<'EOF'
import hashlib, json, pathlib, sys
dest = pathlib.Path(sys.argv[1])
tests = {t["name"]: t for t in json.loads((dest / "results.json").read_text())["tests"]}
bad, n = [], 0
for p in sorted(dest.glob("*/**/*.ndjson")):
    rel = p.relative_to(dest)
    name = str(rel.relative_to(rel.parts[0]).with_suffix(""))
    t = tests.get(name)
    if t is None:
        bad.append(f"{rel}: not in results.json")
        continue
    want = {"good": "accept", "bad": "reject"}[rel.parts[0]]
    if t.get("outcome") != want:
        bad.append(f"{rel}: results.json outcome is {t.get('outcome')}")
    if t.get("sha256") and hashlib.sha256(p.read_bytes()).hexdigest() != t["sha256"]:
        bad.append(f"{rel}: sha256 differs from results.json")
    n += 1
if bad:
    print("fetch-arena: ERROR:\n  " + "\n  ".join(bad), file=sys.stderr)
    sys.exit(1)
print(f"fetch-arena: {n} test files agree with results.json (sha256 and outcome)")
EOF

( cd "$NEW" && for f in lean-arena-tests.tar.gz results.json; do
      echo "$(sha256 "$f") $f"
  done ) > "$NEW/SHA256"

# --- Every check passed: replace corpus/arena/. --------------------------
rm -rf "$DEST"
mkdir -p "$(dirname "$DEST")"
mv "$NEW" "$DEST"
cat "$DEST/SHA256"
echo "fetch-arena: OK ($DEST, corpus digest $CORPUS_DIGEST)"
