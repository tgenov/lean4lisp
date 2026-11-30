#!/bin/sh
# fetch-arena.sh -- download the Lean Kernel Arena test corpus into corpus/arena/.
#
# The script:
#   1. downloads lean-arena-tests.tar.gz and results.json from the pinned URLs;
#   2. stops if a sha256 is not equal to the pinned value;
#   3. stops if a tar member is not a regular file at good/... or bad/...;
#   4. extracts into corpus/arena/ and checks each test file against the
#      per-test sha256 in results.json;
#   5. writes corpus/arena/SHA256 and prints it.
#
# On a second run, the script verifies corpus/arena/SHA256 and does not
# download again. Use FORCE=1 to download again.
#
# The downloaded files are untrusted data. The script does not execute them.
#
# IMPORTANT: the live URLs below are rebuilt on each arena push. If the
# upstream files change, the sha256 check fails. Then examine the new files
# and update the pins below. The archived round
#   https://arena.lean-lang.org/round/2026-09/lean-arena-tests.tar.gz
# does not change, but it is a smaller, older test set.
#
# Override for a different snapshot:
#   ARENA_TARBALL_URL=... ARENA_TARBALL_SHA256=... \
#   ARENA_RESULTS_URL=... ARENA_RESULTS_SHA256=... scripts/fetch-arena.sh

set -eu

TARBALL_URL=${ARENA_TARBALL_URL:-https://arena.lean-lang.org/lean-arena-tests.tar.gz}
TARBALL_SHA256=${ARENA_TARBALL_SHA256:-ec9c09b3042d40723b416b11414edb78e1a1813e71dd0b8920a867afe17d34b8}
RESULTS_URL=${ARENA_RESULTS_URL:-https://arena.lean-lang.org/results.json}
RESULTS_SHA256=${ARENA_RESULTS_SHA256:-a9b6a7ce9e30bb8a2099b4d6a11422056d6fd4ba3dd4a3f28b42507c035f64f2}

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

# --- Re-run: verify what is there. ---------------------------------------
if [ -f "$DEST/SHA256" ] && [ "${FORCE:-0}" != 1 ]; then
    echo "fetch-arena: $DEST exists; verifying (FORCE=1 downloads again)"
    while read -r sum file; do
        [ -f "$DEST/$file" ] || fail "missing $DEST/$file"
        [ "$(sha256 "$DEST/$file")" = "$sum" ] || fail "sha256 mismatch for $file"
    done < "$DEST/SHA256"
    [ -d "$DEST/good" ] && [ -d "$DEST/bad" ] || fail "good/ or bad/ missing; run with FORCE=1"
    cat "$DEST/SHA256"
    echo "fetch-arena: OK"
    exit 0
fi

# --- Download into a new, empty temporary directory. ---------------------
TMP=$(mktemp -d "${TMPDIR:-/tmp}/fetch-arena.XXXXXX")
trap 'rm -rf "$TMP"' EXIT INT TERM

echo "fetch-arena: downloading $TARBALL_URL"
curl --fail --silent --show-error --location -o "$TMP/lean-arena-tests.tar.gz" "$TARBALL_URL"
echo "fetch-arena: downloading $RESULTS_URL"
curl --fail --silent --show-error --location -o "$TMP/results.json" "$RESULTS_URL"

got=$(sha256 "$TMP/lean-arena-tests.tar.gz")
[ "$got" = "$TARBALL_SHA256" ] || fail "tarball sha256 is $got, pinned $TARBALL_SHA256.
Upstream changed. Examine the new tarball, then update the pin in $0."
got=$(sha256 "$TMP/results.json")
[ "$got" = "$RESULTS_SHA256" ] || fail "results.json sha256 is $got, pinned $RESULTS_SHA256.
Upstream changed. Examine the new file, then update the pin in $0."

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

# --- Extract into an empty corpus/arena/. --------------------------------
rm -rf "$DEST"
mkdir -p "$DEST"
tar -xzf "$TMP/lean-arena-tests.tar.gz" -C "$DEST"
mv "$TMP/lean-arena-tests.tar.gz" "$TMP/results.json" "$DEST/"

# --- Check each test file against its sha256 in results.json. ------------
python3 -I - "$DEST" <<'EOF'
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

( cd "$DEST" && for f in lean-arena-tests.tar.gz results.json; do
      echo "$(sha256 "$f") $f"
  done ) > "$DEST/SHA256"
cat "$DEST/SHA256"
echo "fetch-arena: OK ($DEST)"
