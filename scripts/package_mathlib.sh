#!/usr/bin/env bash
# Download a pinned Mathlib workspace and its official precompiled cache.
# Run on Linux x86_64 with the matching Lean release installed.
set -euo pipefail

VERSION=4.36.0
MATHLIB_REV=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
LEAN_REV=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
TOOLCHAIN="leanprover/lean4:v${VERSION}"
BASE="mathlib-${VERSION}-linux-x86_64.tar.zst"

if [[ $# != 1 ]]; then
    echo "Usage: $0 EMPTY_OUTPUT_DIRECTORY" >&2
    exit 2
fi
for tool in lean lake git python3 tar zstd split sha256sum; do
    command -v "$tool" >/dev/null
done
[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]]
mkdir -p "$1"
OUT=$(cd "$1" && pwd)
# Refuse to mix parts from different runs.
if [[ -n $(find "$OUT" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
    echo "Output directory is not empty: $OUT" >&2
    exit 2
fi
WORK=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/mathlib-offline.XXXXXXXX")
trap 'rm -rf -- "$WORK"' EXIT
export GIT_TERMINAL_PROMPT=0
export MATHLIB_CACHE_DIR="$WORK/download-cache"

printf 'Disk before download:\n'
df -h "$WORK" "$OUT"
git clone --depth 1 --branch "v${VERSION}" \
    https://github.com/leanprover-community/mathlib4.git "$WORK/mathlib4"
cd "$WORK/mathlib4"
[[ $(git rev-parse HEAD) == "$MATHLIB_REV" ]]
[[ $(cat lean-toolchain) == "$TOOLCHAIN" ]]
LEAN_VERSION=$(lean --version)
[[ "$LEAN_VERSION" == *"version $VERSION,"* && "$LEAN_VERSION" == *"commit $LEAN_REV,"* ]]
LEAN_PREFIX=$(lean --print-prefix)
export LEAN_VERSION LEAN_REV MATHLIB_REV TOOLCHAIN VERSION
printf '%s\n' "$LEAN_VERSION"

# Materialize the locked dependency commits with shallow Git history. Keep
# .git metadata so Lake can verify the exact revisions after restoration.
python3 - <<'PY'
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
root = Path(manifest["packagesDir"])
for dep in manifest["packages"]:
    if dep["type"] != "git" or dep.get("subDir") is not None:
        raise RuntimeError(f"Unsupported dependency layout: {dep}")
    dest = root / dep["name"]
    dest.mkdir(parents=True, exist_ok=False)

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", str(dest), *args], text=True
        ).strip()

    print(f"Fetching {dep['name']} at {dep['rev']}", flush=True)
    git("init", "-q")
    git("remote", "add", "origin", dep["url"])
    git("fetch", "--depth", "1", "origin", dep["rev"])
    git("checkout", "--detach", "FETCH_HEAD")
    if git("rev-parse", "HEAD") != dep["rev"]:
        raise RuntimeError(f"Wrong dependency revision: {dep['name']}")
PY
# Official cache only; do not build Mathlib itself as a fallback.
lake exe cache get

# Import the umbrella module (not merely a few selected dependencies).
cat > "$WORK/OfflineCheck.lean" <<'LEAN'
import Mathlib
#check Real.exp
#check Real.log
#check HasFDerivAt
#check Matrix.det
example (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by ring
LEAN
lake env lean "$WORK/OfflineCheck.lean"
[[ -f .lake/build/lib/lean/Mathlib.olean ]]

# The downloaded .ltar files duplicate the unpacked build products.
rm -rf -- "$MATHLIB_CACHE_DIR"
# Check the pinned revisions again and record the complete dependency manifest.
python3 - "$OUT/manifest.json" <<'PY'
import json
import os
from pathlib import Path
import subprocess
import sys

lock = json.loads(Path("lake-manifest.json").read_text())
for dep in lock["packages"]:
    repo = Path(lock["packagesDir"]) / dep["name"]
    head = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    if head != dep["rev"]:
        raise RuntimeError(f"Dependency revision changed: {dep['name']}")

manifest = {
    "mathlib_version": os.environ["VERSION"],
    "mathlib_revision": os.environ["MATHLIB_REV"],
    "lean_toolchain": os.environ["TOOLCHAIN"],
    "lean_version": os.environ["LEAN_VERSION"],
    "lean_revision": os.environ["LEAN_REV"],
    "platform": "linux-x86_64",
    "dependencies": lock["packages"],
    "olean_files": sum(1 for _ in Path(".lake").rglob("*.olean")),
    "part_size_bytes": 200 * 1024**2,
}
Path(sys.argv[1]).write_text(json.dumps(manifest, indent=2) + "\n")
PY

# Verify relocatability without Lake fetching anything. Use the actual Lean
# binary rather than elan, and construct LEAN_PATH from the moved build tree.
cd "$WORK"
mkdir relocated
mv mathlib4 relocated/mathlib4
ROOT="$WORK/relocated/mathlib4"
LIB_PATH="$ROOT/.lake/build/lib/lean"
for dep in "$ROOT"/.lake/packages/*; do
    if [[ -d "$dep/.lake/build/lib/lean" ]]; then
        LIB_PATH+=":$dep/.lake/build/lib/lean"
    fi
done
(
    cd "$WORK/relocated"
    LEAN_PATH="$LIB_PATH" "$LEAN_PREFIX/bin/lean" "$WORK/OfflineCheck.lean"
)
cp "$WORK/OfflineCheck.lean" "$OUT/OfflineCheck.lean"

# Preserve all source, .olean facets, .ilean, .trace, C/IR and dependency
# metadata. Stream directly into split files instead of keeping a second
# full-size archive on the runner. zstd runs with bounded concurrency.
du -sh "$ROOT"
df -h "$WORK" "$OUT"
tar -C "$WORK/relocated" -cf - mathlib4 \
    | zstd -q -T2 -6 -c \
    | split -b 200M -d -a 3 - "$OUT/$BASE.part-"

cd "$OUT"
sha256sum "$BASE".part-* > SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
# Check the compressed stream and tar structure without another extracted copy.
cat "$BASE".part-* | zstd -q -t
cat "$BASE".part-* | zstd -q -dc | tar -tf - > /dev/null
python3 - "$BASE" <<'PY'
import json
from pathlib import Path
import sys

path = Path("manifest.json")
manifest = json.loads(path.read_text())
parts = sorted(Path(".").glob(sys.argv[1] + ".part-*"))
manifest["parts"] = [dict(name=p.name, bytes=p.stat().st_size) for p in parts]
manifest["archive_bytes"] = sum(p.stat().st_size for p in parts)
manifest["umbrella_import_passed"] = True
manifest["relocated_import_passed"] = True
manifest["archive_integrity_passed"] = True
path.write_text(json.dumps(manifest, indent=2) + "\n")
PY
ls -lh
printf 'Mathlib archive ready: %s\n' "$OUT"
