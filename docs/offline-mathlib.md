# Offline Mathlib research environment

The optional **Research utilities** workflow (`offline-mathlib` task) packages Mathlib v4.36.0
for Linux x86-64, compatible with the existing Lean 4.36.0 toolchain. It
is manual-only and does not change AxiomAD's dependencies or ordinary CI.

The upstream tag resolves to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The workflow checks this revision and the official Lean release commit,
checks out the eight locked Mathlib dependencies, and runs the official
`lake exe cache get` command in the Mathlib workspace. It does not invoke
`lake build Mathlib` or fall back to a source build of Mathlib. The cache
utility itself may need to be built. Upstream documentation:
https://github.com/leanprover-community/mathlib4/tree/v4.36.0

The resulting archive contains the full Mathlib source tree, the unpacked
cache (including all `.olean` facets, interfaces, build traces, generated
code and other build metadata), and the locked dependency workspaces. Shallow
Git metadata is retained to make revision checks and Lake workspace loading
possible. The duplicate compressed download cache and the Lean toolchain
are not included. No model or research code is changed.

## Generate and download

1. Push the workflow to the default branch. In GitHub Actions, select
   **Research utilities**, then **Run workflow**, and choose `offline-mathlib`.
2. Open the successful run and download the artifact named
   `mathlib-4.36.0-linux-x86_64`. It is a ZIP containing the numbered
   200 MiB parts (the final part may be smaller), `SHA256SUMS.txt`,
   `manifest.json` and `OfflineCheck.lean`.
3. Extract the artifact ZIP. Upload all numbered parts, the checksums,
   the manifest and the small smoke test. Do not concatenate the parts
   before uploading. Artifacts expire after seven days.

The GitHub run summary reports actual compressed size, part count (the
length of `parts`), toolchain and dependency revisions, and validation status.
Archive size is not fixed; do not assume there are exactly ten parts.
GitHub artifact storage and download limits still apply. Avoid repeated
runs unless needed, and delete the artifact when no longer needed.

The same script can be run on Linux with the correct Lean toolchain:

```bash
bash scripts/package_mathlib.sh /path/to/empty/output-directory
```

## Restore offline on Linux

Keep all parts from the same run in one directory and execute:

```bash
sha256sum -c SHA256SUMS.txt
mkdir -p restored
cat mathlib-4.36.0-linux-x86_64.tar.zst.part-* \
    | zstd -dc | tar --no-same-owner -xf - -C restored
```

Use Bash `set -euo pipefail` for scripted restoration. The archive is a
single Zstandard-compressed tar stream split into chunks, not individual
independently extractable archives. The three-digit filenames ensure
correct ordering. No full-size concatenated file is required. Restore
only trusted workflow artifacts, into a new directory.

The existing Linux Lean toolchain must be on PATH. The following tests
use its direct binary and the restored library paths, avoiding dependency
resolution, toolchain installation, or a full rebuild:

```bash
ROOT="$(cd restored/mathlib4 && pwd)"
PREFIX="$(lean --print-prefix)"
LIB_PATH="$ROOT/.lake/build/lib/lean"
for dep in "$ROOT"/.lake/packages/*; do
    if [ -d "$dep/.lake/build/lib/lean" ]; then
        LIB_PATH="$LIB_PATH:$dep/.lake/build/lib/lean"
    fi
done
LEAN_PATH="$LIB_PATH" "$PREFIX/bin/lean" OfflineCheck.lean
```

For research, prefer importing individual modules rather than `Mathlib`
when memory is limited. For example, an experiment may import the relevant
calculus and matrix modules and use the same `LEAN_PATH`. The standalone
workspace does not yet add Mathlib as a dependency to AxiomAD's Lake project;
that is a separate change to make only after the mathematical experiments.

## Verification and limitations

The workflow requires a successful full `import Mathlib` and a small ring
proof in the original workspace and again after relocating the workspace
using the direct Lean binary. It verifies checksums, tests the compressed
stream, and reads the tar index before uploading. The relocation check
uses the same runner, not an independently restored second machine.
The cache is the upstream official build cache; this is an integrity and
loadability check, not an independent kernel audit of all Mathlib proofs.
Native artifacts, if present, are specific to their build platform.
The real offline restore must be checked on the target environment.
