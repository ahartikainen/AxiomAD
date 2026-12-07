# FloatSpec offline compatibility, Round 37

The supplied FloatSpec source declares Lean 4.34.0-rc2 and a corresponding
Mathlib revision. AxiomAD uses Lean 4.36.0 (commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Do not mix their compiled caches.

The pinned Mathlib's `Mathlib.Data.Real.Basic` is a deprecated module whose
only public import is `Mathlib.Basic.Real.Basic`. The import-only vendor patch
changes those imports in 28 files; it does not change any mathematical proof
or definition. Upstream Lake pins are not rewritten. Build against the
already-installed pinned AxiomAD cache, without a network or Lake update:

```sh
# Use a clean FloatSpec checkout matching the supplied source archive.
(cd "$FLOATSPEC_HOME" && git apply /path/to/AxiomAD/research/verification/vendor/floatspec-lean436-imports.patch)
python scripts/build_floatspec_offline.py \
  --source "$FLOATSPEC_HOME" --mathlib "$MATHLIB_HOME" \
  --build /path/to/floatspec-436-build \
  --module FloatSpec.src.IEEE754.Decoder \
  --module FloatSpec.src.IEEE754.LeanFloat
# Omit --module to build all production modules.
```

The runner verifies the exact Lean and Mathlib revisions and Mathlib dependency
revisions, obtains direct imports from Lean's source dependency resolver,
compiles in dependency order, applies the upstream package's options, rejects
warning diagnostics, and caches artifacts only after successful compilation.
Cache signatures cover source bytes, direct dependency fingerprints, toolchain
configuration, and generated artifact hashes. Keep build and source directories
separate. No proof is skipped and no `sorry` inserted. A complete upstream axiom
audit is a separate task.

Verified in the current environment: the linters, roles, Verso shim, SimprocWP,
Zaux, Raux, RauxSourceFacade, Defs, and Digits after the import-only port. The large dependency
build is resource/time limited; the full IEEE754 modules and the import-only
port across all remaining dependent modules have not yet been verified. No FloatSpec
IEEE theorem is used to justify Round 37 native arithmetic. The offline
runner's fresh and cached linter/roles builds succeeded. Build-state JSON and
logs permit precise distinction between built and unbuilt modules.
