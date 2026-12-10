# Round 39: FloatSpec verification gates

FloatSpec 0.7.0 at revision `158263e983ec3925e02b10f5b312498bf414e0f1`
(the comment of the supplied GitHub source ZIP) originally targets Lean
4.34.0-rc2. Use the Round 37 import-only port with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source ZIP's SHA-256 is
`f7a5bee203ea52e7977abdc080f2397c877e2bb18e2af63a00654b08e4928427`.
No mathematical source was changed in this round.

## Reproducible verification

Run in the AxiomAD checkout, with the pinned standalone Lean on PATH (or
Elan and the pinned toolchain installed). For an already patched FloatSpec
source tree and a matching Mathlib cache:

```sh
python3 scripts/test_floatspec_audit.py
python3 scripts/build_floatspec_offline.py \
  --source "$FLOATSPEC_HOME" --mathlib "$MATHLIB_HOME" \
  --build /path/to/floatspec-436-build --threads 2 --memory-mib 3000 \
  --timeout 3600 --audit --audit-timeout 1800 \
  --module FloatSpec.src.IEEE754 --module FloatSpec.src.ErrorBound \
  --module FloatSpec.src.Prop
```

Omit the three `--module` arguments to check all production modules. Use
`--budget SECONDS` to bound the compilation time approximately, excluding
kernel audit time and small dependency-discovery/hash overheads. A timed-out
module never receives a successful cache entry. Downstream modules are marked
blocked and successfully built modules may be audited independently. Re-run
with the same build directory to resume, but use a fresh build directory to
recheck all proof bodies. Neither timeout nor blocked status is a proof failure.
The exit status is nonzero if any requested module/dependency was not built,
or if a requested audit did not pass. `verification-report.json` records
per-module outcomes and source hashes; `build-state.json` records dependency
fingerprints and artifact hashes.

The auditor loads every successfully validated FloatSpec module explicitly,
reads the actual imported kernel declaration tables and calls `collectAxioms`
for each loaded declaration, including private declarations. The only allowed
foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.
Unknown axiom dependencies (including `sorryAx`), missing or extra module
coverage and missing audit summaries fail the gate. Unsafe declarations are
counted separately; a count is not a proof of executable safety. This audit
trusts the pinned Lean kernel and supplied Mathlib cache, and does not prove
that the mathematical definitions correctly model hardware behavior.

The manually dispatched **Research utilities** workflow (`floatspec` task) provides an
independent clean build on a GitHub runner. Select `ieee-and-error-bounds` for
IEEE arithmetic and the full Prop error-theorem umbrella (as of round 41), or `all-production` for every
production module. It fetches the exact upstream revisions, applies the
Round 37 import patch, uses strict upstream build options, and uploads an
audit report even on failure. A reusable FloatSpec-only compiled archive is
uploaded only if compilation and audit pass. Restore that archive into the
chosen build directory, not into Mathlib or the source tree, and re-run with
`--audit` to validate its artifact hashes and check the declarations. Cache
reuse is not equivalent to a fresh rebuild; it assumes trusted provenance.
The workflow itself has not yet been executed on GitHub in this round.

## Integration obligations

Do not use the following source-level theorem names as verified dependencies
until the relevant modules build and pass the kernel gate.

- `FloatSpec.IEEE754.LeanFloat.model64OfBinarySingleNaNFloat_Bplus_RNE`,
  `..._Bminus_RNE`, `..._Bmult_RNE`, `..._Bdiv_RNE`, `..._Bsqrt_RNE` relate
  Flocq-style single-NaN operations to Lean's binary64 `Float.Model` operations.
- `FloatSpec.src.Prop.Relative` supplies relative/absolute rounding theorems.
  The actual hypotheses and the normal/subnormal boundary need instantiation
  before replacing AxiomAD's local rounding contracts.
- `Bits.lean` has two distinct format conventions: `Binary754 53 1023`
  (exponent bias) and `binary_float 53 1024` (Flocq exponent limit). Prefer the
  latter's `b64_of_bits`/native-model bridge for the native operation chain;
  prove the exact correspondence to AxiomAD's rational bit decoder. Do not
  silently coerce the legacy `Binary64.ofBits` representation into it.
- `Decoder.lean` maps non-finite bit patterns to zero in its real decoder.
  Keep the independently proved native finite-value guard in front of this
  real-valued interface.
- A proof about Lean `Float.Model` is not a proof about a Rust/LLVM/CPU
  instruction. The Rust operation bridge, rounding mode, no flush-to-zero,
  overflow handling, FMA versus separate multiply/add, and reduction order
  must remain explicit. Transcendentals such as exp/log are separate tasks.

Round 39 adds infrastructure only. It does not activate FloatSpec-dependent
production arithmetic, add new AxiomAD mathematical theorems, or change
Rust performance.

## Measured local result

The working container was restored from the supplied archives. A fresh
strict build, resumed from its own validated cache, passed 11 modules:
all five linter modules, `FloatSpecRoles`, `FloatSpec.VersoExt`,
`FloatSpec.src.SimprocWP`, `Core.Zaux`, `Core.Raux`, and `Core.Defs`.
The imported-declaration audit passed all 996 loaded declarations, including
561 theorem declarations; zero unexpected axioms and one unsafe declaration
were reported. The new audit harness passed six regression tests. The
requested IEEE/ErrorBound dependency closure contained 48 modules: 11
successful, one timed out (`Core.Digits`), 8 not started, 28 blocked. There
was no observed source compilation error; the 240-second resumed build
budget expired. The full request therefore did not pass. None of the IEEE
arithmetic modules were verified in this run. The audit took 126 seconds.
