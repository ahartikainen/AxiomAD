# Round 44: FloatSpec decoder recursion budget

Round 43 local full-production compilation reached 63 of 67 modules;
IEEE754.Decoder alone failed and the three umbrella modules were blocked.
All successfully compiled modules passed the axiom audit. The diagnostic
provided by the user is `Decoder.lean:72:2: error: maximum recursion depth
has been reached`. That location is the `decide` proof of `ofBits_one_val`,
which checks the concrete binary64 encoding of 1.0.

The sixth vendor patch raises `maxRecDepth` to 8192 for this theorem alone.
It preserves its statement and `decide` proof, all warning settings, and
all kernel axiom restrictions. It neither introduces `native_decide` nor
changes any arithmetic definition. This is a candidate resource-limit fix,
not a claim that the theorem now compiles.

After pulling Round 44, apply the new patch to the existing Round 43
FloatSpec checkout and keep the build cache:

```bash
cd ~/axiomad-build/AxiomAD
git pull --ff-only
git -C ../FloatSpec apply --check "$PWD/research/verification/vendor/floatspec-lean436-decoder-depth.patch"
git -C ../FloatSpec apply "$PWD/research/verification/vendor/floatspec-lean436-decoder-depth.patch"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
set -o pipefail
python3 scripts/build_floatspec_offline.py \
  --source ../FloatSpec --mathlib ../mathlib4 --build ../floatspec-build \
  --threads 10 --memory-mib auto --timeout 7200 --audit --audit-timeout 3600 \
  2>&1 | tee ../floatspec-build/run-round44.log
```

If the resource error persists, inspect the Decoder log before changing
other limits. A persistent failure warrants a decomposed proof of the
concrete decoding rather than indefinitely raising recursion limits.
The patch is application-checked only; Lean and Mathlib are not restored
in the current editing container. No production AxiomAD code changes.
