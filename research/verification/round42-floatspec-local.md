# Round 42: FloatSpec local build and compatibility candidates

The reports from runs 47981074598 and 47981092148 (both attempt 1)
show respectively 52/57 and 54/67 modules built, and 5,298 and 5,300
theorems audited. Both audits passed with no unexpected axioms. The
remaining direct errors are in IEEE754.Bits (normal binary64 and binary32
validity proof terms, lines 1955 and 2010) and Pff.Pff (strong induction
case name, line 6498). The all-production run no longer reports a memory
threshold failure. Neither report supplies a reusable compiled cache.

The candidate vendor patch makes the positivity proof explicitly typed
before constructing the conjunction, and changes the induction case name
from `h` to `ind` as requested by the compiler. These are proof-script
repairs, not weakened conclusions or added axioms. The input source hashes
match both CI reports after applying the three earlier vendor patches.
The patch applies cleanly, but it has not been Lean-compiled locally.
Downstream compilation and kernel auditing remain mandatory.

## Local Linux / WSL2 build

Use the pinned Lean toolchain in `lean-toolchain`, Python 3.10+ and Git.
Fetch the pinned Mathlib and FloatSpec revisions as in the workflow, run
`lake exe cache get` inside Mathlib, and apply all four vendor patches
in workflow order to FloatSpec. Build outside the source directories.
For WSL2 use the Linux filesystem rather than /mnt/c for builds and leave
memory headroom for Windows. Run in the AxiomAD root:

```sh
python3 scripts/test_floatspec_audit.py
mkdir -p "$HOME/axiomad-build/floatspec-build"
set -o pipefail
python3 scripts/build_floatspec_offline.py \
  --source "$HOME/axiomad-build/FloatSpec" \
  --mathlib "$HOME/axiomad-build/mathlib4" \
  --build "$HOME/axiomad-build/floatspec-build" \
  --threads 2 --memory-mib auto --timeout 7200 --audit --audit-timeout 3600 \
  --module FloatSpec.src.IEEE754 --module FloatSpec.src.ErrorBound \
  --module FloatSpec.src.Prop 2>&1 | tee "$HOME/axiomad-build/floatspec-build/run.log"
```

For full production, omit the three module flags and use `--threads 1`.
Reuse the same build directory for incremental recompilation; use a new
one for a fresh proof check. After a successful run, use the workflow's
FloatSpec-only packaging command. Return report, build-state, logs,
compiled FloatSpec files and checksum. Do not include Mathlib or Lean
unless a fresh matching dependency environment is specifically needed.
