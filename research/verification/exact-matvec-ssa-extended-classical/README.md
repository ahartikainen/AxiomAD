# Round 141: classical exact nine-operator matrix SSA AD

The new `classical_complete` theorem connects the extracted
`exact_matvec_ssa_extended_ad` to its complete admission policy and classical
postcondition. It transfers exact row value/direction pairs to the original
matrix/vector perturbation curves, establishes the downstream graph domains
locally along those curves, and identifies exported vector and row-major matrix
gradient/HVP pairs with the corresponding classical partials and their directional
derivatives. It also covers the objective value and JVP. The exact arithmetic,
shape and resource admission restrictions are unchanged.

## Verification status

The 12 named targets compiled under Lean 4.36.0 with warnings as errors, using
unchanged dependency sources compiled in a diagnostic combined-module layout
because of the 4 GiB local memory limit. All 12 targets passed the local strict
kernel audit; only `propext`, `Classical.choice` and `Quot.sound` were reported.
The public theorem has no extra premises. No Rust algorithms were changed.

The diagnostic module layout does not reproduce all historical dependency
fingerprints. No official lock has been created from that layout. The maturity
registry and default CI workflow remain unchanged pending the standard audit.

## Standard-layout audit

Run the existing exact arithmetic audit with all the prerequisites and append
`--matvec-ssa-extended-classical --bootstrap-matvec-ssa-extended-classical-lock`.
For example, with the repository's pinned toolchain and environment configured:

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib "$MATHLIB" --aeneas "$AENEAS" --nightly "$CHARON_SYSROOT" \
  --output /tmp/axiomad-round141-standard --timeout 1200 \
  --extended --sum --dot --matvec --pullback --matvec-hvp \
  --matvec-all --matvec-graph --matvec-dynamic --matvec-active-all \
  --ssa-forward --ssa-reverse --ssa-seeds --ssa-transpose --ssa-classical \
  --matvec-ssa-wrapper --matvec-ssa-classical --ssa-extended-extraction \
  --ssa-extended-edges --ssa-extended-native --ssa-extended-calculus \
  --ssa-extended-classical --matvec-ssa-extended \
  --matvec-ssa-extended-classical --bootstrap-matvec-ssa-extended-classical-lock
```

This checks prerequisite contracts and creates the missing lock only after the
normal module audit succeeds. It refuses to overwrite an existing lock. Review
the generated lock and rerun with a fresh output directory and without the
bootstrap flag to verify reproducibility. Only then should the new lock be
committed and the scoped maturity entry and default CI gate be updated.
