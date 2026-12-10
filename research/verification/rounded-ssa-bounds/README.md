# Rounded SSA numerical bounds (Round 142 completion / Round 143 progress)

This focused stage verifies the **existing** native point, padded bounds,
zero/positivity tests and negation functions. It also proves that the
signed finite-word rank agrees with the independent exact binary64 decoder.

The 43 registered targets are divided into three modules:

- `NativeRoundedBoundsProof`: 13 raw-word native contracts. The bounds
  constructor's `None` result is equivalent to a nonfinite nominal estimate,
  nonfinite endpoints, or the appropriate outward finite-extremum step.
  Every success has finite fields, contains its own nominal estimate, and
  includes the padded endpoints in rank order.
- `RoundedEndpointValues`: 15 mathematical targets. A rank denotes a signed
  integer multiple of the smallest subnormal (2^-1074), with a strictly
  increasing nonnegative magnitude lattice. Decoding agrees with the
  pre-existing rational decoder for all finite words, including both zeros.
  Nonfinite words are not decoded. Rank bounds include the virtual overflow
  neighbour only as a mathematical comparison point.
- `NativeRoundedNumericalBounds`: 15 real-valued native and mathematical
  targets. The point constructor and exact interval negation are refined
  unconditionally. The zero and positivity tests agree with the decoded
  numerical interpretation for valid finite intervals. The constructor's
  numerical padding property is conditional on the nearest-neighbour
  comparisons; the signed-nearest bridge derives those comparisons from the
  magnitude-nearest property, including comparisons across zero.

The numerical rank interpretation is deliberately total even outside the
finite range; `decode_finite_iff` and `valid` are the guards that justify
interpreting its results as finite binary64 data. No claim is made that an
arbitrary nonfinite rank denotes a floating-point real value.

## Remaining work

Native wide add/subtract (and subsequently multiply/divide/FMA/sqrt) must
supply the nearest-magnitude and finite admission premises for the actual
endpoint calculations. No arithmetic graph, local derivative jet, or rounded
AD L4 contract is claimed. The exact numerical negation subpath is a verified
supporting primitive; the maturity registry is unchanged. The full arithmetic
extraction and this small projection use the same native names; do not import
both in one Lean environment. A subsequent full-kernel bridge should compile
these same proof statements with the full extraction as the source of the
native definitions and explicitly compare the relevant proof contracts.

Round 141's standard-layout matrix proof lock is separate and is not certified
by this audit.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_bounds.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-bounds-audit
```

Use `--aeneas-lean-lib /path/to/lib/lean` for the offline archive layout and
`--memory-mib 3400` for a 4 GiB container. The output directory must not exist.
The runner first regenerates the full native extraction, reproduces the
established 22-theorem endpoint lock, and compiles the original decoder and
three new modules separately with warnings as errors. It checks every named
theorem's kernel inventory and axiom dependencies, rejects extra premises on
the complete native API contracts, and compares the new lock. It does not
bootstrap or update the previous lock. `--bootstrap-lock` applies only to the
new stage, and refuses to overwrite an existing lock.
