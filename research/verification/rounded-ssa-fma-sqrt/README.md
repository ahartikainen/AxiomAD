# Round 147: native rounded interval FMA and square root

The existing native `rounded_ssa.BoundedWord.fma` and `BoundedWord.sqrt`
operations now have successful-result numerical enclosure contracts. No Rust
algorithm changes are made. The proof uses the actual extracted bodies,
including every corner evaluation and the balanced min/max trees, with no
assumption that a rounded endpoint is exact or that its error is relative to
the target. No intermediate product rounding is introduced into FMA.

Eleven named theorem targets:

- `signed_fma_real`, `fma_word_neighbors`, `fma_endpoint`: exact real target
  `x*y+z` decoded from the wide integer fused operation; finite native results
  satisfy both nearest-neighbour comparisons.
- `fma_hull_corners`: all eight exact corners are enclosed by the result of
  the actual nine endpoint evaluations (including the estimate), fourteen
  min/max calls, and outward padding. No rounding monotonicity assumption.
- `affine_enclosed`, `fma_corners`, `fma_numerical`: successive affine
  interpolation in each coordinate, with either slope sign, proves that all
  real triples within the original intervals are covered by the native hull.
- `signed_sqrt_real`, `sqrt_word_neighbors`, `sqrt_endpoint`: exact square
  root decoding from min-subnormal units, with the negative-sign case
  restricted to zero by the raw native endpoint policy; finite results
  satisfy both nearest-neighbour comparisons.
- `sqrt_numerical`: the native interval operation rejects if the lower
  decoded endpoint is at or below zero. On success it returns a valid finite
  enclosure, proves strict positivity of every enclosed real operand, and
  encloses every corresponding real square root by monotonicity.

The five native contracts have no additional top-level propositional
premises. These are enclosure soundness and square-root domain rejection,
not optimal-width, general acceptance, or complete local derivative jet
contracts. Nonfinite raw inputs or unrepresentable outward padding may still
reject. The raw square-root endpoint admits signed zero; the native interval
operation intentionally does not, because later derivative formulas are
singular there. No L4 entries are promoted: local jets, graph enclosures,
classical error contracts, and the round 141 standard-layout lock are open.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_fma_sqrt.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-fma-sqrt-audit
```

Use `--aeneas-lean-lib /path/to/lib/lean` for the offline archive layout and
`--memory-mib 3400` for a 4 GiB environment. The output must not already exist.
The runner reproduces rounds 144–146, their fresh extraction gates, and all
461 reviewed extraction blocks. Its new projection adds only the three
unaltered extracted FMA/sqrt declarations, rejecting overlap with prior
projections. Kernel inventories and source hashes lock the new proof and
runner to the previous dependency contracts. CI uses the combined round 147
audit instead of repeating rounds 144–146 separately. Focused Rust regression
covers fused cancellation, mixed-sign corner operands, rejection of a
positive estimate whose lower bound touches zero, signed zeros, and a small
strictly-positive square-root input. Regression tests are not the proofs.
