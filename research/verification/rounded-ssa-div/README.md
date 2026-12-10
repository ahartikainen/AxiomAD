# Round 146: native rounded interval division and reciprocal

This round proves numerical enclosure and zero-domain soundness for the
existing native `rounded_ssa.BoundedWord.div`. The Rust algorithms are
unchanged. The signed ratio in min-subnormal units is the exact real quotient
of the independently decoded input words. The previous native nearest-even
ratio theorem, finite endpoint gate and round 145 four-corner hull theorem
then yield an enclosure of all exact corner quotients.

Nine named theorem targets:

- `signed_quotient_real`, `div_word_neighbors`, `div_endpoint`: signed ratio
  decoding and the finite native endpoint's two nearest-neighbour comparisons.
- `denominator_side`, `reciprocal_bounds`, `quotient_corners`: a denominator
  interval excluding zero lies strictly on one side of zero. Reciprocal
  reverses endpoint order on both negative and positive branches; the four
  quotient corners cover every exact quotient, for arbitrary numerator sign.
- `div_numerical`: the actual native interval division returns `none` when the
  denominator encloses zero. On success it returns a valid finite enclosure,
  proves the denominator excludes zero, and encloses `x / y` for every enclosed
  real pair `x, y`, with `y != 0`.
- `one_value`, `reciprocal_numerical`: the fixed extracted native `ONE` word
  decodes to exactly one. The native composition `constant(ONE)` followed by
  `div` has the same zero-rejection and enclosure guarantees for `1 / y`.
  This is the reciprocal value operation used by `unary`; the rest of the
  native local derivative jet (and the full `unary` traversal) is not proved
  here.

The three native contracts have no extra top-level propositional premises.
These are successful-result enclosure guarantees and complete rejection for
zero-containing denominator intervals, not a proof of acceptance of every
nonzero interval or of the optimal width. Extreme ratios or padding can still
reject. FMA, square root, local derivative jets, forward/reverse graph and the
classical rounded AD error contract remain open. No maturity entries or L4
scopes are promoted. The round 141 standard-layout lock remains outstanding.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_div.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-div-audit
```

Use `--aeneas-lean-lib /path/to/lib/lean` for the offline archive layout and
`--memory-mib 3400` for a 4 GiB environment. The output directory must not
already exist. The runner reproduces round 145 and its round 144 dependency,
including the 461 fresh native extraction blocks. The separate new projection
adds only `ONE`, `constant`, and `BoundedWord.div`, checks that they do not
shadow earlier projections, and compiles with warnings as errors. Local kernel
inventories and the contract lock bind the new proof and runner to all previous
source hashes. Existing standalone audits remain available; the combined CI
step invokes round 146 rather than repeating rounds 144 and 145. The focused
Rust regression additionally exercises negative denominators, numerator
cancellation, subnormal quotient underflow, signed zero, and zero-containing
denominator intervals. These tests are regression evidence, not the proof.
