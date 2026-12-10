# Round 108: ordered exact raw-word sum and local AD

The public Rust module `exact_sum` implements an ordered fold over an
arbitrary-length machine-addressable slice of binary64 words. This is a
separate exact-only API, not a change to the V3/V4 executors. The fold
starts with positive zero, and each intermediate follows the existing
bounded exact-add policy. The policy may reject a finite input whose
prefix is inexact, overflows, or exceeds the integer alignment budget,
even when its final mathematical sum is representable. It is not a
single-rounded sum or a compensated sum. The empty fold returns +0.

`exact_sum_jet(values, directions)` requires equal slice lengths, with
all lanes active and independent. It applies the same fold to both
slices, and admits no partial result. On success the result contains the
exact real value and directional derivative, and getters return one for
each gradient coordinate and zero for each HVP coordinate. Getters
reject invalid indices. The formal model uses independent finite real
sums and classical derivatives along lines. Signed zero is interpreted
as real zero; the ordered word policy determines the actual word.

The native proofs target total unique acceptance/rejection against a
recursive prefix policy, not just soundness on acceptance. The
termination measure is the number of unconsumed words. Successful
prefixes imply finite decoded operands and their exact rational sum;
the finite rational and real sums agree. The extracted jet and the
coordinate getters are linked to these mathematical semantics.

The trust boundary is the pinned Lean/Mathlib/Aeneas/Charon model and
Rust compiler/integer machine semantics. Arbitrary graph composition,
public V3/V4 lowering, caller/dispatch, SIMD, FFI, hardware floating
point, general rounded reductions and mixed active/constant lanes
remain outside this scope. No whole-operation-group L4 promotion is
intended.

## Reproduction

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-round108 \
  --timeout 600 --sum
(cd research/runtime/rust && cargo test --locked --offline)
```

The sum audit preserves the previous generated declarations, compares the
newly extracted extension with the reviewed snapshot, checks the old
exact arithmetic proof locks, then audits the sum declarations and
contract fingerprints. `--bootstrap-sum-lock` is an explicit new-lock
review action; it must never overwrite an existing lock.
