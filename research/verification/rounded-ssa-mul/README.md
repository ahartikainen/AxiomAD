# Round 145: native rounded interval multiplication

This round proves enclosure soundness for the existing native
`rounded_ssa.BoundedWord.mul` implementation. It does not change the Rust
algorithm. The native ratio rounding contract uses integer binary64
components, nearest-even magnitude selection and the virtual overflow
neighbour. The proof interprets the selected word using the independent
numerical rank decoder and sign XOR, including both encodings of zero,
subnormals and mixed-sign operands.

Eight named theorem targets:

- `signed_product_real`, `mul_word_neighbors`, `mul_endpoint`: the signed
  product identity and the two numerical nearest-neighbour comparisons for
  every successful finite native multiplication endpoint.
- `padded_corner`, `binary_hull_corners`: the actual two-level native min/max
  tree and padding enclose all four exact real corner values. This shared
  theorem is parameterized by the endpoint contract so the same native hull
  traversal can be reused for division. It does not assume rounding
  monotonicity or incorrectly compare the rounded words to exact products.
- `scale_enclosed`, `product_corners`: real interval multiplication soundness
  for both signs of the multiplier, including degenerate intervals.
- `mul_numerical`: the actual native multiplication returns a valid finite
  enclosure containing `x * y` for every real `x` and `y` enclosed by its
  respective inputs. Both public native contracts have no extra top-level
  propositional premises; success is explicit in their postconditions.

The contract is successful-result soundness, not a proof of complete rejection
policy, optimal enclosure width, or full rounded AD correctness. Overflow or
unrepresentable outward padding can reject. Division, FMA, square root,
local jets and graph-level enclosures remain open. No maturity entries or L4
scopes are promoted. The outstanding round 141 standard-layout proof lock is
unchanged.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_mul.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-mul-audit
```

As for round 144, use `--aeneas-lean-lib /path/to/lib/lean` for the offline
archive layout, and `--memory-mib 3400` for a 4 GiB environment. The output
directory must not already exist. The runner executes the existing round 144
audit in a new nested output directory, reproduces its contract lock, and
compares all 461 fresh native extraction blocks with their reviewed sources.
A separate projection imports just the unchanged native endpoint,
`binary_hull` and `mul` declarations. Both the projection and the proof module
are compiled with warnings as errors and receive local kernel inventories.
The contract lock binds the prior lock and all its source hashes, the new proof
and runner. The same earlier Lean/Aeneas/Charon/Rust/Mathlib pins apply. Earlier
standalone audits remain independent CI gates. The combined CI step runs the
round 144 gate as a dependency instead of repeating it.
