# Round 99: exact-only square-root and FMA local AD refinement

The public Rust module `exact_extended_arithmetic` contains two more
candidate-free exact local jets. It does not replace the ordinary V4 graph
executor or the unrestricted rounded primitive kernels.

* `exact_positive_sqrt_words(a)` uses the verified integer nearest-even
  root search, requires a positive word, and checks its square using
  the exact multiply primitive. The square must reproduce the input word.
* `exact_sqrt_jet(a, da)` uses the positive root `v` and exact arithmetic
  for the gradient `g = 1/(2*v)`, tangent `t = g*da`, and HVP `-t/(2*a)`.
  The classical theorem identifies this with `-da/(4*v^3)` and uses
  Mathlib's real square-root derivative. A zero input is not differentiable
  in the specified domain. Even some positive squares reject (e.g. 9,
  whose derivative is 1/6 and cannot be represented exactly).
* `exact_fma_jet(a,b,c,da,db,dc)` first uses the existing exact multiply
  jet, then exactly adds the third primal and direction. The result
  contains eight words: primal `a*b+c`, tangent `da*b+a*db+dc`, gradient
  `(b,a,1)`, and HVP `(db,da,0)`. This is a conservative exact-intermediate
  policy, not the general single-rounded FMA primitive. Intermediate
  overflow or inexactness can reject even when the final result would
  have been representable. `wide_fma_words` remains unchanged.

## Proof scope

The 8 numerical/calculus theorems and 13 uniqueness/admission theorems
include `sqrt_complete_refinement` and `fma_complete_refinement`. These
are `CompletePolicyRefinement` statements with no extra premises. They
prove that the extracted result is `ok r` iff the independent policy
admits precisely `r`, that the policy is total and functional, and that
all successful outputs satisfy their exact numerical and classical
calculus specifications. The nearest-even uniqueness result also covers
the virtual overflow neighbor. Nonfinite inputs cannot be admitted.

This completes two bounded exact-policy scoped L4 local AD paths, using
exactly the same scoped distinction as round 92. The operation groups
are NOT promoted to whole-group L4. All previous proof locks remain
unchanged. The full rounded AD schedule, V4 graph correspondence, SIMD,
FFI and legacy APIs are not covered. The pinned extraction/compiler/machine
and Lean foundations remain trusted.

## Reproduction

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-round99 \
  --timeout 600 --extended
(cd research/runtime/rust && cargo test --locked --offline)
```

The extension audit runs after checking both old exact arithmetic locks.
It checks every previous generated declaration against a fresh combined
Rust extraction, compiles the rounded dependency and checks its existing
lock, then compiles and audits all new definitions and theorems. The new
lock freezes the 21 target types and their definition dependencies, the
relevant source hashes and the old locks. The CI workflow checks this
lock against the base commit and runs the extension audit.
