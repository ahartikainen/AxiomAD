# Round 113: atomic exact matrix-vector AD

`exact_matvec_all(matrix, vector, seed)` infers rectangular row-major shape
`(m,n)` from the seed and vector lengths, and validates `matrix.len()==m*n`.
On success it returns `m+n+m*n` pairs of raw binary64 words: the first `m`
are `(value,JVP)` rows, the next `n` are `(VJP,fixed-seed HVP)` shared-vector
coordinates, and the final `m*n` are the corresponding row-major matrix
coordinates. The independent policy admits exactly when the shape and
output count are valid and every local coordinate admits. A rejected
coordinate cannot release a partial array. `array_complete` establishes
this equivalence, termination, length, order, and all coordinate numerical
and classical calculus postconditions without external premises.

The logical output cap is 1,048,576 pairs (16 MiB of pair data); allocation
capacity/overhead and allocation failure are not modeled. Exactness is
required for every read local product and prefix. Empty dimensions may
leave nonfinite words unread; those have the existing zero-extension real
model. Cotangent fixed, no rounded/reassociated path, caller/lowering,
arbitrary graph, SIMD or FFI proof.

## Verification

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-composition \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp --matvec-all
```

Fresh extraction must preserve all earlier declaration blocks. The stage
lock includes its dependency lock and the reviewed source hashes. This
is a complete scoped L4 path, not a whole `linear` group promotion.
