# Round 115: exact active-cotangent matrix-vector pullback

`exact_matvec_dynamic_x` and `exact_matvec_dynamic_a` take ActiveWord
cotangent entries `(v,dv)`. The respective returned coordinates are
`(A^T v, dA^T v + A^T dv)` and `(v x^T, dv x^T + v dx^T)`. The independent
calculus differentiates the classical pullback along any differentiable
seed curve, and the native proof specializes to its affine input/seed
path. The complete `column_complete` and `matrix_complete` theorems prove
unique local admission/rejection, extent and index safety, termination,
exact ordered prefixes and the corresponding real value and derivative.

A complete HVP of a downstream nonlinear objective additionally requires
verified provenance of `v` and `dv` from that objective. This scope accepts
them as inputs, not a proof of seed generation. No atomic active-seed
whole-array output, general rounded arithmetic, graph lowering, SIMD or
FFI proof. Unread words may be nonfinite under the prior zero-extension
model; all read local products and prefixes must admit exactly.

## Verification

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-composition \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp --matvec-all --matvec-graph --matvec-dynamic
```

Fresh extraction must preserve all earlier declaration blocks. The stage
lock includes its dependency lock and the reviewed source hashes. This
is a complete scoped L4 path, not a whole `linear` group promotion.
