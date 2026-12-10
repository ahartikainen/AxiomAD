# Round 112: fixed-seed matrix-vector HVP

The same two native coordinate kernels established in Round 111 return
both the VJP (first word) and its fixed-cotangent HVP (second word). For
`f(A,x) = v^T A x` with **fixed** `v` and joint direction `(dA,dx)`:

- `H_x = dA^T v` (a shared vector coordinate, accumulated over all rows).
- `H_A = v dx^T` (one matrix coordinate).

Lean defines the classical partial derivatives using Mathlib `deriv`,
proves they equal the Round 111 pullback formulas, differentiates those
actual partial derivatives along the joint affine input path, and proves
symmetry of the resulting bilinear Hessian form. The native postconditions
include the entire Round 111 VJP guarantee plus exact decoding and the
classical directional derivative of the appropriate partial. They hold
for every base point on the affine path; in particular they hold at
zero, the requested HVP. `column_hvp_complete` and `matrix_hvp_complete`
prove total unique admission/rejection with no extra caller premises.
No separate native HVP implementation, transposed matrix, or dense Hessian
is required. The same two-word kernel is refined twice at distinct scopes.

This does **not** prove the Hessian of an arbitrary downstream nonlinear
objective `g(A*x)`. That also requires propagation of the seed direction
`dv` from downstream: the terms `A^T dv` and `dv*x^T`. Nor does it prove
atomic materialization, whole-matrix admission, shape association across
callers, general rounded arithmetic, graph lowering or SIMD/FFI. Local
exactness and the rejection conditions are unchanged from Round 111.

## Verification

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-matvec-hvp \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp
```

This checks the earlier 24-target pullback lock before verifying the new
nine-target HVP lock. The latter includes the dependency lock and source
hashes. `--bootstrap-matvec-hvp-lock` creates a missing lock only, never
replacing one. Neither scope promotes the whole `linear` operation group.
