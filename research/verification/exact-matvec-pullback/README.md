# Round 111: exact matrix-vector transpose action and VJP

For a rectangular row-major matrix `A`, shared vector `x` and **fixed**
output cotangent `v`, the independent real scalar objective is
`f(A,x) = sum_r v[r] * sum_c A[r,c] * x[c]`.
The pullback is `grad_x = A^T v` and `grad_A = v x^T`. Lean proves these
are classical coordinate derivatives, as well as the adjoint identity
`<v, dA*x+A*dx> = <grad_A,dA> + <grad_x,dx>`.

The allocation-free raw-word Rust API is:

- `exact_matvec_pullback_x(matrix, seed, cols, col)` computes one vector
  gradient coordinate and its directional word. It validates `col < cols`
  and `seed.len() * cols == matrix.len()` using checked multiplication,
  then reads `matrix[r*cols+col]` and `seed[r]` in ascending row order.
- `exact_matvec_pullback_a(matrix_len, vector, seed, row, col)` computes
  one matrix gradient coordinate and its directional word. Its shape is
  `(seed.len(), vector.len())`; `matrix_len` is the declared matrix extent,
  not a matrix slice. Both indices and the checked extent must be valid.
  The actual matrix values and directions are irrelevant to this result.

Both APIs return `Option<(u64,u64)>` using binary64 words. The first is
exactly the requested VJP coordinate. The second is an exact directional
word; Round 112 gives its classical HVP interpretation. Admission requires
both words to satisfy the prior bounded exact jet policies; even a
representable gradient may be rejected if the directional computation is
inadmissible. Nonfinite words read by the coordinate query, invalid
shapes/indices, and any inadmissible exact local jet or ordered prefix
reject with `None`. A valid column with zero rows returns `(+0,+0)`.
There is no valid matrix coordinate when either extent is zero.

The native proofs connect the actual Aeneas-extracted code to a total,
functional relational policy (including all rejection cases). The loop
uses a strictly decreasing number of remaining rows, and checked shape
arithmetic establishes every machine multiplication and addition bound
before slice indexing. On acceptance the relevant input words are finite,
and both result words decode to exact rational sums/products. No caller
supplied domain or shape assumption is needed by `column_complete` or
`matrix_complete`. The classical real model extends unread undecodable
words by zero; correctness is local to the queried coordinate. In
particular, local success says nothing about admission of all other
coordinates or the primal forward pass. Matching the declared shape to an
actual calling graph or a separately supplied matrix remains open.

## Verification

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-pullback \
  --timeout 600 --sum --dot --matvec --pullback
(cd research/runtime/rust && cargo test --locked --offline)
```

The audit requires the earlier arithmetic, sum, dot and matvec locks,
checks fresh extraction against the reviewed snapshot (preserving all
previous declaration blocks), checks theorem inventories, permitted
axioms, proof closure, public premises and the new 24-target lock.
`--bootstrap-pullback-lock` explicitly creates a missing lock and never
overwrites an existing one. The trust boundary remains pinned Lean,
Mathlib, Charon, Aeneas, and Rust compiler/machine integer semantics.
This is scoped L4, not full `linear` group verification. General rounded
arithmetic, full vector materialization, active seed derivatives,
public graph lowering, SIMD and FFI remain outside this contract.
