# Round 110: exact row-major matrix-vector output coordinates

`exact_matvec::exact_matvec_row(matrix, vector, rows, row)` takes two slices
of `ActiveWord` records, containing binary64 value and direction words.
`matrix` is row-major with `rows` rows and `vector.len()` columns; the
vector and its direction are shared, not copied per row. The requested
row must be in bounds and the complete rectangular extent must equal
`matrix.len()` (computed with checked multiplication). No allocation is
needed. Invalid dimensions, arithmetic overflow in the extent, invalid
row indices and inadmissible exact arithmetic reject with `None`.

For row r the returned pair is the value `(A*x)[r]` and the directional
derivative `(dA*x + A*dx)[r]`. Each local multiplication jet and every
ordered primal and tangent accumulation prefix follows the earlier exact
policies. On success both decoded words are exact. Empty columns are
allowed when the matrix is empty and the row is valid; their result is
`(+0,+0)`. Other rows are not evaluated and may independently reject.
There is no claim of all-matrix admission from a single successful row.

The independent relational policy uses unbounded natural-number shapes,
ordered prefix relations and finite rational sums. The classical real
matrix model is a function of one matrix and one shared vector. The native
proof must link checked extent, offset, machine-index bounds and loop
termination to the independent policy, and link both result words to
that real model and its row JVP. The top-level `row_complete` contract
requires no caller-provided finiteness or shape premise.

The trust boundary remains pinned Lean, Mathlib, Charon, Aeneas, and Rust
compiler/integer machine semantics. Full-matrix materialization and
atomic admission, transpose action, shared-vector VJP and HVP, rounded
reductions, V3/V4 lowering, graph composition, SIMD and FFI are outside
this row-coordinate scope. No whole-operation-group promotion is intended.

## Reproduction

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-matvec \
  --timeout 600 --sum --dot --matvec
(cd research/runtime/rust && cargo test --locked --offline)
```

The audit checks the previous exact sum and dot locks first, compares the
fresh native extraction with the reviewed snapshot, checks the complete
new theorem inventory and dependency closure, verifies the absence of
extra public premises, and compares the new lock. `--bootstrap-matvec-lock`
is an explicit new-lock review action; it must not overwrite an existing lock.
