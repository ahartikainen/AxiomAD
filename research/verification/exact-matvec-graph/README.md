# Round 114: exact mixed arithmetic/matrix row graph

`exact_matvec_binary(matrix, vector, rows, left, right, op)` selects two
rows of one shared active matrix-vector product and applies addition (0),
subtraction (1), or multiplication (2). Both row indices may be identical.
The complete `graph_complete` theorem establishes termination, unique
acceptance/rejection, and exact value and classical JVP of the independent
real composition. Invalid opcodes, invalid shapes or indices, or any
inadmissible intermediate row or arithmetic jet reject.

Only this two-row one-node graph is covered. No arbitrary SSA/DAG,
reverse/HVP graph traversal, rounded arithmetic, whole-array admission,
V3/V4 lowering, SIMD or FFI proof. Read words must meet exact local policy;
unused rows need not admit.

## Verification

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-composition \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp --matvec-all --matvec-graph
```

Fresh extraction must preserve all earlier declaration blocks. The stage
lock includes its dependency lock and the reviewed source hashes. This
is a complete scoped L4 path, not a whole `linear` group promotion.
