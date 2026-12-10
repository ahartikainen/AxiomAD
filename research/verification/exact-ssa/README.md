# Round 117: exact chronological scalar SSA forward trace

`exact_ssa_forward` takes all-active input pairs and chronological binary
instructions (0 add, 1 subtract, 2 multiply). The total nonempty tape is
bounded to 1,048,576 positions; an operation may reference only earlier
positions. Every input is admitted by exact add-zero, and every node by
its locked exact local jet. Signed zeros follow the local policies.

`forward_complete` proves unique acceptance/rejection and an independent
chronological real-curve model. Each accepted position's decoded value
and JVP equal its classical value and derivative at zero along the affine
input line. The proof covers arbitrary supported topology, repeated
operands, index bounds, termination and tape length. This is scoped L4
for the forward API, not full typed SSA, reverse mode or the integrated
matrix-vector wrapper. The generated module also contains the reverse implementation; its
Round 121–124 proofs are separate from this forward lock.

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-ssa \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp \
  --matvec-all --matvec-graph --matvec-dynamic --matvec-active-all --ssa-forward
```

The stage also checks the separately identified experimental wrapper's
fresh extraction snapshot. No proof promotion is assigned to it.
