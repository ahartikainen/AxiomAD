# Round 116: atomic exact active-cotangent matrix-vector AD

The direct raw-word API `exact_matvec_active_all` materializes the complete
row value/JVP and shared-vector and row-major matrix VJP/directional VJP
arrays. `array_complete` refines the independent ordered coordinate
admission policy, including all-or-nothing rejection, shape, extent, order,
termination and each classical coordinate postcondition. The supplied
cotangent and its direction are independent inputs; their downstream
provenance is not established by this theorem. The 1,048,576-pair cap bounds
logical output, not heap allocation failure or total process memory.

Fresh extraction and strict audits:

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-active-all \
  --timeout 600 --sum --dot --matvec --pullback --matvec-hvp \
  --matvec-all --matvec-graph --matvec-dynamic --matvec-active-all
```

This is scoped L4, not a whole `linear` group promotion. The source and
contract lock includes all previous composition dependencies.
