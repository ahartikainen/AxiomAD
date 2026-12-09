# Rounds 105–107: reusable forward execution and general derivatives

Implementation track; no new Lean theorem or maturity promotion.
Baseline: `7524032` (round 104).

## Implementation

- V3 exposes a reusable scalar-value forward path without slope/adjoint
  evaluation and a reusable dual forward/JVP path. Both reuse existing
  instruction implementations; no alternative graph interpreter is added.
- V4 adds opt-in `Plan::prepare_general` for a single scalar/vector output.
  The legacy `prepare` and scalar gradient/HVP contracts remain scalar-only.
  The existing planner determines complete output span lifetimes and initial
  reverse arrival. General VJP checks the seed extent and finiteness before
  the forward sweep, initializes the adjoint span, and seeds all its lanes.
  It uses the existing reverse traversal once, not repeated scalarization.
- Forward-only V4 evaluation skips reverse traversal. For the arithmetic
  subset, value-only special and checked lane implementations do not compute
  derivative coefficients. Checked primal operations retain the same
  candidate admission checks. No change to the checked arithmetic oracles.
- The public crate exposes JVP/VJP for all ordinary policies and dense
  Jacobian/Hessian helpers using basis sweeps. Matrices are row-major,
  compact-active ordered, bounded, and returned only on complete success.

## Verification boundary and source review

The four changed native source files are `structured/execution.rs`,
`structured/first_order.rs`, `v4_bulk.rs` and `v4_bulk/checked.rs`. The
original scalar-seed helper, native guard algorithms, exact/rounded
arithmetic, negation graph engine, wire codec and all Lean definitions are
unchanged. No certified scalar caller source is modified. The new scalar
and vector seeded methods do not inherit a graph-refinement theorem.

The native source inventory was refreshed after source review. The
`lane_value` and `certified_step` caller inventories add the checked
workspace file; caller status remains `unproved`. The V4 arithmetic and
negation-graph contract locks update only their reviewed caller source
hashes and the dependent lock hash, not their theorem fingerprints. The
main native contract lock remains byte-for-byte identical. The full Lean
and Charon/Aeneas audit was not rerun. A source-inventory match is not a
fresh formal proof.

## Test scope and limitations

Linux Rust 1.100.1: existing 147 native tests, new/existing facade tests,
strict Clippy with all features, existing integrity/trace tests, generated
scalar and vector graph oracles, both arena reuse settings and ordinary
execution policies. Windows, macOS and Rust 1.85 CI is configured but not
executed here. The live external Lean certificate process is not retested.

One output node (possibly vector-valued) is supported; packing multiple
independent output nodes remains future work. The certified policy remains
scalar-only. General seeded V4 methods are not the exact negation graph
specialization and can differ in signed zeros/rounding order. JVP/VJP may
still have conservative local-jet derivative guards; the native arena
storage is still planned for reverse even for forward-only calls. Advanced
special/statistical operations outside the facade arithmetic subset may
still evaluate local scores/derivative checks. Owned facade output vectors
allocate; no global allocation-free or performance claim is made. Dense
limits: 1,000,000 entries and 4,096 basis sweeps. No numerical symmetrization
or approximation of Hessians by finite differences.
