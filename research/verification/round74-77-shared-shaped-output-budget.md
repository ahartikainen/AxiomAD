# Rounds 74--77: shared reference sweep and observed shaped output budget

These rounds develop a separate *a posteriori* certificate path. They do not
prove bitwise equivalence of the optimized Rust execution schedule to the
reference schedule, and do not silently promote any of the 39 L3 groups.

## Proof chain

- Round 74 (`NativeScalarDAG`): structural interning of identical ordered
  opcode/operand rows, preservation of prefix registers, chronological
  allocation and exact-real semantics. No reassociation or floating-point
  algebraic rewrite is used.
- Round 75 (`NativeScalarSweep`, `NativeScalarSweepBudget`,
  `NativeScalarSweepDomain`): a direct forward/reverse scalar SSA traversal
  using local bounded expressions, shared primal/tangent/adjoint/mixed
  registers, fixed seeds and independently generated result order. It
  agrees in real arithmetic with the round-73 compiler, including repeated
  operand indices. Accepted radius tables establish the graph's nonzero and
  positivity domains and the open-neighborhood property for classical HVP.
- Round 76 (`NativeShapedNormalize`, `NativeShapedTape`): an independent
  shaped arithmetic specification, strict scalar vs vector(1) distinction,
  explicit scale, lane-wise add/subtract/multiply, ordered sum, constants,
  and the six supported local special arithmetic functions. An independently
  computed scalar tape and result index must agree with the typed tape.
  The proof establishes public value, coordinate gradient and classical HVP
  meaning via constant-lane extension and coordinate projection.
- Round 77 (`NativeOutputBudget`): exact-rational distance between an
  observed binary64 word and a certified reference output, plus that
  output's independently computed radius. If the combined radius is below
  the requested absolute tolerance, the observed word has that error bound
  against the public exact-real target. Nonfinite words, invalid reference
  traces, and mismatched coordinate counts are rejected. The batch shares
  a single reference admission; the per-coordinate and batch soundness
  statements are registered.

The observed result need not have the same rounding schedule as the
reference. This is intentionally a different path from universal proof of
native schedule correctness; a wrong result close enough to the exact
reference may be accepted, which is exactly the error-bound guarantee.

## Independent request and trust boundary

The harness `scripts/NativeSweepBudgetCheck.lean` constructs public lane
indices from independently supplied input/literal groups, checks group
shapes, and builds the scalar prefix and active-coordinate order (value,
active gradient, active HVP). Inactive and literal directions are zero.
Its caps are 24 flattened public/literal coordinates, 12 shaped operations,
and 128 normalized tape rows; direct-sweep requests allow 32 inputs and
128 rows. The shaped normalizer still constructs symbolic primal
expressions, whereas the direct scalar AD sweep no longer expands whole
AD expression trees. Structural interning uses linear search; the reference
implementation is not optimized for production throughput. The batch
soundness theorem takes independent coordinates and raw input words;
JSON parsing, flattening of the external request, transport, caller and
serialization binding remain outside the kernel proof. The probe calls the
actual `Plan::prepare` and `checked_workspace().hvp`, both reuse policies,
and is untrusted. No Rust runtime implementation or existing extracted
algorithm contract is modified.

## Remaining strict native L4 obligations

P1--P5 remain proved on raw trace acceptance. P6--P11 are established for
the independent shaped arithmetic reference, direct compiler and specified
projection; universal public Rust planner/lowering/execution and caller
correspondence remain open. P12 holds for an observed output admitted by
the reference gate, not for every call of the Rust API. The checker has not
been integrated into that API and no proof of mandatory invocation or
bitwise native schedule equivalence is claimed. Thus the original
whole-group maturity count remains L3 39/39, L4 0/39.

## Reproduction

Use the pinned full proof build and its `LEAN_PATH` (Lean 4.36, Mathlib and
Aeneas pins in the existing lock). Python 3.13+ is used by the fixture oracle.

```sh
python scripts/check_native_graph_budget.py sweep-results --sweep
cargo build --offline --manifest-path research/runtime/rust/Cargo.toml --example observed_arithmetic
python scripts/check_native_shaped_budget.py shaped-results research/runtime/rust/target/debug/examples/observed_arithmetic
```

The incremental audit freshly elaborates all new modules and checks their
axiom closure. Existing pinned full-audit source hashes and contract
fingerprints must match; only the additional external Rust example is added
to the reviewed source scope. The full CI proof workflow has not been run
anew in this session. See the accompanying validation archive for logs.

Fresh incremental audit: 7/7 new modules, all 57 earlier source hashes
matched, 550 registered contracts (+74), 4,334 local declarations, 2,670
theorem declarations, zero unexpected axioms, 476 previous contract
fingerprints and 110 algorithm bindings preserved. Rust 122/122 tests and
strict all-feature/all-target Clippy passed. For the 13 original valid
scalar fixtures, the direct compiler emits 462 rows instead of 1,287
(64.1% fewer). The direct sweep adds six longer/fan-out valid fixtures;
19/19 accepted and 6/6 invalid rejected, with 114 exact output bounds
checked. The shaped probe exercises 18 requests under both native arena
reuse policies: 36/36 accepted and 10/10 mutations rejected. Independent
shaped scalarization and rational second-order jets verify all 168
observed output bounds. These numerical fixtures complement, not replace,
the general Lean soundness theorems.
