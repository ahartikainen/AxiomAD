# Round 36: premise review and native refinement

## Scope

The new audit inventory records proposition and instance binders from actual
kernel theorem types, including private and generated local theorems. These
are candidates for semantic review, not errors. A positive shape or a nonzero
pivot can be a necessary mathematical domain restriction; an enclosure or a
trace equality is an implementation obligation that needs a checked producer.
The inventory is generated only for successfully audited modules. This round
reviews the following representative contracts, not all historical proofs.

| Reference contract | Assumption class | Producer or remaining obligation | Status |
|---|---|---|---|
| `NativeTapeReference.run_sound`, `complete_trace_sound` | Enclosure and complete ordered slot binding | Typed reference admission; bind actual tape, inputs, seeds and all native slots | Native binding open |
| `NativeGraphJets.eval_sound` | Enclosure | Independent graph checker; bind actual graph and result | Native binding open |
| `NativeUnaryAdmission.within_sound` | Enclosure | Reference checker; unify separate decoder and native operation | Open |
| `NativeIntervalGate.relative_gate_sound` | Enclosure and acceptance | Independent certified enclosure; implement and validate native sharp gate | Open |
| `RoundingExpressionBudget.rounded_expr_error_bound` | Global rounding bound | Replace with reached-argument contract; certify each machine operation | Local contract proved; machine bound open |
| `ReductionTreeError.error_bound` | Rounding and leaf errors | Check actual schedule, leaf ownership and operation-level errors | Open |
| `GammaPointConvergence.positive_point_tight` | Positive domain | Runtime domain check; adaptive joint derivative tail bounds | Open for joint derivatives |
| `BetaAdaptiveReference.mass_box_tight` | Positive shapes and interior threshold | Enforced domain and adaptive joint derivative enclosures | Open for joint derivatives |
| `BetaJointHessian.shape_a_a_derivative` | Positive shapes, interior x | Enforce exact domain; numerical derivative enclosure | Numerical binding open |
| `BetaInverseJets.pdf_box_sound` | Positive domain and enclosure/lower bounds | Certified active-shape inverse-beta solver and PDF enclosure | Open |
| `V3IndexedWire.roundtrip` | Bounded lengths, typed parser | Shared checked size guards; actual V3 parser refinement | Integer guards proved, parser open |
| `StructuredWire.flatten_val` | Typed indices | Actual layout/index calculation | Reverse reference guard proved, layout open |
| `TriangularResidual.residual_error` | Nonzero diagonal and exact solve relation | Certified residual and triangular input binding | Open |
| `StructuredReplay.execute_agrees` | Agreement on live frontier | Bind actual liveness, aliasing and replay schedule | Open |
| `UnifiedCompiler.compile_value`, `compile_jet` | Exact semantic input/curve contract | Native lowering and runtime trace refinement | Open |
| `Binary64Certificate` | Word-width and finite/positive/nonzero admission | U64 bounds and actual extracted shared guards | Three decoder bridges proved |

## Checked native source

`research/runtime/rust/src/native_guards.rs` is shared by the actual V2/structured
runtime. Fresh extraction uses Charon's Aeneas preset, with warnings treated
as errors. The isolated extraction does not include unrelated evaluator code.
The six proofs in `NativeGuardsProof.lean` give total success/rejection
specifications of the generated definitions. The three proofs in
`NativeBinary64Refinement.lean` connect bit-pattern predicates to the exact
rational decoder for every U64, including subnormals, both signed zeros,
infinities and all NaN payloads. The limit is 1,000,000; the resource arithmetic
proofs are for Aeneas's modeled Usize domain. The finite-word proof does not
establish correct IEEE arithmetic, log, reciprocal or their derivatives.
The bridge from a Rust float to its bit word (`to_bits`), the compiler,
extraction semantics, code generation and callers remain trusted/unverified.

The rounding-budget case now has local contracts on only reached operations;
the old global theorem remains available. No error allowance is weakened,
and no proof establishes an IEEE rounding bound for arbitrary real numbers.

## Reproduction

Use the pinned Lean/Mathlib cache, Aeneas nightly-2026.12.07-7d2dc39,
Charon e24d723784bbaf54f33165d3b50ef1fe056de168, and Rust nightly distribution
2026-11-25. The native runner snapshots the exact input and generated Lean
source, checks pinned versions, and rejects proof, axiom and inventory failures.

```sh
python scripts/run_native_refinement.py --mathlib "$MATHLIB_HOME" \
    --aeneas "$AENEAS_HOME" --nightly "$CHARON_NIGHTLY_HOME" \
    --output native-refinement-report --timeout 240
python scripts/test_research_audit.py
(cd research/runtime/rust && cargo test --offline)
```

The shared historical audit runner now emits a `premise-inventory.jsonl`
for passed cases. The entire historical suite must still be rebuilt; the
inventory is not a classification of all premises in all cases yet.

FloatSpec's SimprocWP and Core/Zaux compiled using the existing Lean version
and FloatSpec's lint configuration. The complete FloatSpec dependency graph
and IEEE rounding layer have not been verified. FloatSpec is therefore not a
required dependency of the new checked native proofs. The native changes are
not performance-benchmarked. Next steps: local IEEE rounding certificates,
actual trace binding, parser/lowering refinement and reduction schedule binding.
