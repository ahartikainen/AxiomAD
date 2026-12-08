# Round 66: ordered native accumulation and checked gradient export

## Actual runtime boundary

The V4 bulk sum pullback and weighted axpy/score accumulation call shared Rust
functions extracted directly with Charon/Aeneas. The actual gradient export
uses the checked generic routine rather than independent unchecked indexing.
The shared input descriptor replaces the previous local descriptor.

## Proofs

- `NativeV4Accumulation.lean`: exact broadcast over the destination slice
  and repeated updates in source order. The primitive method correspondence
  premise is explicit and total. No associativity is assumed.
- `NativeV4WeightedAccumulation.lean`: exact weighted zip accumulation over
  the minimum length, preserving the unmatched destination suffix. The
  primitive's operand order and repeated updates are explicit.
- `NativeV4GradientCopy.lean`: checked source/destination span copying,
  exact lane correspondence, bounds and untouched cells.
- `NativeV4GradientExport.lean`: export of active inputs in supplied descriptor
  order, exact widths, zero fill for disconnected inputs, no writes for
  inactive inputs, exact coverage and no stale cells after success. A failing
  row does not change the destination, but a full rejected export may retain
  an already written prefix. No result is published after rejection.

The complete fresh audit passes 289 native statements, 70 Rust bindings,
35 modules and 2,260 local declarations; 260 previous contract fingerprints
and 65 algorithm bindings are preserved. Zero unexpected axioms; four existing
Lean-generated unsafe constructor indices, no new handwritten unsafe proof
definitions. The initial audit detected an unnecessary extracted Debug
formatter axiom: the derive was removed without changing the axiom allowlist.
Ordinary (2,327) and FloatSpec (77) theorem registrations are unchanged and
were not independently rebuilt. No whole-operation L4 promotion.

## Validation and cost

113 Rust regression tests, strict all-features Clippy, 20 integrity policy
tests and the Lean integrity fixture pass. Independent oracles include
2,025 ordered accumulation cases, 14,406 checked-copy cases and 197,568
gradient-export cases. Five new mutation definitions challenge operand order,
weighted multiplicands, copy lane selection, activity and trailing cells.
See the accompanying validation archive for the actual mutation outcomes.
The new export adds checked bounds/widths, and accumulation preserves original
zip and arithmetic order. No performance benchmark was run.

## Remaining proof boundary

The generic accumulation methods require primitive correspondence; concrete
IEEE operations and directional Jet instances are not yet proved. The supplied
input descriptor's activity, width, slot and lifetime must still be connected
to actual graph inputs and executor access order. The complete reverse
accumulation dispatch, scalar/mixed-precision and score arenas, slice splitting,
SIMD, special functions, forward/reverse AD and HVP remain incomplete.
Allocator search termination and completeness remain separate from admission.
The audit is tied to source snapshots/hashes, not a proof of the compiler or
release binary. No fresh Python runtime regression, AVX-512 release check,
remote CI, release provenance or historical Mathlib/FloatSpec audit.
