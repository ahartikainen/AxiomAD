# Round 82-83: independent wire refinement experiments

Baseline: rounds 78-81 (`4876a0100abaff0022b61ec4101d064e9b90acad`
original commit; replayed tree used for the audit). No production source,
contract locks or maturity registry are changed.

## Results

* `NativeWireRefinement.lean`: 18 named theorems about canonical decimal
  fields, field limits, exact splitting and a numeric receipt model. The
  actual adapter functions are copied with private visibility removed;
  the complete character-splitting round trip is for a proposed alternative.
* `NativePacketCodecRefinement.lean`: 24 named theorems about the copied
  Lean packet decoder, word round trips, row boundaries, active slots,
  projection sizes and `decode_encode_complete` under its explicit premises.
* `NativeDecimalCandidateProof.lean`: 9 named theorems about the proposed
  Rust byte-wise decimal decoder, freshly extracted into
  `CandidateDecimalBytes.lean`. The total WP specification proves exact
  decimal accumulation and rejection of noncanonical strings or overflow.

The original Rust `canonical_nat` extraction fails in the pinned Aeneas
translator on Rust string pattern operations. The byte-wise replacement
is a research candidate only, not a production replacement. The typed
Rust request serializer, receipt transport, binary64 reinterpretation,
and end-to-end certified caller correspondence remain open. No L4 promotion.

The four modules were compiled with Lean 4.36.0 and warningAsError. The
independent audit inventories 306 declarations (174 theorem declarations
including generated ones), 51 named proof targets, zero unsafe declarations
and zero unexpected axioms. Four compiler-generated `._unsafe_rec` helpers
for total recursive definitions are explicitly identified; their partial
flags are retained in the report, and none is in the local dependency
closure of a target theorem. Source copies are checked against the baseline
text; this is not kernel-constant identity. The decimal extraction snapshot
was reproduced byte-for-byte using the pinned tools. The existing Rust
scope snapshot still matches. Full production CI was not rerun.

## Reproduction

Run from the repository root with the pinned Lean and Aeneas/Mathlib
compiled library directories in `LEAN_PATH`. The output path must not exist.

```sh
python3 scripts/run_wire_refinement.py \
  --output /tmp/wire-refinement-audit \
  --aeneas /path/to/aeneas-bin \
  --nightly /path/to/rust-nightly
```

`--aeneas` points to a directory containing `charon` and `aeneas`.
`--nightly` contains `bin/rustc` and `lib`. Supply `--mathlib` for a
Mathlib checkout if its compiled libraries are not already on LEAN_PATH.
Use `--snapshot-only` to kernel-check the retained generated source without
fresh extraction. Use `--timeout` to increase the per-command limit.

The audit is intentionally separate from the production contract registry.
