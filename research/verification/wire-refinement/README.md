# Rounds 82-86: wire refinement and production integration

Baseline: rounds 78-81 (`4876a0100abaff0022b61ec4101d064e9b90acad`
original commit; replayed tree used for the round 82-83 audit). Round 84
integrates the byte-wise decoder and bounded word-level serializer into
production Rust. The official theorem lock and maturity registry are unchanged.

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

* `NativeGroupWordsProof.lean`: eight named theorems about the extracted
  `GroupWords.lean` implementation of `append_words`, `valid_group`,
  `activity_word` and `append_group`. Total WP specifications prove exact
  word order, capacity checks, validity iff acceptance, no mutation on
  rejection, and decoding of the appended group by the independent
  reference packet decoder.

The original Rust `canonical_nat` extraction failed on Rust string pattern
operations. Round 84 moves the exact, previously audited decoder source
into `research/runtime/rust/src/v4_bulk/certified_wire/`, without modifying
its bytes; `certified.rs` uses it for bounded integer decoding and unbounded
radius canonicality checks. The audit stages that same file under its
original extraction name to preserve the generated snapshot and proofs.
`group_words.rs` in the same directory is the actual bounded serializer
used by the certified runtime for inputs, literals, operation rows and
observed words. There is no separate research copy of either Rust helper.
The round-84 caller scope lock records the reviewed source changes.

The six modules compile with Lean 4.36.0 and warningAsError. The independent
audit inventories 379 declarations and 59 named targets; both generated
snapshots are re-extracted from their production sources. Four explicitly
identified compiler-generated `._unsafe_rec` helpers for total recursive
definitions remain allowed outside the target dependency closure. The
copied Lean adapter and packet definitions are checked against the actual
source text; this does not assert kernel-constant identity. The independent
wire audit is included in the native-refinement CI workflow.

The group proof establishes the integer-word serialization component, not
whole typed descriptor refinement. Rust `Shape`/`Op` mapping, input slicing,
`f64::to_bits`/`from_bits`, `u64::to_string`, UTF-8/field framing, conversion
of arbitrary-precision radius strings into exact rationals, authentic
verifier/process transport, and complete outer caller correspondence remain
open trust boundaries. No new official contract registrations or L4
promotions are made. The Rust regression suite exercises the actual
integrated parser/serializer, including overflow, large radii and capacity
edges. Successful receipt release still requires the existing authentic
verifier premise.

## Rounds 85-86: actual decoder and text/byte framing

Round 85 adds `NativeProductionPacketProof.lean` (13 named targets).
The theorem `append_group_production_spec` relates the extracted Rust
`append_group` to the actual `NativeCertifiedRequest.readGroup` kernel
constant. `append_rows_production_spec` does the same for operation rows
with the explicit row-width premise; `decode_encode_complete` establishes
full production packet round trips under the documented protocol limits.
These are not merely source-copy equivalence claims. No existing production
packet decoder or native contract theorem is modified.

Round 86 adds `NativeCertifiedText.lean`, used directly by the production
Lean executable adapter. Its pure request reader uses the proved character
splitter (rather than the historical `splitOn` implementation). It renders
only nonnegative exact rational radii with a count between 1 and 49. The
receipt framing theorem recovers the original ordered rational values,
including arbitrary-precision numerators and denominators. The independent
receipt-line reader does not model terminal newlines or Rust IO.

The production Rust formatter now checks every candidate decimal token
with the freshly extracted `decimal_matches` guard. The proof establishes
canonical ASCII decimal syntax and exact mathematical word value on success,
including agreement with Lean's natural-number parser for the explicit
ASCII character mapping. The formatter itself, final Rust `String` assembly,
and UTF-8 conversion are not extracted. The production receipt parser uses
the freshly extracted `receipt_body_end` and `field_end` functions instead
of Rust string pattern operations. The two helpers have total WP proofs
for exact LF/CRLF termination and the first ASCII space boundary. The outer
field iterator, receipt assembly, and OS transport still require formal
refinement. Existing acceptance/rejection behavior is exercised by Rust
regressions, including exhaustive short binary frames and empty fields.

`NativeTextCodecProof` (14 targets), `NativeFramingProof` (4 targets),
`NativeDecimalTextProof` (7 targets), and `NativeProductionTextGateProof`
(2 targets) add to the 13 round-85 targets: 40 new named theorems, 99 total
wire targets including the 59 historical targets. The final gate-composition
proof connects the actual packet/text round trip and authentic gate receipt
to the same ordered exact rationals. It does not prove the entire typed Rust
public API correct. The official 567-contract and 112-binding registry,
39/39 strict L3 and 0/39 strict L4 are unchanged.

The independent wire audit now supports `--native-build`. It rebuilds the
actual `NativeCertifiedRequest` and `NativeCertifiedGate` source against the
compiled native dependencies before auditing the two production bridge
modules. A standalone audit without that option checks the independent text,
byte and reference packet modules only (84 targets) and explicitly reports
that the production bridge was skipped. CI retains the complete native
verifier build and passes it to the full wire audit. The native installation
also compiles and retains the actual `NativeCertifiedText` source/module
needed by the executable adapter.

## Reproduction

Run from the repository root with the pinned Lean and Aeneas/Mathlib
compiled library directories in `LEAN_PATH`. The output path must not exist.

```sh
python3 scripts/run_wire_refinement.py \
  --output /tmp/wire-refinement-audit \
  --aeneas /path/to/aeneas-bin \
  --nightly /path/to/rust-nightly \
  --native-build /path/to/full-native-verifier
```

`--aeneas` points to a directory containing `charon` and `aeneas`.
`--nightly` contains `bin/rustc` and `lib`. Supply `--mathlib` for a
Mathlib checkout if its compiled libraries are not already on LEAN_PATH.
Obtain the full native verifier with `scripts/run_native_refinement.py --verifier-build` (and the usual pinned toolchain arguments). Omit `--native-build` for the standalone subset.
Use `--snapshot-only` to kernel-check the retained generated source without
fresh extraction. Use `--timeout` to increase the per-command limit.

The audit is intentionally separate from the production contract registry.
