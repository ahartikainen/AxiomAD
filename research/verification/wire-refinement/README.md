# Rounds 82-89: wire refinement and production integration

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


## Rounds 87-89: descriptor, exact word semantics and composed release

`descriptor.rs` is a new production extraction input. The original public
`Shape` enum is now defined there and reexported at its existing public
path; the admitted `ArithmeticOp` enum represents exactly the twelve wire
operation tags (including literals and scale). The actual public `Op` and
`SpecialFunction` projection to that subset still lives in `certified.rs`.
`NativeDescriptorProof` proves four total WP specifications: shape encoding,
operation row encoding, round trip through the actual Lean `parseOp`, and
the value/gradient versus HVP split index. The index cast uses the explicit
platform condition `Usize.max <= U64.max`.

`NativePublicResultProof` proves 15 named theorems. In particular,
`ieee_decode_wordRat` and `ieee_decode_real` establish that the independently
specified IEEE binary64 rational decoder agrees exactly with the numerical
certificate's word interpretation, for every finite word. `batch_point`
converts the batch postcondition to an individual decoded rational bound
with a nonnegative radius, and `batch_take`/`batch_drop` preserve it under
ordered projections. `release_exact_packet_pointwise` strengthens the
actual extracted release theorem to the specified request, rather than an
existentially chosen packet. `release_partition` proves the ordered
value/gradient prefix and HVP suffix bounds. `release_from_delivered_text`
composes the production packet decoder, gate and text codec with the
extracted Rust release function under explicit typed-packet and delivery
premises. No native numerical evaluator correctness is assumed.

Both public certified result types now expose `words()` alongside `radii()`.
The HVP result retains exactly the released raw words; gradient keeps the
same prefix as its radii. Float reconstruction is guarded by a finite-word
check and bit round-trip check. These tests are not a formal model of Rust's
floating-point intrinsics. No changes were made to native AD arithmetic or
the existing official contract statements.

The full wire audit now includes four fresh extraction inputs and 118 named
targets. Lean generates two unsafe *executable* `ctorIdx._impl` helpers for
the new Rust inductive descriptors. The audit permits only those two
explicitly named helpers in `Descriptor`, checks their inductive parents,
and rejects unsafe, partial or axiomatic declarations in any registered
proof's dependency graph across all inventoried wire modules. This is not
an exception for unsafe proof dependencies or unexpected axioms. The
exception and cross-module rejection are regression-tested in CI.

Round 89 records all 39 group decisions in `round89-l4-audit.json`. The
official 567-contract / 112-binding registry and strict maturity levels are
not promoted. The outer typed `Op`/`SpecialFunction` match, literal ordinal
assignment, complete request assembly, byte-to-radius receipt assembly,
Rust float intrinsics, and verifier deployment / OS transport authenticity
are still explicit integration boundaries. The opt-in certificate does
not cover all domains or the legacy and optimized native APIs.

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
