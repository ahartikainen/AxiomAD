# Rounds 78--81: request-bound certified public arithmetic workspace

## Scope and theorem

`NativeCertifiedRequest` defines a versioned canonical Nat-list packet and
checks the public graph, input and literal groups (including scalar versus
vector(1)), exact binary64 words, activity, zero inactive/literal directions,
ordered active coordinates and tolerance. The candidate generator is not
trusted. `NativeCertifiedGate.certifyPacket_sound` establishes a `Bound`
public model and `BatchPost` for **each** requested observed result word.
The reference compilation, domain and numerical error proofs are from rounds
73--77. A failed gate returns no receipt.

The Rust `CertifiedPlan` preserves the input descriptors and literal words
from the public call before preparing the native plan. Its `CertifiedWorkspace`
uses the actual checked V4 native workspace, takes one owned snapshot of the
value/gradient/HVP words, and submits the whole request and output snapshot
to the mandatory verifier. It never uses an unchecked fallback. The receipt
must echo every raw request word; the output snapshot must be the exact
packet suffix, with one rational radius for each word.

`NativeReceiptBinding.release_certified_words_spec` is a refinement of the
**actual** freshly extracted generic Rust release function in
`native_guards.rs`. It first invokes its receipt provider. Given the explicit
`authentic` oracle premise (the receipt comes from `certifyPacket`, and the
transported rational radii decode to exactly those of that receipt), a
successful release returns the original observed vector, a decoded public
request, `Bound` and `BatchPost`. `release_certified_words_rejected` proves
that an absent receipt cannot yield a result. The proof does not assume the
native numerical evaluator is correct or has the same rounding schedule.

The opt-in API supports constants, scalar or vector add/subtract/multiply,
scalar-vector scale, ordered sum, and negation, square, reciprocal, division,
square root and FMA. It rejects unsupported ops and invalid real domains.
The absolute tolerance is a rational number with u64 numerator and nonzero
u64 denominator; every output has a nonnegative exact rational radius
returned as decimal numerator and denominator strings. The gradient API
certifies the HVP path with a zero direction and then returns value and
gradient. On failure it returns an error, not the native output.

## Build and use

Run a complete pinned native refinement audit, retaining its compiled modules
in a new directory. Paths below are examples; substitute your pinned tool
locations. Use the existing Mathlib, Aeneas and Charon nightly installations.

```sh
python scripts/run_native_refinement.py --mathlib /tools/mathlib4 \
  --aeneas /tools/aeneas --nightly /tools/nightly \
  --output native-report --timeout 600 --verifier-build /tools/axiomad-verifier
```

Only a successful full audit and contract lock publishes
`verifier-installation.json`. The file gives the absolute Lean executable,
adapter and LEAN_PATH, the adapter digest and proof lock digest. Protect the
entire installation and dependencies against modification. The Rust API
validates path forms but **does not authenticate those files itself**.
Use the actual pinned installation, not an arbitrary executable. An attacker
who replaces the verifier could fabricate a plausible receipt; the authenticity
premise would not hold. A failed audit may leave incomplete build files but
will not publish a successful installation manifest.

```rust
use axiomad_v2::v4_bulk::{AbsoluteTolerance, CertifiedPlan, Input, LeanVerifier, Op, Shape};
use axiomad_v2::v4_special::SpecialFunction;
use std::{ffi::OsStr, time::Duration};

// The three paths are supplied by the successfully audited installation.
let verifier = LeanVerifier::new(
    lean_path_to_executable, adapter_path,
    OsStr::new(lean_library_path), Duration::from_secs(120),
)?;
let inputs = [Input { shape: Shape::Scalar, active: true }];
let ops = [Op::Special { input: 0, function: SpecialFunction::Square }];
let plan = CertifiedPlan::prepare(&inputs, &ops, 1, true)?;
let mut ws = plan.workspace(&verifier)?;
let r = ws.hvp(&[4.0], &[0.5], AbsoluteTolerance::new(1, 100000000)?)?;
// value 16, gradient [8], HVP [1], one bound per coordinate
println!("{} {:?} {:?}", r.value(), r.gradient(), r.product());
for e in r.radii() {
    println!("{}/{}", e.numerator(), e.denominator());
}
```

## Runtime boundaries and performance

The strict audited mathematical result is **conditional on acceptance**;
there is no completeness claim. A true result may be rejected by conservative
bounds or resource limits (24 flattened public/literal coordinates, 12 shaped
operations, 128 normalized tape rows, 256 packet fields, bounded response,
timeout). This prototype launches Lean for each call and loads a large
proof environment; it is not a production throughput solution. The process
uses stdin/stdout rather than persistent data files, and no shell or search
through PATH. The trusted adapter is a one-request process. Process spawning,
text encoding/decoding, Rust f64 bit reinterpretation, the Rust public
Op-to-descriptor/packet correspondence, and the full outer caller/control
flow remain engineering code and trust boundaries, not fully extracted proofs.
The default and existing locally checked APIs remain unchanged.

Round 81 therefore records a **verified native release core** and **opt-in
certified result API**, not universal L4 for any whole operation group. The
strict whole-group policy stays at L3 39/39 and L4 0/39. The next work is
extracting the public descriptor-to-packet core and proving its mapping to
public semantics, reducing the trusted transport, and expanding scope.

## Validation

The fresh generated Rust extraction and three new modules passed the strict
kernel/declaration and axiom audit. The 63 other audited module source hashes
match the round-77 baseline, and all old generated declaration records match
exactly. All 550 old contract fingerprints and 110 old algorithm bindings
are preserved. This is an incremental audit, not a new complete CI run.
The new integration harness checks actual certified Rust calls against an
independent rational oracle and includes failure injection. To run it against
a retained full build, set `AXIOMAD_LEAN`, `AXIOMAD_CERT_ADAPTER`, `LEAN_PATH`
from the installation manifest and `AXIOMAD_CERT_TIMEOUT_MS=120000`, then:

```sh
cargo build --locked --offline --manifest-path research/runtime/rust/Cargo.toml --example certified_arithmetic
python scripts/check_certified_workspace.py certified-results research/runtime/rust/target/debug/examples/certified_arithmetic --workers 1
```

The native CI workflow also invokes this harness after the full proof build.

Fresh local audit: 67 modules (4 freshly audited, 63 source-hash matched),
567 registered contracts (+17), 112 extracted Rust bindings (+2), 4,646
local declarations and zero unexpected axioms. Rust 124/124 and strict
all-target/all-feature Clippy passed. The full local integration suite used
`--batch-relay` (test-only Unix socket relay to a shared Lean process): 55
fixtures, 42 successful certified API calls and 13 expected rejections,
182 independently checked output bounds. Both native reuse policies,
zero-active/literal outputs, gradient, and a rejection followed by a
successful call on the same workspace are covered. The separate direct
one-shot process multiplication retry passed five output bounds. The
first parallel one-shot run encountered a resource/timeout rejection;
raising the timeout and using one shared test process resolved it. CI
uses the direct one-shot protocol, one worker and a 120-second per-call
limit. The batch relay is not a production dependency.

## Round 84 follow-up

The production certified workspace now uses the extracted and audited
byte-wise decimal decoder and bounded group/word encoder. See
[`wire-refinement/README.md`](wire-refinement/README.md) for proof scope,
reproduction, and remaining descriptor and transport obligations. The
trusted outer caller is not yet fully refined; the original strict L4
status and authenticity premise remain unchanged.
