# Round 90: first complete, explicitly scoped native L4 path

## Scope and contract

`axiomad_v2::exact_negation::{exact_negation_words, exact_negation_chain_words}`
is a public production Rust entry point in the research runtime crate. It
is not an experimental prover, external candidate, or copied mock of a
caller. It admits exactly two finite IEEE binary64 words (one active scalar
input and a direction). A chain of `n` negations denotes the independent
recursively specified real function `negChain n`, including identity for
`n=0`. All `u64` chain lengths are supported. The four named output fields
are value, directional derivative, gradient and Hessian-vector product.

The full extracted Rust definitions are freshly checked by the theorems
`NativeExactNegationProof.exact_negation_refinement` and
`NativeExactNegationProof.exact_chain_refinement`. These quantify over all
machine words and lengths, with no external propositional premises. Their
**total** Aeneas postcondition establishes:

* no failure/divergence/overflow in the extracted execution;
* rejection (`None`) precisely when either input word is nonfinite, and
  success for every finite pair;
* exact sign-word transformation, including preservation or reversal of
  the signed-zero bit as appropriate for the chain parity;
* exact rational decode of all four returned words;
* agreement with the real function, its classical derivative, its
  directional derivative and its second derivative times the direction;
* zero numerical error, with HVP represented as positive zero.

No numerical candidate, float reinterpretation intrinsic, external
verifier, receipt, process transport or dynamic allocation occurs inside
this public word API. The proof uses the pinned Rust-to-Lean translation
semantics and the ordinary trusted compiler/machine and Lean/Mathlib
foundations. We do not prove the toolchain itself or the caller's choice of
words. Conversions using `f64::to_bits` or `f64::from_bits` outside this API
remain at the existing representation boundary.

```rust
use axiomad_v2::exact_negation::exact_negation_words;

let jet = exact_negation_words(3.0_f64.to_bits(), 2.0_f64.to_bits()).unwrap();
assert_eq!(f64::from_bits(jet.value), -3.0);
assert_eq!(f64::from_bits(jet.tangent), -2.0);
assert_eq!(f64::from_bits(jet.gradient), -1.0);
assert_eq!(f64::from_bits(jet.hvp), 0.0);
```

This is the first **complete scoped L4** path recorded in `maturity.json`.
The original shaped V4 and strict whole-operation-group scopes remain
unchanged: `neg.native_l4.complete` is still false, all 39 reference groups
remain L3, and zero of 39 whole native groups are promoted. This new API
does not prove arbitrary graphs containing negation, V4 plan preparation
or optimization, legacy/mixed/checked/certified callers, SIMD, FFI, or
hardware floating point. Comparisons with existing V4 are tests only.
This distinction prevents a narrower API from silently satisfying the
previous broader promotion criterion.

## Reproduction

Run with the pinned tools. No prior native verifier build is needed; the
runner freshly extracts both `native_guards.rs` (shared existing lemmas)
and `exact_negation.rs`, and rebuilds the exact dependency closure from
source.

```bash
python3 scripts/run_exact_negation.py \
  --mathlib /path/to/mathlib4 \
  --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly \
  --output /tmp/axiomad-exact-negation-audit \
  --mutations
```

The runner pins Lean, Mathlib and its packages, Charon, Aeneas and the Rust
nightly, compares fresh exact-negation extraction byte-for-byte, inventories
kernel declarations, checks axioms and the safe dependency graph, and
checks the reviewed contract fingerprint lock. `--bootstrap-lock` can
create a missing lock explicitly but cannot overwrite it. Normal auditing
never writes to the lock. The prior 567-contract and 112-binding official
registry and the 118 wire targets are not rewritten.

The optional mutation checks re-extract actual modified Rust source and
require the unchanged proof to fail after the mutated translation itself
compiles. The Rust integration tests independently exercise boundary words
and compare with ordinary V4 on selected finite graphs.

```bash
cd research/runtime/rust
cargo test --locked --offline --test exact_negation
```
