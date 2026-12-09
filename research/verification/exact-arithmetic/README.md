# Rounds 91-92: candidate-free exact scalar arithmetic

This research runtime API uses raw binary64 words and integer arithmetic.
`exact_arithmetic::{exact_add_words, exact_sub_words, exact_mul_words,
exact_div_words}` are scalar primitives. `exact_{add,sub,mul,div}_jet` are
local jets of two active scalar inputs; `exact_{square,reciprocal}_jet`
are local jets of one active scalar input. Each jet returns its primal,
directional derivative, partial gradient and HVP coordinates as raw words.

## Contract and limitations

* The extracted integer search is total: its decreasing interval contains
  every matching finite magnitude until success or exhaustion. The ratio
  postcondition proves exact matching and sign-word construction on success,
  and absence of a matching finite magnitude on valid-parameter failure.
* The four primitive theorems prove total extracted execution and exact
  rational results on acceptance. Nonfinite operands and division by zero
  cannot produce an accepted result.
* The six jet refinement theorems connect every accepted word to exact
  rational results and the classical real derivatives, including the
  directional derivatives of the component gradient fields (HVP).
* Twenty additional admission-policy theorems characterize the total execution
  against an independent relational policy built from exact integer alignment,
  rational matching and sequential intermediate checks. The six full-refinement
  theorems prove both this policy and the classical numerical postcondition.
  The policy includes rejection for coefficient overflow and unrepresentable
  intermediates. Round 92 proves the global functionality of this same
  relational policy without changing its definitions.
* The 34 new policy theorems prove that the independent specification has
  exactly one result (including `None`) for every machine-word request.
  The four primitive and six jet completion theorems establish
  `CompletePolicyRefinement`: the extracted result is `ok r` **if and only
  if** the original policy admits `r`, rejection is equivalent to there
  being no admitted successful result, and every policy result satisfies
  the numerical postcondition. The ten public completion theorems have
  no additional propositional premises. Thus there is no arbitrary
  rejection or arbitrary word choice within the pre-existing policy.
* The API may reject whenever an intermediate is not exactly representable.
  The existing 128-bit sum alignment can conservatively reject wide gaps.
  These are not general round-to-nearest kernels. No complete finite-domain
  admission claim is made for the jets. Numerical guarantees concern real
  values, so the two signed zeros both denote zero. This does not claim
  bit-for-bit IEEE arithmetic equivalence for all operations.
* The actual V4 prepared/mixed/checked/certified graph, hardware floating
  point, SIMD, FFI, and legacy caller boundaries are not proved by these
  local jet theorems. No whole-operation-group L4 promotion is made.
  The complete scoped negation API remains separately recorded. Round 92
  records six additional complete scoped L4 **bounded exact-policy** jet
  paths. This classification means complete native refinement of the
  existing explicit `Option` contract over all machine words, not complete
  admission of all finite inputs. It does not change the whole-group L4
  criterion. The four primitive completion theorems are also locked;
  primitives are not counted as separate AD paths.

No numerical candidate, floating-point operation, external process or
receipt transport is required in the exact arithmetic functions. The
ordinary pinned Rust-to-Lean extraction and compiler/machine foundations
remain trusted. The Rust probe and Python rational oracle are regression
checks and are not part of the proof.

```rust
use axiomad_v2::exact_arithmetic::exact_mul_jet;
let j = exact_mul_jet(3.0_f64.to_bits(), 4.0_f64.to_bits(),
                      2.0_f64.to_bits(), (-1.0_f64).to_bits()).unwrap();
assert_eq!(f64::from_bits(j.value), 12.0);
assert_eq!(f64::from_bits(j.tangent), 5.0);
assert_eq!(f64::from_bits(j.gradient_a), 4.0);
assert_eq!(f64::from_bits(j.gradient_b), 3.0);
assert_eq!(f64::from_bits(j.hvp_a), -1.0);
assert_eq!(f64::from_bits(j.hvp_b), 2.0);
```

## Reproduction

```bash
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-arithmetic-audit \
  --timeout 600
(cd research/runtime/rust && cargo test --locked --offline)
(cd research/runtime/rust && cargo build --locked --offline --example exact_arithmetic)
python3 scripts/check_exact_arithmetic.py research/runtime/rust/target/debug/examples/exact_arithmetic
```

The audit uses the pinned toolchain and freshly extracts `native_guards.rs`
unchanged, then extracts an extension containing the actual new Rust module.
Every previously generated declaration block must remain byte-for-byte
identical. The extension-only Lean snapshot imports that unchanged module;
this avoids redefining the older locked symbols. The proof closure is
compiled from source, audited for axioms, unsafe and partial dependencies,
and compared with the reviewed contract lock. The old native registry
bindings and theorem lock remain unchanged; four lexical caller inventories
were updated in round 91 to include the Rust module. The round-92 lock
is separate, binds the original round-91 lock by SHA-256, and preserves
all 62 earlier theorem fingerprints. Normal audit checks both locks.
