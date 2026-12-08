# Round 58: stable reductions, active CDFs and numerical admission

Baseline: GitHub archive `4d7222d0eecf0177a74232d7d43118fca3ca32b7` (Round 57).
These experimental native V4 binary64 providers are not general Stan overloads.
No automatic Stan import or C ABI changes. Finite output jets are required;
finite machine inputs need not all be admitted. Compact f64 fixed data is
supported; new operators do not claim narrow-precision refinement.

## Native scope

- Nonempty vector log-sum-exp and softmax (max-shift, centered differentiation),
  log-difference-exp for x > y and two-component probability-weighted log-mix
  for 0 < theta < 1. Softmax has a vector output with reverse liveness and
  mixed-mode rules. Log1pmx has a separate provider on [-0.5, 0.5].
- Real Lambert W0 on [-1/e + 1e-8, 1e100], W-1 on
  [-1/e + 1e-8, -1e-100], excluding non-finite jets. Log-space bisection and
  small-argument treatment; no universal branch-point accuracy claim.
- 2F1 with fixed a,b in [0,4], c in [0.5,8], active z in [-0.5,0.75].
  Compensated series and ratio guard. Owen T jointly active h in [-8,8],
  a in [-4,4], Simpson refinement check and analytic joint derivatives.
- Active gamma CDF shape/rate/argument, shape/rate in [0.5,8] and rate*x in
  [1e-4,8]; active beta CDF shapes in [0.5,8], x in [1e-4,0.9999]. Lower,
  upper, log lower and log upper probabilities; second-order forward jets of
  finite series. Previous fixed-parameter providers remain available.
  Active-series truncation and rounding are not universally certified.

## Reference certification

Two new Lean research cases with twelve registered theorems compile strictly
and pass local kernel axiom audits (44 declarations, 23 theorem declarations
including helpers, no unsafe declarations or unexpected axioms). Total ordinary
registry: 296 cases / 2327 statements; plus 77 optional statements = 2404.
Relevant dependency modules were freshly compiled/audited; no whole-registry
or optional FloatSpec re-audit. The theorems establish exact-rational ball
acceptance for reported log1pmx values and 2F1 argument jets, equivalence of
an optimized rational 2F1 checker with the previous checker, and unique-root
Lambert branch brackets from independent outward exponential bounds. The
Lambert brackets certify locations, not inverse gradients/Hessians.

The executable standard-library Python Fraction checker mirrors these
formulas. It admitted 96 2F1 records (value and argument derivatives), 11
log1pmx values and 19 Lambert brackets; rejected all four negative controls.
Each reported float is interpreted as its exact binary64 rational value.
2F1 uses tolerance 1e-8*(1+abs(reported)) independently per component;
log1pmx uses 1e-12*(abs(reported)+1e-32); Lambert location brackets use
radius 1e-9*abs(reported), with a special zero radius of 1e-12.
The script emits Lean evaluation fixtures and expected Boolean decisions.
Lean compilation and theorem audit passed, but direct fixture evaluation
exceeded local resource limits. Python/Lean and native/CSV correspondence are
not formally proved: the Python decisions are independent exact-rational
checks, not a claim that Lean executed or verified the entire native trace.

## Reproduction and validation

From the repository root:

```sh
cargo test --locked --offline --manifest-path research/runtime/rust/Cargo.toml
cargo test --locked --offline --release --features avx512 --manifest-path research/runtime/rust/Cargo.toml
cargo clippy --locked --offline --all-targets --features avx512 --manifest-path research/runtime/rust/Cargo.toml -- -D warnings
cargo run --locked --offline --release --example v4_round58_trace --manifest-path research/runtime/rust/Cargo.toml > round58-trace.csv
# Optional mpmath dependency for the independent high-precision oracle.
python scripts/check_v4_round58.py round58-trace.csv > round58-oracle.json
python scripts/check_round58_certificates.py round58-trace.csv --output round58-certificates
python scripts/build_implementation_inventory.py --output round58-inventory
cargo build --locked --offline --release --manifest-path research/runtime/rust/Cargo.toml
python -m unittest discover -s research/runtime -p 'test_*.py'
python -m unittest discover -s scripts -p 'test_*.py'
```

93 Rust tests pass in default debug and AVX-512 release, strict AVX-512
Clippy, 35 runtime Python and 58 checker/harness tests pass. Repository-wide
rustfmt check is not clean; avoid broad formatting churn in this increment.
The 616-row graph trace checks packed/unpacked results and every Hessian
column. Independent 80-digit mpmath oracle: 612 admitted, four correctly
rejected, zero failures at scaled error <= 1e-8. Maximum observed scaled
error 3.8523281057282215e-9 (Lambert W0 near branch point). These are fixture
results, not a global bound. No performance gain or new Stan timing claimed.

All eight previously missing priority-one labels now have a bounded V4
provider; of 167 reviewed labels, 47 bounded, 18 available, 8 composed,
69 building blocks and 25 missing dedicated. Next: certified native
truncation/rounding and active-series bounds, Owen T quadrature proof,
gamma/beta inverse enclosures, end-to-end machine refinement, broader
operator domains and remaining density/control/solver dispatches.
