# Portable research runtimes

## Round 11: structured V3

The new Rust `structured::Prepared` API and `axiomad-structured` binary retain
vector and matrix operators. The V2 section below describes the legacy scalar
reference/runtime; it remains available. See [V3 specification](../../docs/structured-ir.md),
[verification](../../VERIFICATION.md) and [benchmarks](../../BENCHMARKS.md).
Run the structured tests and benchmark after the commands below:

```sh
python3 research/runtime/check_structured.py research/runtime/rust/target/release/axiomad-structured
cargo run --locked --offline --release --example structured_bench --manifest-path research/runtime/rust/Cargo.toml
```

## Round 10: scalar V2

Round 10 extends the existing unified compiler in `../mathlib/`. This directory
is an **experimental, independent scalar lowering** of its portable program
representation. It is not a formally verified refinement of the Lean compiler.
The core dependency-free AxiomAD library is unchanged.

## Layers and guarantees

- Lean: typed matrix/vector programs, five nonlinear unary primitives, checked
  domains, exact-key common-subexpression elimination, forward jets, reverse
  sweep, mixed-mode reverse differentiation, guard-aware scheduling and replay.
  The formal results are in the registered `Compiler*.lean` cases.
- Python: reusable scalar DAG, exact rational constant folding and ordered CSE,
  rational/float/interval backends, full tape or block replay. Standard-library
  tests compare actual evaluation with independent analytic formulas and an
  exact rational fixture shared with Lean. No model-specific native compilation.
- Rust: experimental independent f64 scalar graph, full tape, finite-value and
  shape checks. No external dependencies. The `Prepared` API prepares once and
  accepts many parameter, input and direction vectors. It does not yet retain
  structured matrix operators, use the Python block replay policy, or implement
  the certificate evaluator. Native builds and differential checks have since been run locally; V2 remains
  the scalar compatibility path.
- Numerical policy: the Lean interval theorems use mathematical endpoints. The
  Python checker uses exact rational endpoints and bounded directed Decimal
  input conversion plus widened correctly rounded Decimal exp/ln endpoints.
  Its guarantee is conditional on that endpoint contract and correct Python
  implementation; it is not IEEE 754 verification. `certify` reports errors for
  every output, JVP, parameter pullback, input pullback and differentiated
  pullback, for a fixed seed and input. It can reject candidates. Do not treat
  successful tests as a verified machine-code refinement.

## Wire format

UTF-8 text, canonical single ASCII space separators and decimal integers, empty
lines ignored. Line endings are LF. For example:

```text
AXIOMAD 2
inputs 1 2 2
mat 0 2 2 p:0 d:0 d:0 p:1
unary 0 square
unary 1 square
add 0 1
sum 0
output 0
```

The header is `inputs <fixed-data count> <parameter count> <shape>...`. Input
shapes are listed in most-recent-first order. All references are register depths
(`0` is most recent). Each instruction creates one register. The output must be
last. A program is evaluated with fixed data supplied at preparation and active
parameter/input values supplied on each run.

| Instruction | Meaning |
|---|---|
| `mat r m n c...` | Matrix-vector product with source register r, row-major m*n coefficients |
| `unary r op` | Elementwise neg, square, exp, log, inv |
| `sum r` | Reduce to one component, empty sum is zero |
| `add r s` | Add equally shaped vectors |
| `copy r` | Reuse a vector |
| `output r` | Return the selected register |

Matrix coefficients are comma-separated postfix expressions. Tokens are
`l:<signed numerator>:<positive denominator>`, `d:<index>` for fixed data,
`p:<index>` for active parameters, `+`, `*`, `~` (negate). Addresses and shapes
are checked. The reference runtimes enforce size and coefficient-token limits;
policies for malformed or noncanonical inputs can differ across implementations.
This is not a resource-safe sandbox for untrusted input. No full parsing
roundtrip or cross-runtime equivalence theorem is claimed.

## Python reuse

```python
from axiomad_v2 import prepare, certify
from pathlib import Path

plan = prepare(Path('fixtures/mixed.axd').read_text(), data=[1])
result = plan.run([2, 3], [[1, 2]], direction=[1, 1])
assert result.value == (130,)
assert result.gradient == (16, 56)
assert result.hvp == (4, 16)

# Exact algebraic tests (exp and log intentionally unsupported):
exact = plan.run([2, 3], [[1, 2]], [1, 1], backend='rational')
replayed = plan.run([2, 3], [[1, 2]], [1, 1], checkpoint=3)
assert result.hvp == replayed.hvp
approx, errors, accepted = certify(plan, [2, 3], [[1, 2]], [1, 1])
```

For nonscalar outputs provide a cotangent seed. An input direction and a seed
direction are also supported. With fixed inputs, scalar output and constant
seed 1, the differentiated parameter pullback is the Hessian-vector product.
Reprepare when fixed data changes. The interval backend has deliberately bounded
transcendental certification ranges; outside them it rejects certification.
Logical tape statistics count retained primal/adjoint dual slots, not allocation
bytes, and exclude other state. Block replay may increase storage on graphs
with wide live frontiers. Default execution uses the full tape.

## Stan study (not a general Stan translator)

`stan_subset.translate(source_bytes, data)` matches exact SHA-256 allowlisted
sources from PosteriorDB revision `299b77cfbf813ba581620622b2826592512b5d98`.
The sources were checked with stanc3 v2.40.0. There are three model-specific
lowerings: centered eight schools, noncentered eight schools, and `blr`. The
models are manually lowered into this IR; unknown source hashes are rejected.
No general Stan syntax, MIR, overload, transformation or sampling semantics
are implemented. Positive scalar scales use an exponential unconstraining
transform and the log-Jacobian is included. Log targets omit parameter-independent
additive constants. BLR currently supports at most 48 predictors, with further
wire resource limits. `lower_named` is an explicit construction interface for
those model families and does not check a source file. Do not use these as
production sampling models without independent validation.

No third-party Stan source is vendored. Source hashes are in `stan_subset.py`.
The included tests use an illustrative eight-school dataset and deterministic
synthetic regression data, not posterior samples. The actual source-specific
lowerings were separately tested against independent PyTorch eager AD, including
HVPs, on 20 moderate random evaluations per model.

## Reproduction

Run from the repository root:

```sh
python3 -m unittest discover -s research/runtime -v
cargo test --locked --offline --manifest-path research/runtime/rust/Cargo.toml
cargo build --locked --offline --release --bins --manifest-path research/runtime/rust/Cargo.toml
python3 research/runtime/check_native.py research/runtime/rust/target/release/axiomad-v2
```

The independent optional PyTorch comparison and benchmark require the three
original source files named `eight_schools_centered.stan`,
`eight_schools_noncentered.stan`, `blr.stan` and an installed PyTorch:

```sh
python3 research/runtime/validate_stan.py /path/to/stan_sources --output report.json
```

The benchmark reports preparation separately from repeated execution and uses
one Torch thread. This is diagnostic performance, not a competitive Stan,
Rust or sampler benchmark. The Rust CI records compiler versions and uses the
runner's installed stable toolchain (minimum supported manifest version 1.85);
it does not pin an exact Rust release yet.
