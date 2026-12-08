# Portable research runtimes

## Round 12: structured execution extensions

Compact `band`, `tri`, `block` and `batchmat` operators, reusable full-tape
workspaces, forward liveness, checkpoint replay and runtime-selected AVX2
forward lanes are available. See [the V3 specification](../../docs/structured-ir.md).
`AdaptivePrepared` is explicit opt-in and only checks calibration samples.
`native_certificate.certified_run` separately verifies all six actual native
result vectors against the bounded independent interval oracle, with ordered
fallback or rejection. It assumes valid reference enclosures.

```sh
python3 research/runtime/check_next_native.py research/runtime/rust/target/release/axiomad-structured
cargo run --locked --offline --release --example structured_next_bench --manifest-path research/runtime/rust/Cargo.toml
```

### Initial generic MIR importer

Use trusted stanc3 v2.40.0 lowered MIR, not optimized MIR or arbitrary text:

```sh
stanc --O0 --debug-mir model.stan > model.mir
python3 research/runtime/stan_mir.py model.mir data.json model.axd
```

This emits V3 and `model.json` with fixed binary64 data, unconstrained
parameter names in Stan declaration order, constant input `[1.0]` and input
direction `[0.0]`. The lower-bound transform includes the log-Jacobian. The
log target is up to additive parameter-independent constants. The output is
not a normalized density. Pass the fixed data and parameters to the existing
structured CLI or Prepared API. Reprepare when fixed data changes.

Supported: scalar integer data (dimensions or real promotion), scalar/vector/
row-vector/real-array values, fixed matrices, simple declarations and whole
assignments, direct normal/Cauchy target contributions, matrix-vector products,
selected elementwise arithmetic and reductions. Lower-bound and identity
parameter transforms only. No zero-sized model variables, arbitrary integer
arithmetic, indexing, user functions, loops, conditionals, transformed data,
constrained transformed parameters, or other distributions. Generated
quantities are ignored, as the importer targets only log probability.
Unsupported MIR is rejected. This is not a hardened untrusted-input parser.
Four real MIR fixtures (three PosteriorDB, one synthetic) are regression-tested;
no executing Stan-runtime comparison or full frontend proof is claimed.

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

## Round 10 Stan study (legacy source-specific translator)

`stan_subset.translate(source_bytes, data)` matches exact SHA-256 allowlisted
sources from PosteriorDB revision `299b77cfbf813ba581620622b2826592512b5d98`.
The sources were checked with stanc3 v2.40.0. There are three model-specific
lowerings: centered eight schools, noncentered eight schools, and `blr`. The
models are manually lowered into this IR; unknown source hashes are rejected.
This older translator does not implement general Stan syntax, MIR, overloads,
transformation or sampling semantics. Positive scalar scales use an exponential unconstraining
transform and the log-Jacobian is included. Log targets omit parameter-independent
additive constants. BLR currently supports at most 48 predictors, with further
wire resource limits. `lower_named` is an explicit construction interface for
those model families and does not check a source file. Do not use these as
production sampling models without independent validation.

No third-party Stan source is vendored; round 12 adds captured MIR fixtures.
Source hashes are in `stan_subset.py`.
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

## Round 13 native binding and optional Stan comparison

Build the shared library and binaries before running Python tests, so binding
checks are not skipped:

```sh
cargo build --locked --offline --release --lib --bins --manifest-path research/runtime/rust/Cargo.toml
python3 -m unittest discover -s research/runtime -v
python3 research/runtime/check_round13.py research/runtime/rust/target/release/axiomad-structured
```

`native.PreparedNative(text, data)` owns a reusable native plan. Use it as a
context manager, with `run(params, inputs, direction=...)` or for a scalar
log-density `log_density_gradient(params, inputs=(1.,))`. `hessian_vector`
returns the parameter HVP. All these currently compute the full six outputs.
Set `AXIOMAD_NATIVE_LIBRARY` for a non-default shared library path. This is a
research interface, not an installed Python package or a verified FFI.

An optional actual Stan comparison requires BridgeStan, NumPy and a matching
stanc3 v2.40.0. Compile the release shared library first:

```sh
python3 research/runtime/compare_bridgestan.py model.stan data.json --stanc /path/to/stanc --output report.json
```

The harness checks unconstrained parameter names/order, one fixed additive
log-density offset, gradients and HVPs before timing. It is not executed in
regular offline CI and has not yet been validated against installed Stan.

### Stan target modes and gradient-only evaluation

```python
from stan_mir import lower_mir
from native import PreparedNative

model = lower_mir(mir_text, fixed_data, target_mode="prepared-full")
with PreparedNative(model.text, model.data) as runtime:
    value, gradient = runtime.log_density_gradient(theta)  # fixed [1.] input
    full = runtime.run(theta, [1.], direction=v)  # all six vectors
```

Modes: `full` (default), `proportional`, `prepared-full`, `legacy`. Full and
prepared-full retain the supported normalizing constants; proportional follows
Stan 2.40's sampling-call masks. Prepared-full is opt-in binary64 staging, not
a certified or bitwise rewrite. Inputs of the MIR-lowered program must be
exactly `[1.]`; reprepare after any fixed-data change. Domain and shape
limitations from the MIR importer still apply. The generic portable executor
accepts arbitrary input vectors, but those are not Stan target evaluations.

`bench_stan_phases.py` compares actual compiled BridgeStan models using its C
ABI and an AxiomAD release cdylib; no `dllist` or BridgeStan Python package is
required, but NumPy is needed. Example:

```sh
python research/runtime/bench_stan_phases.py --stanc /path/to/stanc \
  --models /path/to/compiled-models --names blr --output result.json
```

The directory must contain `blr.stan`, `blr.json`, `blr_model.so`; compile
BridgeStan with `BRIDGESTAN_AD_HESSIAN=true`. Use separate directories for
Stan compiler levels. AxiomAD imports O0 MIR while the Stan native library
may be built at O0, O1, or Oexperimental. Compare values without offsets before
reporting timings. Phase timers measure full-six execution only; prepacked ABI
measurements exclude Python input packing/result construction but include the
ctypes call. `compare_bridgestan.py` also accepts target/optimization flags.

### Experimental typed scalar V4

The independent `axiomad_v2::v4` Rust API is a reference prototype for
planned typed static execution. `Plan::prepare` admits scalar SSA
instructions; `Plan::workspace` creates reusable, plan-bound buffers;
`Workspace::gradient` returns a real value and active-real-input gradient.
There is no V4 wire/Python importer yet. It does not replace V3's
vector-register kernels. See [round 47 contracts and benchmark](../verification/round47-v4.md).

## Round 48: bulk V4 experimental API

`axiomad_v2::v4_bulk` admits shaped real SSA registers, bulk vector and
fixed-matrix operations, and explicitly selected fixed unit-scale normal
regression. It has reusable flat block primal and adjoint arenas. Existing
V3 and scalar V4 APIs remain unchanged. See [round 48 proof and benchmark
contracts](../verification/round48-v4-bulk.md). The `v4_bench` example
now includes bulk and fused timings; CSV columns are appended to preserve
previous column names. No portable wire format, HVP API or Python binding
is available for this prototype.
