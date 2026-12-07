# Round 32: guarded gamma intervals and checked native unary outputs

## Scope

Proof-first continuation of round 31. No production Rust code, runtime policy,
MIR lowering, fused normal kernel, or optimizer was changed. A new Rust example
exercises the existing executor; a separate Lean checker validates its outputs.

### Stage 1: gamma-family interval references

`GammaIntervalReference` verifies accepted value/first/second derivative
intervals for Gamma, log(abs(Gamma)), digamma and polygamma of any positive
integer order. The caller supplies an exact rational input interval, positive
series cutoff, logarithm precision, and recurrence shift. On acceptance the
soundness theorem holds for **every** real input enclosed by that interval.
The shift must put the entire interval in the positive domain and exclude zero
from every crossed factor. The product/log checks reject uncertain poles. The
positive log-Gamma enclosure uses the mean value theorem and a certified
interval digamma, not a false global monotonicity assumption. Gamma uses an
exponential enclosure and a signed product recurrence. All derivatives refer
to Mathlib's actual Gamma and actual iterated derivatives of log(abs(Gamma)).

The preceding exact-real Gamma proofs and scalar jet contract are ported to the
Lean module system and reverified, as are the rational log and binary64 field
proofs. This avoids slow legacy imports. The registry count is not a count of
independent new mathematical results. The new positive rational log point
width convergence theorem does not establish convergence of the whole Gamma
jet. Incomplete gamma/beta adaptive joint-jet convergence, inverse beta,
automatic shift selection/completeness, tolerance convergence of Gamma jets,
Lambert W derivative convergence and other earlier reference gaps remain open.
Wide input intervals cannot generally shrink to a point regardless of precision.

### Stage 2: seven unary operations

`NativeUnaryReference` defines the actual real functions, first and second
derivatives for neg, square, exp, log, reciprocal, softplus and sigmoid. It
proves exact stable positive/negative logistic tails and softplus identity;
log requires x>0 and reciprocal requires x != 0. `seeded_pullback_derivative`
proves the changing-seed product and chain rule. Independent rational reference
jets enclose the mathematical functions and derivatives.

`NativeUnaryAdmission.checkCall` checks actual binary64 input/direction/seed/
seed-direction and output bit patterns. Accepted finite output is certified to
satisfy abs(error) <= atol + rtol*abs(exact) separately for value, JVP, seeded
VJP, and differentiated seeded VJP. The latter is seed_dot*f' + seed*dx*f'';
with fixed unit seed this is the scalar HVP. The relative bound is computed from
a lower bound for the exact result magnitude, not from the untrusted reported
value. `checkGradient` separately certifies scalar value and unit-seed parameter
gradient, without requiring the native path to return curvature. Both reject
nonfinite words and invalid mathematical domains, and use conservative
reference resource policy (abs(x) <= 64, order <= 64). Those limits are not
proved hardware boundaries or a complete bound on checker running time.

The example `unary_certificate_trace` prepares scalar unary models with a
synthetic unit input and a single active parameter. It executes V2, V3 ordered
scalar workspace, and V3 dedicated parameter-gradient paths. All reports use
`to_bits`, not decimal approximations. The Lean checker takes these actual
bits as inputs. It does NOT prove that every possible Rust execution produces
an accepted trace, that traces are faithfully captured in all contexts, that
LLVM or libm implement IEEE correctly, or that unobserved values, exceptional
cases, arbitrary vector lanes, FFI and scheduling are correct. Tests are
runtime evaluations of a kernel-proved sound checker, not kernel proofs of
every observed result. A universal source refinement proof and machine error
propagation remain separate obligations.

## Validation performed

- Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Six new modules compiled with warningAsError; rebuilt from deleted new-module
  artifacts, using previously compiled pinned dependency modules.
- 112 declaration axiom queries passed (allowlist propext, Classical.choice,
  Quot.sound); 260 registered cases, 1852 statements. No new sorry placeholders.
- 45 independent high-precision gamma sample jets (three sample points per
  interval, three intervals, five functions), seven guard checks. Reference
  values generated with mpmath at 70 digits, rounded to 50 significant digits;
  these are enclosure smoke tests, not proofs of high-precision sample accuracy.
- Rust 1.100.1 release build and 28 tests passed; all 33 Python runtime tests
  passed (native binding enabled); all seven registry harness tests passed.
- 192 actual native trace rows passed: 64 per execution path, 128 full
  four-component calls and 64 two-component first-order calls. 640 component
  error checks, with atol=1e-30 and rtol=1e-12; order 28, fixed nonzero seed,
  direction and seed derivative in full calls. These tolerance choices are
  test settings, not a production rounding guarantee.
- 14 additional checker positive, corruption, domain, nonfinite and resource
  checks passed. The Rust example separately asserts invalid domains and
  nonfinite input rejection, and the difference in derivative domains at
  log(1e-200) (first-order finite, full HVP rejects overflowing curvature).
- The complete historical proof suite was not rerun. Legacy-import dependency
  build hit the resource/time limit; new module-mode proofs avoid that path.
  rustfmt was not available; the new example is manually formatted. No Stan
  benchmark was run because native execution semantics were not changed.

## Reproduction

Build the declared research dependencies in `cases.json` with the pinned
Mathlib environment, using the repository research runner or an equivalent
strict Lean build. To reproduce using shared local module artifacts, set
`LEAN_PATH` to include the artifact directory and the Mathlib package build
paths. For example, from the repository root with the pinned Lean and Cargo
on PATH and `LEAN_PATH` already configured:

```sh
# In a fresh output directory included in LEAN_PATH, in dependency order:
mkdir -p /tmp/axiomad-round32-build
export LEAN_PATH="/tmp/axiomad-round32-build:$LEAN_PATH"
for m in SeriesTailCertificates RationalQuadrature AdaptivePi IntervalConvergence RationalLogBounds ScalarJetReference GammaCalculusReference GammaIntervalReference NativeUnaryReference NativeUnaryAdmission; do
  lean -DwarningAsError=true -j 1 --root=research/mathlib/cases \
    -o "/tmp/axiomad-round32-build/$m.olean" "research/mathlib/cases/$m.lean" || exit 1
done
lean -DwarningAsError=true -j 1 research/mathlib/round32-gamma-fixtures.lean
cargo run --manifest-path research/runtime/rust/Cargo.toml --offline --release --example unary_certificate_trace > unary-trace.csv
python scripts/check_native_unary.py unary-trace.csv
python scripts/test_mathlib_research.py
cargo test --manifest-path research/runtime/rust/Cargo.toml --offline --all-targets
cargo build --manifest-path research/runtime/rust/Cargo.toml --offline --release
python -m unittest discover -s research/runtime -p 'test_*.py'
```
