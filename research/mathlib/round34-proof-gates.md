# Round 34 proof contracts and limitations

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Rust 1.100.1. No production execution code or optimization policies changed.

## New checked modules

- `NativeTapeReference` (10 registered theorems): compositional exact value,
  tangent and mixed derivatives; scalar SSA evaluation soundness; validated
  raw indices; sound individual/complete trace admission. The complete trace
  contract requires exactly one record per slot in ascending order, including
  inputs. The checker uses rational interval enclosures, not native results to
  propagate intermediate values. The `Tape` type enforces strictly earlier
  dependencies; wire instructions are scalarized reference instructions, not
  the production V3 grammar. Arbitrary native lowering, semantics of the real
  parser, and exact Rust workspace behavior remain outside this theorem.
- `RationalRootPowers` (19): exact nonnegative rational nth-root bisection;
  rational power enclosures including zero endpoints; signed powers only with
  certified strictly positive bases; convergence of the actual returned bounds.
- `BetaAdaptiveReference` (18): integral-defined CDF for positive rational
  shapes. Substitution t=x*s^(1/a) cancels the integrable singular power at zero.
  Normalization splits at 1/2 and reflects the second half, so both endpoints
  are handled. Full-cell rational quadrature gives sound convergent bounds.
  Exact endpoints, guarded CDF evaluator, sound comparator deciding away from
  the unique interior root, verified finite-budget inverse search and eventual
  acceptance at every positive rational tolerance.
- `BetaInverseJets` (14): probability derivatives for fixed positive rational
  a,b and interior rational p. Guard positive lower bounds before inverting
  the density, normalizer or endpoint distances. With q the quantile, the
  first derivative is 1/pdf(q) and the second is -score(q)/pdf(q)^2. Returned
  value/first/second intervals enclose the mathematical derivatives. Fair
  enumeration of comparator budgets and refinement/jet accuracy proves that
  some finite budget accepts all three requested interval widths. A finite
  call may safely reject. This does not establish a practical complexity
  bound, active shape derivatives, floating point semantics, or native code
  correspondence. Adaptive incomplete gamma/beta joint-jet convergence is
  still open; CDF value convergence is not joint-jet convergence.

## Validation and reproduction

Build the four registered modules in order with the listed dependencies
and `lean -DwarningAsError=true`, or use the existing registry runner. The
new fixtures are `research/mathlib/round34-beta-fixtures.lean`. Their 12
positive checks (7 CDF incl. endpoints, 3 known jets, 2 inverse searches)
and 7 domain rejection checks pass, using modest budgets/tolerances.

After building `NativeTapeReference`, run:

```sh
cd research/runtime/rust
cargo run --offline --release --example tape_certificate_trace > /tmp/tape-trace.csv
cd ../../..
python scripts/check_tape_trace.py /tmp/tape-trace.csv
```

The Rust example separately evaluates the three V3 prefixes representing
x, x*x and x*x+x for three input/tangent/seed tuples. There are nine records
and 36 exact binary64 numerical component checks (zero absolute/relative
tolerance), not an instrumented in-process trace of the full executor.
The script manually binds the reference tape to those specific wire prefixes;
that manual binding is not a verified general lowering. The six claim
mutations and five raw index/nonfinite-constant guard checks pass.

All 61 new declarations pass the allowed-axiom audit (propext,
Classical.choice, Quot.sound only); four new modules rebuild in an empty
output directory against the pinned dependencies. Both fixture sets pass
again on that build. The historical full proof suite was not rebuilt.
Rust and Python regressions and registry tests pass; no new native semantics
claim follows from those tests.

## External verification resources / offline acquisition

The container cannot currently resolve GitHub, so none of these additional
tools was installed or validated for compatibility in this increment.

1. Aeneas https://github.com/AeneasVerif/aeneas and Charon
   https://github.com/AeneasVerif/charon: request matched release/commit
   archives, compiler/toolchain pin, Lean backend, exact dependencies/cache
   and Linux executables where available. Pilot the safe scalar core and
   typed index handling before FFI/SIMD or math-library calls. Translation
   limitations must be recorded; generated definitions are not themselves a
   proof of compiled-machine accuracy.
2. FloatLib https://github.com/lean-dojo/FloatLib or FloatSpec
   https://github.com/Beneficial-AI-Foundation/FloatSpec: request pinned source
   and dependency/cache archive; audit Lean/Mathlib compatibility and actual
   rounding, subnormal and exception theorem scope. Do not silently upgrade
   the existing 4.36.0 proof suite or mix incompatible Mathlib versions.
3. Kani https://github.com/model-checking/kani: optional pinned Linux setup
   for separate memory/bounds/panic/overflow checks. Its modeled float and
   bounded-execution guarantees are not universal math-library accuracy.
4. FLINT https://github.com/flintlib/flint: optional independent reference
   for ball-arithmetic numerical testing, not a Lean theorem provider.

Rust standard transcendental precision is documented as unspecified; see
https://doc.rust-lang.org/std/primitive.f64.html#method.exp and the ln/ln_1p
method documentation. A universal IEEE numerical contract for the compiled
runtime cannot be obtained from the mathematical formulas plus the standard
library contract alone. A pinned verified kernel or independent acceptance
check is needed. A separate fast mode can continue to use platform kernels,
with an explicitly scoped accuracy claim rather than unqualified verification.
