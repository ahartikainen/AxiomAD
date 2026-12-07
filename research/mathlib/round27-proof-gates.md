# Round 27 — adaptive precision, inversion and Lambert W

Base: round 26 (1,283 registered statements in 222 research cases). This proof-only increment registers 108 theorem statements in eight modules, bringing the totals to 1,391 statements and 230 research cases. The new modules compiled with `-DwarningAsError=true` using the pinned Lean/Mathlib toolchain, with previously compiled dependencies reused. All 108 registered statements passed the axiom audit (only propext, Classical.choice and Quot.sound are permitted). No runtime/compiler execution policy was changed.

| Module | Statements | Master backlog |
|---|---:|---|
| AdaptiveCertificates | 14 | B05/B06/B11 |
| ConvergentExponential | 15 | B11/G04 |
| FixedIntegerPowerJets | 14 | B08/B09 |
| CertifiedInverseSearch | 15 | B05/B06/B11 |
| InverseBrackets | 13 | B05/B06/B11 |
| LambertWReference | 20 | C02 |
| LambertWCertificates | 10 | B05/B11/C02 |
| GammaIntervalJets | 7 | B09/C05 |

## Reference-level gates established

- **B05/B06/B11:** `seek` is sound, persistent and complete relative to a finite successful candidate. Rational log (x>0) and sqrt (x>=0) accept eventually for any positive rational absolute-width tolerance. `expScaled` encloses exp at every finite rational argument and both endpoints converge; scaling exact rational Taylor bounds allows evaluation outside binary64 range. `expAdaptive` eventually accepts every positive rational tolerance. Each accepted midpoint has absolute error at most half the requested width. These are existence of a sufficient finite budget, not bounds on actual cost, unbounded computable termination without a resource limit, or proof of a floating-point library.
- **B05/B06:** `CertifiedInverseSearch` uses two distinct interior rational probes. Sound decisions shrink the interval by at least one third, even if one probe is the exact root and yields no decision. Convergence requires a sound comparator that eventually decides every off-root rational point. `InverseBrackets` searches bracket indices and comparison budgets fairly and preserves the first admitted bracket. `inverseAuto` eventually accepts for a covering grid, such a comparator and positive width tolerance. The symmetric grid covers every real root; outside-domain inputs require an appropriate comparison policy. The concrete comparator for normal quantiles/inverse beta is still unproved to converge.
- **B08/B09:** Fixed integer powers admit first and second derivatives at zero for every nonnegative integer exponent, including polynomial conventions x^0=1 and derivative special cases 0 and 1. Negative integer powers require nonzero inputs. The interval checker accepts intervals crossing zero for nonnegative powers and rejects singular negative powers. Bounds are sound but need not be tight (e.g. even powers of a sign-changing interval). Active real-exponent boundary semantics, 0^0 policy compatibility and IEEE exceptions remain separate gates.
- **C02/B05/B11:** The real Lambert W branches are defined via w*exp(w) and its strictly monotone restrictions. Existence and uniqueness include the branch endpoint; the differentiable reference and executable checker use the smooth interior: p> -exp(-1) for the principal branch, with p<0 additionally for the lower branch. The singular endpoint value is identified mathematically. Each smooth branch has a convergent numerical comparator, sound automatic bracket discovery, eventual value acceptance, and first/second derivative contracts. Accepted derivative enclosures correspond to actual jets; the reciprocal guard rejects brackets touching w=-1. Eventual acceptance of an arbitrary derivative tolerance (as opposed to the value tolerance), complex branches, efficient approximation, floating-point correspondence and API exposure are not established.
- **B09/C05:** Positive-domain reciprocal power sums are antitone; digamma is monotone. `GammaIntervalJets` encloses the actual digamma or any positive-order polygamma jet over a positive argument interval using independently certified endpoint values. Interval Gamma and lgamma themselves, nonpole negative interval arguments, adaptive tightness and production approximations remain open; the point-input results of round 25 remain available.

## Remaining work (not a completed master backlog)

- B01-B04: full-domain and exceptional semantics, adaptive acceptance of distribution jets, efficient direct log tails, production correspondence. Round 26 already established interior joint gradients/Hessians and guarded certificates.
- B05-B06/B11: prove concrete normal quantile, inverse beta and erfc comparison convergence; extend adaptive termination and error tolerances to other numerical jets and functions.
- B07-B09/C05: IEEE angle/power exceptions and active exponent boundaries, Gamma/lgamma and negative nonpole interval jets, tighter certificates and adaptive derivative convergence.
- B10: complete joint mixture lowering, density normalization assumptions and native reductions.
- C01/C03/C04/C06-C08: Bessel functions, Owen's T, hypergeometric functions, remaining inverse functions, elementary/complex functions. C02 still needs derivative-admission convergence and production correspondence.
- D-J: the core typed IR and graph AD executor; compiler and parser; probability kernels; matrix operations/decompositions; IEEE arithmetic; production Rust correspondence; solvers; parallel execution and sampling. No execution optimization has been introduced. The full historical 222-case audit and Rust/Python runtime suites were not rerun.

## Validation

All eight new modules compiled in the round-27 output directory; the preceding dependency caches were reused. All 108 axiom queries and the seven registry unit tests passed. The executable fixture file has 59 checks and passed strictly: adaptive log/sqrt/exp values, large-magnitude exp, rejection, an exact-root comparison, automatic bracket search, fixed integer power jets including zero, Lambert W automatic values and derivative checks, positive digamma/polygamma interval containment and domain rejection. Independent point references are generated with mpmath at 75 decimal digits and rounded to 30 decimal places; the interval fixtures check containment of rounded references, not tightness. An initial fixture compile failed due to test-helper parentheses and was corrected before the successful run. No theorem admissions were weakened. The search budgets/tolerances in the fixtures are illustrative, not performance or correct-rounding guarantees. Some Lambert W derivative fixtures supply a narrow independent root bracket; one exercises the complete automatic value-to-jet path. All explicit assumptions and conditional guards remain in the statements.
