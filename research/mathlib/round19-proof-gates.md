# Round 19: special-function certificate frontier

Base: round 18 (`9ba232d3b28a2f21986bd8125fc614290ad427fa`). Proof-only increment. No changes to native kernels, compiler, or numerical execution policies.

## Checked scope

| Module | New theorems | Scope |
|---|---:|---|
| GammaDerivativeCertificates | 15 | Positive-domain log-Gamma, actual digamma recurrence and convexity bounds; trigamma as the derivative of digamma via uniform convergence; reciprocal-square truncation bounds. |
| LogGammaCertificate | 8 | Positive-domain recurrence and Euler-product remainder, rational enclosure of log-Gamma, guarded Gamma via exponentiation. |
| SignedIntervalCertificates | 5 | Four-endpoint product hull, reciprocal and quotient with zero exclusion, widening by an absolute error. |
| TrigRangeCertificates | 13 | Arctangent series on abs(x)<1; Machin pi; sine/cosine Taylor bounds, quadrant selection and reconstruction, propagation of pi uncertainty, guarded tangent. |
| OtherSpecialFunctions | 5 | Arbitrary positive logarithm base not equal to one, sinh, cosh, sign-reduced tanh. |
| GaussianTailCertificates | 10 | Shifted Gaussian integral, integrability, monotone grid bounds, exponential tail bound, rational quadrature, exact translation and normalized log-tail. |
| NormalDistributionCertificates | 11 | Reflection and normalized standard normal CDF integral, CDF/CCDF and log-tail checkers, erf/erfc (defined from the normalized Gaussian tail). |

67 new theorem statements, 177 total registered cases and 832 total theorem statements. Each new source compiled strictly using Lean 4.36.0 and pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). A separate import-based axiom audit checked every new registered theorem. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The audit found no missing or unexpected axioms. The prior 170 cases, core and runtime suites were not rerun. The new modules used previously built round-18 dependency oleans; this run did not perform the registry runner's isolated clean rebuild of each transitive dependency.

## Numerical guarantees and limitations

- Gamma certificates use O(n) summation or product construction and log-Gamma argument shift is linear in its integer part. These are sound reference enclosures, not fast native algorithms. Positive arguments only; negative Gamma and its poles need separate real-domain semantics and reflection certificates. Gamma exponentiation may reject overflow. Efficient Stirling/asymptotic expansions and higher polygamma families remain open.
- The trig reducer checks the selected residual domain. It propagates the actual pi enclosure error, including for large indices. It does not prove a fixed precision is sufficient for all inputs. Arctangent is certified only for abs(x)<1; full inverse trigonometric argument reduction and inverse hyperbolic functions remain open. Tangent rejects intervals that may contain a pole.
- For b>0 and a>=0, the Gaussian log-tail is evaluated as `-b*a^2 + log J(2*b*a,b) - log(pi/b)/2`, where `J(c,d)=integral_0^infty exp(-c*t-d*t^2) dt`. Monotone grid sums on a chosen mesh plus an analytic exponential tail upper bound certify J. This avoids exponentiating the large negative prefactor before taking its log. It can reject if the lower endpoint is nonpositive or an intermediate enclosure fails. Refining the mesh improves quadrature but may be slow. The error-function certificate uses a complement, so near-zero erf accuracy may require refinement; no cancellation-free relative-error claim near zero. No inverse normal CDF or incomplete Gamma/Beta certificate is supplied here. No separate native derivative numerical guarantees beyond the existing general enclosure tools and the new gamma derivative correspondence.
- All newly implemented checkers return rational bounds or reject, with conditional soundness theorems. They do not prove universally tight tolerances, IEEE correct rounding, production Rust correspondence, all special-function domain cases, or runtime performance. The prior round's generic acceptance checker can be composed with their soundness theorems.

## Validation

The fixture file `round19-fixtures.lean` exercises 25 rational checks, with decimal reference values and explicit absolute tolerances (not ULP tests). It includes invalid-domain rejection, trig at 1e20, saturation of tanh, and a normal log-CDF at -40, where the actual probability is below the positive binary64 range. All 25 passed. The 7 research registry tests passed. To reproduce the theorem audits using the normal runner, build the existing core library, then run `python scripts/run_mathlib_research.py --mathlib /path/to/mathlib4 --output /path/to/results --case-filter round19 --timeout 240` under the pinned Lean toolchain. The fixture file can be run with `lean -DwarningAsError=true research/mathlib/round19-fixtures.lean` after compiling the imported research modules in dependency order and adding their olean directory and Mathlib dependencies to LEAN_PATH.

Next numerical proof gates: full inverse-trig reductions; remaining power and inverse domains; inverse normal CDF and regularized incomplete gamma/beta families as needed by the supported IR; correct rounding/IEEE exceptions and end-to-end AD error propagation. Runtime execution correspondence is still a separate gate.
