# Round 22: incomplete distribution shape calculus and Stan gap audit

Base: round 21 (`b37fc80`). Proof-only increment; no execution changes.

## Checked scope

| Module | Theorems | Scope |
|---|---:|---|
| ShapeMomentCalculus | 7 | Actual differentiation under finite power/log-weighted integrals, with integrable domination on a parameter neighborhood. |
| NormalizedShapeMoments | 3 | Positive Gamma derivative through log-Gamma score; generic normalized first/second derivatives. |
| IncompleteGammaShape | 12 | Shape gradient and curvature of actual regularized gamma P/Q and both shape-threshold mixed derivative orders. |
| IncompleteBetaShape | 27 | Both shape gradients, all shape Hessian and mixed shape-threshold entries, in both differentiation orders. |
| LogPowerMass | 9 | Analytic log-weighted masses of orders 0,1,2, rational enclosures, fixed-sign weighted integration (including negative weights). |
| ShapeNumericalCertificates | 5 | Rational reference enclosures for normalized moments of lower gamma and beta functions. |
| ShapeJetCertificates | 6 | All six value/gradient/Hessian entries of gamma P, and all ten entries of beta I, independently enclosed on the smooth interior. |
| LogProbabilityJets | 8 | Generic log-score and log-Hessian coordinate transformation, and four direct log probability value enclosures. |

77 new theorem statements, 197 total registered research cases, 1,001 total registered statements. All 8 modules compiled with Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, strict warnings. All 77 declarations passed axiom audits (permitted: propext, Classical.choice, Quot.sound). A fresh output directory for the eight modules was compiled again with historical dependency oleans; all 46 fixtures and all 77 axiom checks passed again. The seven registry unit tests also passed. The full historical 189-case suite, independent rebuilds of all historical dependencies, and unchanged Rust/Python runtime suites were not rerun.

## Mathematical and numerical scope

For lower gamma P, define M_k = integral(0,x,t^(a-1) exp(-t) log(t)^k)/Gamma(a). Then P=M_0, P_a=M_1-psi(a) M_0, P_aa=M_2-2 psi(a) M_1+(psi(a)^2-trigamma(a))M_0. Both mixed partials P_ax=P_xa=f(a,x)(log x-psi(a)). Q=1-P has the negative derivatives. For beta I, use M_ij with log(t)^i log(1-t)^j and Beta normalization. For s_a=psi(a)-psi(a+b), s_b=psi(b)-psi(a+b), I_ab=M_11-s_a M_01-s_b M_10+(s_a s_b+trigamma(a+b)) M_00. Analogous exact formulas hold for the same-shape and shape-threshold partials. Threshold second derivatives use round 21. These are actual scalar partial derivatives, not a separately established joint Frechet/HVP executor theorem. Beta shape proofs use x<1 (x=0 permitted for shape, excluded for threshold), and the numerical jets require x>0 for gamma and 0<x<1 for beta. Endpoints and IEEE policies remain separate.

The log-weighted mass proof integrates t^(a-1) log(t)^k exactly via differentiation of the power mass, with a special x=0 branch. The first log moment can change sign at 1; gamma integrates on the two sides separately. Beta thresholds below 1 make the right multiplier continuous. All enclosures are exact rational interval calculations with signed products and checked division. The derivative fixtures compare against independent 60-decimal-place mpmath evaluations for two gamma and two beta examples, including shape 1/2. They check containment inside deliberately coarse tolerances, not correct rounding, totality, performance or uniform error at every input. Some bounds are broad. Upper gamma value/log-value uses the existing direct tail integral with a checked finite cutoff; the upper gamma derivative formulas are mathematically verified via the complement, but direct upper gamma log-moment derivative enclosures are not implemented. Generic log derivative and Hessian certificates accept probability and derivative intervals and reject a nonpositive denominator enclosure; a complete typed log-tail jet and every rate/location/scale transformation have not been integrated. Beta complementary derivative enclosures can be derived by the proved reflected value identity and swapping shape/threshold derivatives; a dedicated complete numerical reflected jet is not added here.

## Stan comparison (pinned source, not a claim about latest Stan)

Source: CmdStan 2.40.0 source archive from the existing offline bundle. Archive SHA256 `26d21c9737b35728e926f9b7a5d7362b38dc23e2e7d5e166c890e1fa74dac90c`.

- `stan/math/rev/fun/gamma_p.hpp` calls `grad_reg_lower_inc_gamma` for shape adjoints; `gamma_q.hpp` calls `grad_reg_inc_gamma` with Gamma and digamma. `prim/fun/grad_reg_inc_gamma.hpp` has series, precision and max-step/convergence guards. Our normalized moment formulas verify the mathematical target and provide independent reference enclosures; they do not prove Stan's series implementation or give a faster native implementation.
- `stan/math/rev/fun/inc_beta.hpp` and `fwd/fun/inc_beta.hpp` use `grad_reg_inc_beta` with digamma normalizer scores and the threshold density. `prim/fun/grad_reg_inc_beta.hpp` uses the same normalization structure, `(dBda - B_x*(psi(a)-psi(a+b)))/B(a,b)` and the corresponding b formula. This round establishes actual derivatives and independent numerical references for those mathematical targets; no proof of the C++ implementation is claimed.
- `prim/prob/gamma_lcdf.hpp` includes the inverse-scale transform and `beta_lcdf.hpp` caches digamma only when the shapes are autodiffable. `student_t_lccdf.hpp` uses incomplete beta and its shape derivatives for degrees of freedom. These are priority production lowerings, not yet supported by AxiomAD's MIR expression dispatcher.
- `prim/prob/normal_sufficient_lpdf.hpp` explicitly supports sufficient statistics; existing AxiomAD normal centered-moment/QR research is related but the exact Stan overload semantics and compiler recognition still need review.

Reproduce the inventory with `python scripts/audit_stan_math.py cmdstan-2.40.0.tar.gz --output results`. The source tarball contains 365 `prim/fun` headers and 249 `prim/prob` headers ending in lpdf/lpmf/cdf/lcdf/lccdf/rng (including 64 RNG headers). Exact registry-name matches are 79 and 39 respectively. The 101 observed MIR corpus operations all have at least one registered research association, but only 18 have an explicit expression-dispatch name. This is a syntactic audit, not a claim that the other 83 are impossible to lower or that those 18 support all overloads. Header names include internal helpers and aliases; a missing exact registry name does not prove a missing mathematical identity, and an existing association does not establish verification. Stan's forward/reverse header presence is not an exhaustive indication of derivative availability because templated prim implementations also propagate derivatives. Do not equate these counts to public API parity. The generated full inventory and corpus ledger are provided as CSVs in the validation archive.

## Remaining proof and implementation gates, in priority order

| Gate | Next concrete work | Status |
|---|---|---|
| Numerical probability jets | Direct upper gamma shape log moments, reflected beta jet, complete log-CDF parameter/scale maps, derivative interval acceptance over difficult tails, joint smoothness/HVP correspondence | Partial, round 22 materially advances |
| Corpus operation semantics | Explicitly audit the remaining 83 corpus dispatch names; control-flow, gather/indexing, reductions, transforms, scalar/vector/matrix overloads and domain guards. Implement verified lowerings before adding unrelated exotic functions. | Open |
| Common likelihoods/GLMs | Bernoulli/binomial/categorical, Poisson/negative binomial, gamma/beta/Student-t, Dirichlet, normal sufficient statistics and GLMs, truncation/log-mixture; exact Stan proportional/Jacobian/validation and autodiff-activity semantics | Partial mathematical research; production gaps |
| Additional Stan probability functions | Review the full source inventory, including ordered logistic/probit, Wishart, inverse Wishart, multivariate Student-t, beta-binomial, von Mises, Wiener, and CDF families. Distinguish aliases and reducible compositions from new primitives. | Open or partial; not inferred from name counts |
| Special functions | Bessel and modified Bessel, Owen T, Lambert W, hypergeometric functions, inverse beta/erfc, stable log differences and log-beta, higher polygamma; review branches, derivatives, approximation and tail proofs. | Open/partial per operation |
| Remaining elementary domains | atan2 differentiability at vertical axes and branch cut rejection, exact power activity and integer exponent derivatives, inverse search totality and derivative enclosures. | Partial |
| Numerical linear algebra | Cholesky, triangular/SPD/LDLT solves, log determinant, repeated eigenvalues, matrix exponential, covariance kernels, sparse/Kronecker kernels and complex/FFT where needed; certified factorization and numerical conditioning. | Partial research, native refinement open |
| ODE/implicit functions | Solver convergence and stability, sensitivities/adjoints, error certificates, adaptive algorithm and event semantics. | Partial research |
| Production correspondence | Complete portable parser/serializer, typed lowering and guarded rewrites, actual native Rust value/JVP/VJP/HVP trace refinement. | Open |
| IEEE and error propagation | Correct rounding including tie-to-even, subnormals, signed zeros, nonfinite results, precise thresholds; error propagation through complete primal and adjoint computations. | Open/partial |
| Parallel and sampling | Race freedom, reductions, reproducibility and CPU/GPU refinement; measured ESS/time and PosteriorDB validation; RNG and sampler contracts separately from differentiable density. | Open |

No item should be marked fully verified until its actual supported domain, value, derivative, HVP, numerical policy, and implementation correspondence have been reviewed. The inventory is a starting point for that ledger, not the completed per-overload audit. This round does not solve all of Stan parity; it closes the concrete shape/mixed partials and lower probability numerical-reference obligations described above. No native optimization is activated.

## Reproduction

Use `python scripts/run_mathlib_research.py --mathlib /path/to/mathlib4 --output /path/to/results --case-filter round22 --timeout 240` under the pinned toolchain for the isolated harness (not executed this round). Alternatively compile the eight modules in registry order with `lean -DwarningAsError=true -o <module>.olean research/mathlib/cases/<module>.lean` with historical dependency oleans on LEAN_PATH, then import those eight and issue `#print axioms` for all registered names. Execute `lean -DwarningAsError=true research/mathlib/round22-fixtures.lean`. The validation archive contains independent expected fixture values, source inventory, summary, logs and registry audit.
