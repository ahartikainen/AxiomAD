# Round 23: closure of partial reference contracts

Baseline round-22 commit `9885b0921abcd5f1d21edbd4b6f8d16ca8e8ece8`, tree `61501c23b6aa7624c5817bd07b28527073bf37bc`. Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is a proof-only increment, not a change to the production runtime, its supported operations, compiler semantics or numerical policy.

## New evidence

| Module | Registered statements | Contract |
|---|---:|---|
| CertifiedBisection | 8 | Generic finite refinement soundness and totality for a total comparator; exact rational square-root comparator, automatically constructed initial bracket and width; conditional normal quantile refinement. |
| UpperGammaMoments | 9 | Actual improper log-weighted moments, justified shape differentiation and direct tail bounds, rational enclosures for weight orders 0, 1, 2. |
| ComplementShapeJets | 8 | Direct upper-gamma and reflected beta value, scalar first and second partial enclosures on interior domains, including mixed terms and swapped coordinates. |
| FiniteJetCertificates | 9 | All four probability jets, coordinatewise log transformation, sound sum, HVP and directional contractions of enclosed entries. |
| NormalTailJets | 17 | Actual normal log-CCDF first and second derivatives; shifted-integral hazard; signed location/scale directional numerical jet along affine paths. |
| BranchDerivatives | 6 | Joint first derivative of principal atan2 off the branch cut, derivatives of both gradient coordinates along curves; joint active positive-base power derivative, second derivative along curves and fixed integer power second derivative off zero. |
| StableLogDifferenceJet | 8 | Exact stable log-difference identity, joint first derivative, derivative of gradient along curves and complete rational value/gradient/Hessian jet with domain and denominator checks. |

204 cases, 1,066 registered statements (65 new). Registered statements audited with strict warnings and permitted axioms only (propext, Classical.choice, Quot.sound); this is not a proof of an entire native implementation. Existing pinned compiled dependencies reused for new module checks. No independent clean rebuild of the entire combined registry.

## Permanent backlog update

The 72 work packages from the round-22 backlog retain their IDs. A checked subgate is not a completed package. No whole package is marked complete by this increment.

| ID | Closed subgate(s) | Still required |
|---|---|---|
| A01 | Clean shared-output historical audit: 112/197 prior cases passed, 247 prior statements audited; no failures among completed cases. | Remaining 85 cases and full core/declaration re-audit. The partial audit was intentionally stopped to bound this increment; not a clean all-registry result. |
| A02-A04 | Registry associations and explicit scopes for new reference cases. | Actual per-overload semantics, all native gates, compiler/foreign-call inventory. |
| B01 | Direct upper log-weighted moments and shape differentiation, direct upper numerical scalar jet. | Joint differentiability/smoothness, actual full Frechet Hessian/HVP correspondence, adaptive acceptance, endpoints. |
| B02 | Reflected beta numerical jet, sign and parameter swap proof. | Joint differentiability/smoothness, actual full Frechet Hessian/HVP correspondence, endpoints/extreme-shape acceptance. |
| B03 | Any log-jet coordinate pair, including mixed second terms; all four gamma/beta numerical reference jets; uncertain denominator rejection. | Joint differentiability, full distribution-specific parameter transforms, precision/relative-error coverage for tiny tails. |
| B04 | Normal log-tail score, curvature, shifted hazard and directional affine location-scale value/derivative/second-derivative enclosures; exact chain rules. | Full raw probability location/scale jet, joint Hessian correspondence and numerical coverage; IEEE and native semantics. |
| B05 | Conditional certified quantile refinement with geometric width reduction. | Automatic bracket discovery, proof of eventual decidability or alternate comparison at an exact midpoint, adaptive precision, target-tolerance termination, numerical derivative jets. |
| B06 | Automatically bracket and finitely refine sqrt on every nonnegative rational input; width formula. | Automatic brackets for other inverse functions; derivative enclosures and endpoint policies. |
| B07 | Joint first derivative of atan2 in smooth domain; gradient derivative along curves. | Numeric gradient/HVP jet; explicit runtime rejection of the negative real branch cut and origin where differentiation is requested; IEEE signed zero and nonfinite semantics. |
| B08 | Joint first derivative for positive active base/exponent; second derivative along curves; nonzero-base fixed integer exponent second derivative. | Numerical jet and domain margins; zero-boundary derivatives, active negative-base rejection, IEEE and Stan policy. |
| B09 | No additional general elementary-function jet completeness claim. | All outstanding uncertain-input numerical derivative enclosures and composition contracts. |
| B10 | Stable log_diff_exp joint derivative, second derivative via gradient curves, complete numerical jet for accepted x>y. | Remaining log primitives, mixtures and reductions; near-equality adaptive precision; boundary/native policy. |
| B11 | Finite bisection termination for total comparators; uncertain normal comparisons fail closed. | Adaptive precision, convergence/termination for special-function certificates, resource and native fallback contracts. |
| C01-C08 | No additional closure claimed. | Remaining special functions and complex operations, with domain and numerical derivative contracts. |
| D01-D12 | No additional production correspondence claimed. | All actual typed, parser, graph, compiler, transform, scheduling and target-semantics gates. |
| E01-E08 | Numerical reference primitives usable in future likelihood proofs. | All outstanding fused kernels and distribution-specific production contracts. |
| F01-F08 | No additional closure claimed. | Matrix, factorization, numerical solve and structure gates. |
| G01-G06 | No additional IEEE/native closure claimed. | Rounding, exception, numerical budget and checker correspondence. |
| H01-H05 | No changes. | All production Rust, FFI and end-to-end gates. |
| I01-I04 | No changes. | ODE, implicit and higher-level numerical algorithms. |
| J01-J06 | No changes. | Parallel, backend, sampling and release gates. |

### Important limitations and design decisions

- Rational checkers enclose exact-real quantities conditional on acceptance. They are not intended as high-throughput native approximations. No automatic activation, correctly-rounded binary64 assertion, complete hardware correspondence or acceptance at every valid point is claimed.
- Direct upper gamma uses finite quadrature plus a tail remainder and explicit cutoff constraints. Truncation budgets can reject inputs or produce wide intervals. Reflected upper beta swaps the shapes and changes threshold derivative signs.
- Numerical HVP contractions of the scalar Hessian entries are not alone a proof of joint Frechet differentiability. A curve derivative of a gradient is evidence for an HVP formula, not native execution correspondence.
- Normal log-tail curvature may have a wide enclosure because interval subtraction loses dependency; a mathematically sound certificate is not a guarantee of tight accuracy. Tightening quadrature budgets may help, but no convergence-rate claim for all requested tolerances.
- Normal bisection never guesses on overlapping CDF enclosures. An exact midpoint can be undecidable for this comparator. The sqrt comparator is total on its stated rational domain; finite iteration is not a bound on native machine execution time.
- Branch derivatives use the smooth principal-angle domain (x>0 or y nonzero) and positive real base for active exponent; this is intentionally narrower than all value-domain cases.
- Stable log-difference rejects equality and reversed inputs, and fails closed if a positive denominator cannot be established. It does not settle Stan's boundary output policy.
- Runtime and Stan differential benchmarks unchanged and not rerun. No new proof establishes full operation-level or end-to-end verification.

## Reproduction

Use the pinned Lean and Mathlib environment; build the case dependencies from the registry in dependency order. `round23-fixtures.lean` and `round23-logdiff-fixtures.lean` exercise the executable rational certificates, not native kernels. Fixture checks use independent decimal values and explicit absolute tolerances; the Lean soundness theorems are separate from fixture checks.

Validation: 65/65 registered new statements passed the axiom audit; all seven new modules compiled with strict warnings. Both final fixture files passed all 49 checks (40 + 9), including rejection guards. Registry harness tests: 7/7. The initial extreme normal score fixture requested a tighter error bound than its quadrature enclosure provided; increasing its integration budget from 400 to 800 cells passed the original tolerance. The extreme-tail curvature fixture uses a deliberately coarse absolute tolerance of 40, not a native accuracy target. The historical clean shared-dependency audit was intentionally stopped after 112 successful cases; 85 were not attempted. Production runtime and sampling suites were not rerun.
