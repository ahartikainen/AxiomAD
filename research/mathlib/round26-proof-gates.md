# Round 26 — joint distribution jets and multivariate composition

Base: round 25, 1,204 registered theorem statements in 215 research cases. This proof-only increment registers 79 theorem statements in seven modules (1,283 statements, 222 cases total). All new declarations compiled with `-DwarningAsError=true` and passed the project axiom policy (only propext, Classical.choice and Quot.sound allowed). New modules were compiled in a new output directory, reusing previously compiled dependencies. One local unused-tactic linter is disabled in `standardized_bounds_sound` for the finite-coordinate tactic sequence; kernel checking remains enabled. No native execution changes.

| Module | Statements | Backlog |
|---|---:|---|
| BetaJointHessian | 20 | B02 |
| JointJetReference | 11 | B01/B02/B03/D05 |
| DistributionJointJets | 10 | B01/B02/B03 |
| NormalizedLogMixture | 13 | B10/G04 |
| JointJetComposition | 8 | D05/G04 |
| NormalParameterJets | 10 | B04 |
| Atan2JointJets | 7 | B07 |

## Evidence and scope

- **B01/B02:** `BetaJointHessian` proves joint derivatives of all three beta gradient coordinates on a,b>0 and 0<x<1, with the mixed derivatives and continuous Hessian fields. `DistributionJointJets` establishes an actual joint derivative contract for P, Q, I and the complement of I, with the existing numeric rational intervals enclosing all gradient and Hessian coordinates. Gamma requires a>0, x>0. Acceptance is conditional on the original checker returning a value. Endpoints, exceptional arithmetic and runtime correspondence remain open.
- **B03:** `JointJetReference` proves actual logarithm derivatives and a log-coordinate numerical bridge when the probability is positive and the checker accepts. This proves each requested coordinate pair; it is not an efficient all-coordinates log-jet kernel or a proof that all tail queries accept at a prescribed tolerance. Exact JVP/HVP contracts apply to directions in the span of the supplied basis; `DistributionJointJets` establishes the span for the standard pair and triple coordinate bases.
- **B04:** `NormalParameterJets` composes the standardization with the actual normal probability or log-probability, verifying all observation/location/scale coordinates and their mixed derivatives for positive scale. The standardization jet is exact rational arithmetic. The probability path encloses the density and the probability directly; the log path uses the existing direct log-tail/hazard certificate. Nonpositive scale rejects. This is not a correct-rounding or all-input totality claim.
- **B07:** `Atan2JointJets` proves the principal-angle gradient and Hessian and binds them to the accepted rational numerical certificate. The coordinate order is (x,y) for atan2(y,x). The negative real axis and origin are deliberately rejected for derivative certification; positive real and nonzero imaginary axes are allowed. IEEE signed-zero, NaN and infinity behavior is not proved.
- **B10:** `NormalizedLogMixture` uses log-sum-exp of active log weight plus log component minus log-sum-exp of active log weights. It preserves arbitrary finite-list multiplicities, derives the actual scalar-curve second-order derivative, proves admission, finite weight positivity/sum, shift invariance and convex mixture bounds. It assumes positive components; a probabilistic density normalization claim requires that components are themselves normalized. Native/vector execution and joint weight-parameter Hessian instantiation are separate gates.
- **D05/G04:** `JointJetComposition` proves actual joint second-order scalar composition, addition, multiplication and fixed affine maps, together with interval propagation, using the local differentiability hypotheses of the supplied input contracts. Complete graph executor correspondence, directed floating rounding and global error propagation are not covered.

## Remaining priority gates

These are scoped closures of reference-level obligations, not completion of any whole master work package.

1. B01–B04: boundary and exception semantics; total acceptance/adaptive precision; all-coordinates log jets, production numerical implementation and efficient approximation; distribution application to arbitrary compiled models.
2. B05–B06: certified inverse-function search, automatic initial brackets, unconditionally convergent comparisons and termination.
3. B07–B08: exceptional/signed-zero angle semantics; integer/zero-base/active exponent boundary contracts.
4. B09/B11/C05: interval-input gamma jets, adaptive numerical certificate convergence and termination, tight numerical enclosures.
5. B10/G04: complete joint multivariate mixture lowering and normalization of the component densities, production probability reductions.
6. C01–C04/C06–C08: Bessel, Lambert W, Owen's T, hypergeometric, remaining inverse functions, complex operations and special functions.
7. D–J: typed IR, graph AD, compiler lowering, parser, native Rust correspondence, all distribution and matrix operations, IEEE arithmetic and exceptions, numerical solver and parallel/sampling gates remain in the master backlog. The entire historical registry and Rust/Python suites are not rerun in this increment.

## Validation

All 79 axiom queries passed (no missing declarations or unexpected axioms), all seven new modules compiled, and all seven registry harness tests passed. Numerical fixtures use independent 65-decimal mpmath references rounded to rational values (24 decimal places), with explicit absolute tolerances. The fixtures are executable reference checks, not exhaustive error testing or evidence of correct rounding. The earlier, larger-budget normal fixture run was deliberately interrupted because of cost. The final validation status is recorded below.

Final fixtures: 11 normalized mixture, 11 angle (including rejection), 5 normal parameter (two coarse full-jet smoke cases at absolute tolerance 1.5, exact rational standardization and two invalid-scale rejections), **27/27 passed**. Two higher-budget normal fixture runs were interrupted and do not count as completed. The wider normal quadrature reference fixture set remains a performance/precision validation task. The local linter suppression affects only unused-tactic diagnostics, not the proof kernel or axiom checks.
