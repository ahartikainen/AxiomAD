# Round 25 — joint derivatives and probability reductions

Base: round 24, 1,136 theorem statements in 209 research cases. This proof-only increment registers 68 theorem statements in six modules (1,204 statements, 215 cases total). All new declarations compiled with `-DwarningAsError=true` and passed the project axiom policy (only propext, Classical.choice and Quot.sound allowed). The new modules were compiled into a new output directory, reusing earlier compiled dependencies. The complete historical registry, Rust/Python suites and native benchmarks were not rerun. No native execution changes.

| Module | Statements | Backlog |
|---|---:|---|
| HigherPolygamma | 10 | C05 |
| GammaFamilyJets | 17 | B09/C05 |
| FiniteLogReduction | 14 | B10/G04 |
| JointMomentContinuity | 10 | B01 |
| GammaJointHessian | 5 | B01 |
| BetaJointDerivative | 12 | B02 |

## Evidence and scope

- HigherPolygamma: positive-domain reciprocal-power series for order >= 1, summability, recurrence of derivatives, certified finite-sum tail. GammaFamilyJets links the series to actual iterated derivatives of the digamma definition, extends by checked recurrence shift to nonpole negative inputs, and certifies point value/first/second derivative for signed Gamma, log-absolute-Gamma, digamma and polygamma. Numerical checks require successful guards, a supplied shift and finite precision/work budget. Adaptive acceptance/termination and efficient native approximation remain open.
- FiniteLogReduction: arbitrary finite nonempty list of active expressions with repeated terms preserved, rational shift chosen from interval upper endpoints, actual value and first/second derivatives along arbitrary twice-differentiable scalar input curves, and sound error admission. Active log-weight mixture sums are covered, but input weight normalization is not enforced by this checker. Empty lists reject. This is not a native reverse-mode or GPU correspondence theorem.
- JointMomentContinuity: dominated convergence for moving finite integration endpoints, continuous gamma moments, normalized score and density. Actual joint Frechet derivatives of regularized gamma P and Q on a>0, x>0. GammaJointHessian additionally proves the derivative of the actual gradient of P, with the symmetric 2-by-2 Hessian acting on any vector. Q Hessian can follow by complement but is not explicitly registered here. Numerical finite-jet admission linked to the full joint Hessian remains a separate obligation.
- BetaJointDerivative: continuity of the integral-defined beta moments for all natural log powers, normalized moments, shape scores and density on a,b>0, 0<x<1; actual joint Frechet derivative of I on that interior. Full joint Hessian and reflected/log-tail joint derivative certificates are not yet registered. Boundary/exception semantics are not covered.

## Validation

All 68 axiom queries passed; registry loader verified all 215 case entries; 7 registry harness tests passed. 42 executable numerical/rejection fixtures passed, using 60-decimal mpmath reference calculations converted to rational decimals. Tolerances are deliberately conservative (Gamma absolute tolerances 0.5–1, log-Gamma/digamma 0.03, polygamma 0.02 or 0.0005, reductions 1e-6). These fixtures demonstrate successful guarded reference checking, not correct rounding, exhaustive validation or native performance. The source `round25-fixtures.lean` records all inputs, outputs and tolerances.

## Remaining priority gates

1. B01–B03: explicitly connect Q Hessian and all gamma/beta numerical jets to joint Frechet derivatives; beta gradient derivative; reflected and log-tail composition.
2. B04–B08: normal full joint Hessian, inverse search totality, atan2 numerical derivative and power boundary contracts.
3. B09/B11/C05: interval-input gamma jets, adaptive precision, acceptance and termination, numerical error improvements.
4. B10/G04: normalization and probability mixture semantic guards, complete multivariate and production reduction correspondence.
5. C01–C04/C06–C08: Bessel, Lambert W, Owen's T, hypergeometric, inverse functions and complex operations.
6. D–J: all open compiler/executor, probability, linear algebra, IEEE, Rust, solver and parallel/sampling gates remain in the master backlog. No complete master package is claimed closed solely from these new statements.
