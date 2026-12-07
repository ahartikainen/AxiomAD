# Round 24: compositional numerical second-order AD

Baseline tree `46745f36464323dd3db3fa282213514c868a9fe5` (round 23). Pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is a proof-only increment; production dispatch and native execution are unchanged.

## Completed reference obligations

The adjacent `round24-obligations.csv` records the 70 new kernel-checked declarations, each with a stable round ID, a master work-package association, description, source line and actual axiom audit. There are now 209 registered cases and 1,136 statements. No entire master work package is marked complete. A theorem count includes foundational rules as well as named functions; it is not a count of unrelated native operations.

| Module | Statements | Verified reference contract |
|---|---:|---|
| ScalarJetAlgebra | 11 | Actual second-order jets, local derivative-field and congruence rules, sum/product/composition and rational interval enclosure. |
| ScalarJetPrimitives | 24 | Input, constant, square, reciprocal, exp, log, sqrt, sin, cos, atan. Strict domain guards and uncertain inputs. |
| ScalarJetExpression | 4 | Induction over a reference AST; arbitrary correlated twice differentiable curves, derivative extraction and scalar specialization. |
| NamedScalarJets | 24 | 23 named elementary-function certificates and the shared recipe theorem. |
| BinaryCurveJets | 7 | Positive-base active power, nonzero norm, stable log-add-exp, independently reported value/first/second acceptance. |

## Remaining proof priorities

| Master ID | Progress in round 24 | Still required |
|---|---|---|
| A01-A04 | New declarations individually registered and audited | Historical clean audit of the remaining 85 round-23 baseline cases; whole-core and per-overload inventories; actual native and compiler gates. |
| B01-B03 | Compositional interval rules available for future use | Joint smoothness and Frechet Hessian/HVP of incomplete gamma/beta, direct distribution transforms, tight adaptive log-tail acceptance. |
| B04 | Reusable scalar composition rules available | Raw and log normal joint location/scale jets, quantile numerical derivatives, tail curvature tightness. |
| B05 | No new quantile search closure | Automatic initial bracket, exact-midpoint/ambiguous-comparison strategy, adaptive convergence and termination. |
| B06 | Sqrt interval and actual first/second derivatives on positive domain | Other inverse bracketing algorithms, domain boundaries and termination. |
| B07 | No new atan2 closure | Numerical atan2 joint derivative and HVP certificates, axes/branch-cut and signed-zero policies. |
| B08 | Positive-base power certificate along active curves | Full joint Frechet/HVP correspondence, integer and zero-base cases and IEEE/Stan policies. |
| B09 | 7 unary primitives and 23 named elementary recipes with uncertain-input second-order certificates | Gamma/polygamma and remaining statistical/special-function jets; elementary domain edge cases, adaptive precision, implementation correspondence. |
| B10 | Stable sign-aware logistic forms, log gap and two-input log-add-exp | Arbitrary-size reductions, mixture numerical jets, near-equal log differences and complete endpoint semantics. |
| B11 | Guarded expression admission with explicit componentwise tolerances | Proof of eventual acceptance, resource bounds, adaptive precision and native fallback. |
| C01-C08 | Hypot (C07) and additional elementary operations | Bessel, Lambert W, Owen T, hypergeometric, higher polygamma, inverse special functions, remaining elementary and complex functions. |
| D01-D12 | Exact-real and rational reference expression composition (D05) | Actual V2/V3 typed graph, all eight native instruction variants, joint forward/reverse/HVP correspondence, parser, lowering, rewriting, constraints, target and scheduling. |
| E01-E08 | Shared elementary jets available for probability kernels | Normal/GLM and other fused likelihoods, mixtures, truncation, multivariate and advanced distributions. |
| F01-F08 | No additional closure | Factorizations, solves, structured matrix derivatives and numerical certificates. |
| G01-G06 | Rational interval composition and independent absolute-error admission for accepted expression jets | IEEE correct rounding and exceptional values, actual outward rounding and machine error propagation, joint gradient/HVP and native checker correspondence. |
| H01-H05 | No additional closure | Rust refinement, workspace/aliasing, FFI, SIMD and end-to-end model. |
| I01-I04 | No additional closure | Solvers, sensitivities and implicit differentiation. |
| J01-J06 | No additional closure | Parallel execution, backend correspondence, sampler/RNG and statistical release gates. |

## Scope and design decisions

- `IsJet` uses actual first and second derivatives and local differentiability; no derivative validity is inferred merely from the totalized `deriv` operator. The expression theorem concerns differentiation along a scalar parameter. Arbitrary correlated input curves, repeated operands and input acceleration are allowed. A joint multivariate Frechet Hessian theorem or complete native reverse-mode/HVP refinement is not implied.
- Numerical bounds are exact rational intervals and sound conditional on the supplied input enclosures and successful certificate evaluation. A successfully constructed interval can be too wide. Admission independently checks each reported component against a requested absolute tolerance. The contracts do not prove that the checker accepts every valid point, that the fixed budgets suffice, or that adaptive computation terminates. Dependency loss and very large rational intermediate expressions can be expensive.
- Reciprocal rejects possible zero denominators. Log and sqrt jets require strict positivity; inverse sine/cosine reject derivative-singular endpoints; inverse hyperbolic, logit, log-gap and cloglog recipes have explicit open-domain guards. Power only accepts strictly positive active base. Hypot requires a positive enclosed norm. These are reference policies, not complete IEEE/Stan value policies.
- The sigmoid, softplus, log-sigmoid, log1m-sigmoid, tanh, asinh and log-add-exp branch choices select equivalent real formulas and do not differentiate the branch decision. These alternatives are not a guarantee of tight intervals at every input. Some compositions may reject extreme valid values (e.g. inverse cloglog at sufficiently large positive arguments). No new floating-point fast path is activated.
- Fixtures use independent high-precision mpmath values rounded to rational decimal references, with explicit absolute tolerances (usually 1e-6). They are executable checks, not a proof of native numerical accuracy or exhaustive domain coverage. Both input curves in binary tests have nonzero tangents and second derivatives; the repeated-operand test has a zero-tolerance rational result.
- Historical full registry, Rust/Python runtime and Stan differential suites were not rerun this round. Previous compiled dependencies were reused. New proofs were strictly compiled and all registered declarations were queried using the existing axiom allow-list (`propext`, `Classical.choice`, `Quot.sound`); this is not a full native implementation proof.

## Validation and reproduction

Build registered dependencies with the pinned environment. Compile the five new modules in registry order with `lean -DwarningAsError=true`, audit every registered declaration with `#print axioms`, then run `lean -DwarningAsError=true round24-fixtures.lean`. The fixture file is static and needs no mpmath at execution time. The validation archive contains the generator, audit queries, logs and registry results. Initial strict compilation: 5/5 modules. Axiom audit: 70/70, no unexpected axioms. Numerical and rejection fixtures: 60/60. Registry harness: 7/7. No placeholders introduced.

Clean-output rebuild: all five new modules recompiled against the existing pinned dependencies; all 70 axiom queries and 60 fixtures passed again.
