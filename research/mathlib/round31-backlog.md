# AxiomAD master backlog — round 31 disposition

All 72 original work packages are retained. The notes summarize known progress and next actions; they are not a fresh per-overload verification audit. Unchanged packages are explicitly not claimed complete. The original task descriptions are preserved to prevent scope drift.

## A01
Re-run all 197 registered cases and core Lean audits from pinned dependencies; audit source hashes, theorem assumptions, permitted axioms and unproved declarations.

**Disposition:** Partial. Round 23 rechecked 112/197 historical cases; rounds 24–31 checked new modules. Rebuild all 254 cases and core audits on pinned dependencies.

## A02
Make a typed operation/overload/domain/activity registry, with evidence links and per-gate status; distinguish not applicable, missing, conditional, verified reference, and implementation verified.

**Disposition:** Partial. Extend per-overload evidence and domain matrix, including round-31 adaptive inverse jets and Owen T joint directional certificates; require all applicable gates explicitly.

## A03
Specify exact-real reference semantics separately from finite binary64 and Stan target semantics; specify tolerances, unsupported cases, and explicit error/rejection behavior.

**Disposition:** Partial. Freeze exact-real, binary64 and Stan target semantics and error/exception policies.

## A04
Map all native instructions, portable grammar variants, target modes, compiler rules, and foreign calls to the ledger. Do not equate name matching or tests to proof.

**Disposition:** Partial. Crosswalk actual parser, compiler dispatch, all native opcodes and overloads to evidence; reference registry expansion does not establish this mapping.

## B01
Incomplete gamma P/Q: joint smoothness, Frechet derivatives, full gradient/Hessian/HVP (including both shape and threshold), direct upper-tail log-weighted moment enclosures.

**Disposition:** Partial. Joint P/Q derivatives and numerical jets established (rounds 22–26); prove adaptive tightness and endpoints.

## B02
Incomplete beta I and reflected complement: joint smoothness, Frechet derivative/HVP; full reflected numerical jet with shape swap and threshold signs; endpoint and extreme-shape behavior.

**Disposition:** Partial. Joint/reflected jets established; prove adaptive tightness and shape/threshold endpoints.

## B03
Complete log probability jets for P, Q, I and complement; stable log-CDF/log-CCDF gradients and Hessians; all rate/location/scale/degrees-of-freedom compositions; reject uncertain denominators.

**Disposition:** Partial. Joint log-jet transformations established; prove convergence and all parameter-composition/boundary semantics.

## B04
Normal CDF/CCDF and log tails: normalized derivative and Hessian certificates, including location/scale, stable tail ratios and all mixed terms.

**Disposition:** Partial. Joint normal parameter jets established; concrete normalized Gaussian CDF comparator convergence proved in round 30. Remaining adaptive jet and log-tail precision, efficient tail algorithms and boundary semantics.

## B05
Inverse normal CDF: verified bracket construction, interval refinement, convergence/termination with error target, derivative/HVP numerical certificates; probability endpoints and underflow.

**Disposition:** Reference-level interior gate complete for fixed rational probabilities and positive rational absolute-width tolerances. Round 31 links the actual Gaussian inverse to derivatives and proves simultaneous adaptive value/first/second derivative width acceptance, including automatic root bracketing. Remaining endpoint/IEEE semantics, practical resource bounds, efficient extreme-tail evaluation and native correspondence.

## B06
Sqrt and inverse functions: construct brackets rather than requiring supplied brackets; prove finite refinement/termination on specified domains; certify derivative errors and endpoints.

**Disposition:** Partial. Round 30 proves varying-input sqrt interval convergence and concrete normal/erfc inverse value search. Round 31 completes normal and erfc value/first/second derivative acceptance at arbitrary positive rational tolerance for interior rational probabilities. Complete remaining inverse function comparators and derivative/endpoint contracts.

## B07
atan2: joint derivative and HVP on smooth domain, nonzero axes, branch cut, origin rejection; signed zeros/nonfinite separate in IEEE gate.

**Disposition:** Partial. Smooth-domain joint atan2 jet established; IEEE branch-cut/signed-zero/nonfinite cases remain.

## B08
pow: jointly active positive base/exponent derivatives; fixed integral negative-base exponents, reject active exponent across disconnected domain; zero boundary and 0^0 policy.

**Disposition:** Partial. Fixed integer powers including zero and active positive-base powers established; resolve IEEE and active boundary semantics.

## B09
Elementary-function numerical jets (exp/log/expm1/log1p, trigonometric/inverse, hyperbolic/inverse, gamma/psi/trigamma): connect value and derivative enclosures to AD at uncertain inputs, all Hessian terms, domain margins.

**Disposition:** Partial. Scalar jets and positive polygamma intervals established; complete gamma/lgamma and negative nonpole interval jets, prove adaptive error.

## B10
Stable log primitives: log1m, log1m_exp, log_diff_exp, log_inv_logit_diff, log_beta, log-softmax, signed log-sum-exp, log_mix; exact guards, near-cancellation bounds, all derivatives.

**Disposition:** Partial. Log difference, finite log reductions and normalized mixtures established; complete joint mixture lowering and remaining stable log primitives.

## B11
Range/certificate totality within declared domain and requested tolerance, adaptive precision, justified rejection/fallback, resource bounds, no unproved assertion about all valid inputs being accepted.

**Disposition:** Partial, round 30: arbitrary-precision pi, general sound consistent full-cell quadrature convergence, adaptive Owen T, Gaussian and erfc inverse values and K argument jets. Earlier adaptive series contracts retained. Round 31 adds simultaneous inverse-normal and inverse-erfc jet convergence and Owen T directional JVP/HVP tolerance acceptance. Prove convergence for remaining elementary/distribution/derivative checkers, practical resource bounds and fallback.

## C01
Bessel J/Y and modified I/K (including log-I): orders/domains, recurrence, analytic derivative identities, scaled/tail evaluation, error and convergence certificates.

**Disposition:** Partial, round 30: J/I integer-order jets with eventual tolerance acceptance; K fixed real-order integral and derivatives, adaptive rational fixed-order argument jets with eventual simultaneous width acceptance; scaled I/K guarded rational jets. Remaining Y, other J/I orders, log-I, active order derivatives, scaled convergence, efficient kernels and native path.

## C02
Lambert W principal and -1 real branches: existence, uniqueness, branch point, derivatives, certified root bracket and convergence.

**Disposition:** Partial. Both real branches and adaptive value solver established; prove arbitrary derivative tolerance acceptance and production domain policy.

## C03
Owen T: integral semantics, symmetry, derivatives, tail/quadrature bounds.

**Disposition:** Reference-level gate complete for joint value/gradient/Hessian and JVP/HVP on real inputs, guarded numerical boxes, and fixed rational inputs and directions at arbitrary positive rational width tolerance. Round 31 connects the prior adaptive numerical checker to the actual Frechet derivative and derivative of its coordinate gradient, proves both mixed entries equal and provides adaptive admission for contracted JVP and HVP boxes. Remaining production numerical correspondence, efficiency and resource bounds.

## C04
Hypergeometric 1F0, 2F1, 2F2, 3F2, pFq: domain/convergence or continuation, parameter derivatives where active, truncation/error certificates.

**Disposition:** Partial, round 29: 2F1 fixed-parameter argument jets, c>0 and |z|<1, with proved eventual acceptance at any positive tolerance. Prove parameter derivatives, analytic continuation and other pFq families.

## C05
Higher polygamma: recurrence/reflection as required, analytic series and truncation, derivative order, pole handling; log multivariate gamma and log beta.

**Disposition:** Partial. Higher polygamma point and positive interval jets; extend negative nonpole intervals, log multivariate gamma/log beta and tolerance convergence.

## C06
Inverse erfc/incomplete beta and other required quantiles: existence/uniqueness, valid branches and endpoints, implicit derivatives and Hessian, numerical inversion certificates.

**Disposition:** Partial. Round 31 proves the actual inverse erfc first and second derivatives, numerical enclosures, and simultaneous arbitrary-tolerance adaptive acceptance for rational 0<p<2. Remaining inverse beta, other quantiles, endpoint policies and production correspondence.

## C07
Other elementary operations required by inventory: exp2/cbrt/inv_sqrt/hypot, stable norm and log variants, factorial/choose/rising/falling factorial, inverse cloglog, Phi_approx and exact approximation error; audit aliases before new proofs.

**Disposition:** Partial. Audit named elementary operations and aliases against existing certificates; add outstanding cbrt/factorial/choose/Phi_approx etc. with domain and error rules.

## C08
Complex arithmetic/elementary functions and branch conventions only where supported; real versus complex differentiation policy, conjugation, adjoint conventions and numerical errors.

**Disposition:** Open as a complete package. Define complex domain/branch and differentiation conventions before introducing complex numerical kernels.

## D01
Actual V2 scalar node and V3 instruction semantics, shapes/ranks, indices, storage layout, coefficients, aliasing and repeated operands; all supported inputs and error paths.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D02
Actual native scalar and vector instructions: primal, JVP, VJP and differentiated pullback/HVP correspondence; seed semantics, repeated references, fixed versus active coefficients, empty inputs and reductions.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D03
Nonsmooth operations (abs, comparisons, min/max, sorting, step, integer casts and branch predicates where supported): specify derivative domain/tie policy, reject invalid differentiability assumptions; prove active branch and guard semantics.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D04
Broadcast, reshape, transpose, flatten, slices, rep, append, gather/scatter, dimension queries, indexing and layout: full typed maps and pullbacks, integer bounds, duplicate accumulation and empty cases.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D05
Whole graph composition of first- and second-order rules; local Jacobians, chain rule, seeded reverse pairing, mixed/second-order graph correctness for supported smooth traces.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D06
Complete portable V2/V3 raw text parser/serializer: lexical grammar, numeric literal conversion, resource limits, checked stack/register/indexing and shapes, canonical roundtrip, malformed input rejection and safe allocation.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D07
Production MIR/stanc lowering: typed operation selection, control flow, indexing, target updates, supported data/parameter effects and precise reject/fallback; map original model semantics to IR.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D08
Actual compiler pattern matcher and proof witness: guard preservation, contextual substitution preserving value/VJP/HVP, common subexpression elimination, activity masks, normalization and fallback; not just reference recognizer.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D09
Data independence and fixed staging: cache lifetimes, data identity and invalidation, parameter dependence, safe hoisting, no stale/aliased inputs; rounded coefficient staging policy.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D10
Parameter transforms and Jacobians: bounds, ordered/simplex, unit vector, covariance/correlation/Cholesky, sum-to-zero and other supported transforms; inverse, domains, all derivatives and Stan Jacobian modes.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D11
Exact Stan target conventions: normalized/proportional log terms, all-data masks, guards/support, exceptions, negative infinity, empty/vectorized observations, truncation and Jacobian inclusion.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## D12
Graph scheduling, liveness, checkpoint/replay, elimination, exact/fixed/approximate operator plans, cost-plan admissibility and typed reuse; memory bounds, topological order, no omitted contributions.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Establish typed reference semantics and verified trace/lowering correspondence; use existing research identities only after guard proof.

## E01
Normal fused broadcast kernel: production shape/mask and guarded recognition/lowering, exact seed and HVP, native correspondence, numerical reduction/error bounds; sufficient-statistics and regression guards.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E02
Bernoulli/binomial/logit, Poisson/log and negative binomial: full domain/normalizer/active-mask/vectorization, fused derivatives/HVP, sufficient statistics, stable logit/log-link and count semantics.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E03
Categorical and multinomial (including logits), Dirichlet and Dirichlet-multinomial: simplex constraints, normalizer, stable softmax, shared sums and all mixed derivatives.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E04
Gamma, beta, inverse gamma, Student-t, exponential, Weibull and common continuous location/scale densities: fused value/gradient/HVP, normalizers and parameter constraints; stable CDF/log tails and derivative certificates.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E05
GLMs: normal identity, Bernoulli/binomial logit, Poisson log, negative binomial log, categorical and ordered logistic; design/activity semantics, fused matrix derivatives/HVP, fixed-data recognition.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E06
Mixtures, truncation, censoring, ordered logistic/probit, stable log differences; normalized weights and log normalizer derivatives.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E07
Multivariate normal/Student-t, precision and Cholesky variants, matrix normal, multi-GP, Wishart/inverse Wishart, LKJ: matrix factorization/normalizer and all active derivatives; SPD and support checks.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## E08
Remaining Stan scalar/advanced distribution names from inventory: specialized CDF families, beta-binomial, beta-negative-binomial, Poisson-binomial, hypergeometric, skew/exp-modified normals, von Mises, Wiener, DLM and HMM as needed; proofs of specialized series/recurrences and tails, not merely names.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Build reusable normalized kernels, then connect them to typed lowering, jets and accepted error budgets.

## F01
Matrix operations and derivatives for all active operands: products, dot/reduction, norms, trace, quadratic forms, transpose, row/column/batch layout, typed property inference and shape validity.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F02
Triangular (upper/lower), dense, SPD and LDLT solves: existence/uniqueness, numerical factor and pivot semantics, derivatives/HVP, forward/backward error and conditioning-aware certificates.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F03
Cholesky: existence/uniqueness for SPD, actual factorization, positive diagonal, forward/reverse/second derivatives, condition-aware residual and rounding bounds; singular/near-singular rejection.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F04
QR: actual factor construction or validated factor certificate, rank-deficient cases, data identity, original observation count, compression value/gradient/HVP bounds plus evaluation rounding, runtime admission/fallback.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F05
Determinant/log determinant and inverse: sign/domain, factor reuse, active matrix derivatives/HVP and numerical error.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F06
Eigen and SVD: eigenpair/singular-value ordering, sign/basis ambiguity, repeated values and spectral gaps, differentiable invariant subspaces where appropriate, verified numerical factor checks.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F07
Structured matrices: diagonal/identity/triangular/block/band/CSR/row runs, rank-one/general low-rank, Woodbury, Kronecker, Toeplitz/circulant; exact recognition/representation, active derivatives, approximation and layout certificates.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## F08
GP covariance kernels and matrix functions (matrix exponential/action/power, complex and FFT if required): exact derivatives, conditioning and approximation/truncation bounds, structure reuse.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Use existing matrix identities plus validated factors, domain checks, residual and conditioning bounds.

## G01
Binary64 rounding-to-nearest ties-to-even (or explicitly specified modes), exact finite decoding/encoding, add/subtract/multiply/divide/FMA and sqrt, literal conversions; subnormals and overflow/underflow thresholds.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## G02
Signed zero, NaN, infinities, invalid/domain exceptions and comparisons; integer overflow and discrete operations; match declared AxiomAD/Stan policy and do not infer IEEE from exact-real identities.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## G03
Sound outward rounding/interval checker or proof-producing implementation, including actual primitive and special-function calls, precision refinement and fallback.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## G04
Error propagation through complete primal, JVP, VJP and HVP traces, including reduction order, gradients of approximate inputs, domain guards, ill-conditioning and parameter/direction bounds.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## G05
Numerical-policy preservation under optimization, FMA, SIMD and reassociation; deterministic Ordered behavior versus explicitly certified alternative schedules. Prove total budgets before enabling approximate paths.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## G06
Validate the checker itself and its actual execution/bit extraction; define correctness versus correctly rounded result versus accepted error bound, and measure false rejection/coverage separately.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Specify IEEE behavior and independently validated outward error propagation; link actual floating-point operations.

## H01
Connect actual Rust parser, lowering, coefficients, every native instruction and fused kernel to typed reference semantics (value/JVP/VJP/HVP). Use verified refinement or sound translation validation; tests are supplemental.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove actual Rust/FFI correspondence or translation validation against the typed reference; test memory/error paths.

## H02
Memory and workspace safety: bounds, sizes, overflow, initialization, liveness, seen flags and stale slots, aliases/duplicate writes, error/partial-write paths and checkpoint replay.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove actual Rust/FFI correspondence or translation validation against the typed reference; test memory/error paths.

## H03
FFI/ABI ownership, lifetimes, caller buffers, null/invalid handles, concurrency, error/panic behavior; Python binding semantics and data ownership.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove actual Rust/FFI correspondence or translation validation against the typed reference; test memory/error paths.

## H04
SIMD unsafe/intrinsics, platform feature detection, loop tails, scalar fallback and actual memory/rounding correspondence; dependency trusted computing base.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove actual Rust/FFI correspondence or translation validation against the typed reference; test memory/error paths.

## H05
One real end-to-end certified model from raw IR to native value/gradient/HVP and numerical certificate; then lift the same correspondence to every supported overload.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove actual Rust/FFI correspondence or translation validation against the typed reference; test memory/error paths.

## I01
RK45 and BDF: initial-value problem well-posedness on stated domains, local/global error, convergence and stiffness/stability, adaptive steps, events and failures.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove solver contracts, convergence and derivative error, including actual numerical implementation.

## I02
ODE sensitivities and adjoints, mixed derivatives/HVP and propagation of solver error; verify interpolation, stopping criteria and state/parameter activity.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove solver contracts, convergence and derivative error, including actual numerical implementation.

## I03
Nonlinear root/implicit solves: existence/uniqueness, nonsingular Jacobian, certified convergence/residual and implicit JVP/VJP/HVP; reject unsupported domains.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove solver contracts, convergence and derivative error, including actual numerical implementation.

## I04
Other Stan algorithms only if in target scope: algebraic solvers, quadrature, DAE, Laplace/implicit approximations, complex/spectral algorithms; specify accuracy and differentiated solver contract.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove solver contracts, convergence and derivative error, including actual numerical implementation.

## J01
Partition completeness/disjoint ownership, shared parameter accumulation, no dropped or repeated observations; preserve value, gradient and HVP across schedule.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.

## J02
Thread/process/GPU implementation correspondence, synchronization and race freedom, device memory/lifetime, deterministic or bounded reductions, hardware numerical semantics.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.

## J03
Cost-model admissibility and backend fallback: numerical eligibility before timing; serial, SIMD, threads and GPU crossovers including transfers and setup.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.

## J04
If sampler included: target measure/constraints and Jacobians, proposal reversibility, volume preservation, MH detailed balance/invariance, integrator/RNG/finite-precision policy; approximate density error does not imply identical posterior.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.

## J05
RNG and generated quantities only if targeted: distribution law, valid domain, independent streams, reproducibility, discrete sampling and floating approximation, separate from AD.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.

## J06
Release regression: pinned full proof suite, native differential/adversarial tests, matched Stan target/gradient/HVP comparison and sampling diagnostics/ESS per second. These are validation, not additional mathematical proofs.

**Disposition:** Open or partial from earlier rounds; not re-audited in round 31. Prove partition/synchronization and sampler/RNG contracts after verified serial path.
