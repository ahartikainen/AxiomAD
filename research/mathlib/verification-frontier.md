# Mathematical verification frontier

The operation inventory is a snapshot of the 120-model PosteriorDB MIR study.
`operation-obligations.csv` preserves the original 101-operation optimization
registry (candidate rules, guards, risks and differentiation strategies), and
adds links to registered proof cases. It is not a list of enabled optimizer
rules. Use the `scope` of each case in `cases.json` and the audited run report
rather than inferring complete semantics from an operation association.

## Original core rewrite patterns

A checked identity is an exact-real contract with the hypotheses of its Lean
statement. A conditional certificate checks a supplied result; it is not an
algorithm for constructing that result. A runtime optimization additionally
needs typed recognition, effect and cache-lifetime safety, a numerical policy,
and executable correspondence. This table includes missing obligations rather
than marking a family complete merely because one case passed.

| Original pattern | Contract / case | Remaining specific obligations |
|---|---|---|
| A(Bx) | `matrix-chain` | Cost-based choice, shapes/layout |
| (AB)^T | `matrix-transpose` | Physical views and aliasing |
| (A^T)^T | `matrix-transpose` | Physical views and aliasing |
| Ax+Ay | `matrix-reduction-contracts` | Operand purity and sharing |
| aA+bA | Scalar ring distributivity; matrix-specific audited rule not yet registered | Lift to typed matrix IR and rounding policy |
| diag(d)x | `matrix-diagonal` covers diagonal scaling | Explicit matvec lowering and shape proof |
| diag(d)A diag(e) | `matrix-diagonal` | Compose left/right scaling rules in typed IR |
| trace(AB) | `matrix-reduction-contracts` | Reduction order and cost |
| diag(AB) | `matrix-reduction-contracts` | Output indexing and cost |
| x^T A x | `matrix-reduction-contracts` (fixed symmetric A) | Active A, general typed lowering |
| (A+B)x | Used in `woodbury-solve-certificate` and `matrix-lowrank-residual` | Dedicated planner rule and costs |
| (UV^T)x | `matrix-chain`, `matrix-lowrank-residual`, `rank-one-matvec` | Fixed exact rank-at-most-one recognition in `rank-one-recognition`; general rank, active-factor and planner integration remain |
| (D+UV^T)^-1 b | `woodbury-solve-certificate` | Existence, invertibility/uniqueness, numerical solve implementation |
| det(A+UV^T) | `structured-log-determinants` | Positive determinant guards, stable logdet |
| solve(A,B), repeated RHS | `linear-solve-differential`, `linear-solve-adjoint` | Shared numerical factor implementation, lifetime and reuse proof |
| chol(LL^T)=L | `gram-factor-differential` gives reconstruction derivative, not Cholesky uniqueness | Existence, uniqueness and positive diagonal/triangular factor guard |
| logdet(LL^T) | `structured-log-determinants` | Positive diagonal and stable factor |
| (A tensor B) vec(X) | `kronecker-action` | Verify concrete column-major indexing |
| logdet(A tensor B) | `structured-log-determinants` | Positive determinant guards and stable factor computations |
| Shared symmetric eigenvalues/eigenvectors | `symmetric-eigen-sensitivity` | Shared eigenpair ordering, signs/basis, repeated eigenvalues, downstream invariance |
| Softmax Jacobian | `softmax-real-jvp`, `softmax-operator`, `logsumexp-second-order` | Stable finite-precision normalized exponential implementation |
| Affine recurrence scan | `affine-scan` proves scalar composition | Matrix/operator affine scan and parallel runtime |

## Structured operator families

- Exact index or algebra contracts exist for diagonal scaling, gather/scatter,
  broadcast, Gram symmetry, orthonormal norm preservation, structural zero
  support, block diagonal, rank-one/low-rank-plus-residual, Kronecker products,
  and the generic matrix chain/transpose/adjoint. The new determinant
  contracts use positive determinants or positive triangular diagonals.
- Identity, scaled identity, permutation, triangular, symmetric, positive
  semidefinite/definite and repeated-basis properties need explicit typed
  representation and propagation. Related identities in the research cases
  do not prove general property inference.
- Banded/tridiagonal kernels, block triangular/arrowhead solves, Toeplitz and
  circulant FFT actions, Kronecker sums and butterfly factorization still need
  dedicated algorithm contracts. Regular grid lag equality does not by itself
  establish a Toeplitz factorization or replace a Cholesky latent transform.
- Approximate low rank or iterative solvers require explicit error/conditioning
  contracts, not merely the exact rank or sparsity identities.

## Three concrete corpus targets

* `blr`: `normal-glm-gram` and `qr-residual-statistics` prove exact residual
  reductions with fixed design; QR additionally assumes orthonormal columns
  and an orthogonal residual. Verify actual model recognition, rank handling,
  active scale/intercept and full/proportional log-density semantics before
  comparing with the fused Stan baseline.
* `hierarchical_gp`: `gp-regular-grid-lags` proves equal-lag squared distances;
  use the positive kernel domain and fixed grid to cache distances, not to
  replace the model's Cholesky transform without another proof.
* `kronecker_gp`: `kronecker-action`, `structured-log-determinants` and
  `symmetric-eigen-sensitivity` provide building blocks. Shared spectral
  regions need an ordering and basis-invariance contract and a stable runtime.

## Numerical layer

`rounding-expression-budget` proves real error propagation for the actual
polynomial `Expr` evaluation and the symbolic directional expression under a
supplied absolute-error contract for `rho`. The recursive multiplication bound
uses the rounded left operand and the exact right operand. It is an a posteriori
bound, not an implementable interval bound unless exact magnitudes are replaced
by certified enclosures. The same case compares error budgets for one abstract
FMA rounding and separate multiplication/addition roundings. It does not show
FMA is always more accurate, verify an IEEE format or handle exceptional values.
`shifted-exponential-range` bounds the exact max-shifted sum between 1 and n;
underflow, rounding, overflow during subtraction and transcendental error remain
open. Do not enable floating-point reassociation on these proofs alone.

## Operation semantics and execution

The real-calculus bridge covers the existing polynomial graph JVP/VJP, the
actual dual-valued array reverse sweep for weighted polynomial HVP
(`graph-real-hvp`), and a
research-only shared smooth instruction program. It is not a full differentiable
Stan interpreter. In particular, Gamma derivatives use the actual Mathlib real
Gamma and its derivative (not an implementation of lgamma/digamma). The tail
integral derivative assumes continuous integrable density and positive survival;
it does not implement a numerical Student-t log survival or differentiate all
its parameters. RK and BDF contracts cover stage/residual equations conditional
on derivatives, not adaptive ODE integrators. Eigenpair sensitivity assumes a
given differentiable eigenpair; repeated eigenvalues are not handled by a
nonzero-gap formula. Density kernel identities still need concrete support,
normalizers, overloads, active argument handling and proportional terms.

Next implementation gate: lower a small set of high-value rules to typed
compositional operators with explicit guards, compare original/optimized primal,
JVP, VJP and HVP, verify floating-point contracts independently, and only then
introduce these rules into the production planner and benchmark on the corpus.

## Round 6: first executable structure and numerical certificates

- `HigherOrder` is a new core module, without a Mathlib dependency. Its
  workspace theorem establishes the tangent of a fixed-seed VJP over dual
  numbers equals the directional jet of each symbolic coordinate derivative.
  `graph-real-hvp` bridges that result to the derivative of the mathematical
  coordinate derivative of the weighted graph outputs. The convenience API
  uses that workspace through `valueAndVjp`; its boundary handling is tested,
  not separately proved end to end. No symbolic gradient or Hessian is built
  at runtime. Active weights and general smooth-primitive HVP remain open.
- `rank-one-recognition` implements nonzero-pivot search, materialized
  shape-typed factors, an independent exact equality check, and action and
  transpose action. The theorem covers all separable matrices over a
  decidable field, including zero and empty shapes. Runtime fixtures use
  exact rational coefficients. Recognition scans the fixed input matrix;
  use only when amortized over repeated applications. It is not safe to
  reuse factors of active or mutated matrices, and numerical rank tests
  need additional error contracts. This remains a research implementation.
- `computable-error-budget` removes the round-5 dependence on unknown exact
  intermediate magnitudes. It propagates approximate values and radii, and
  bounds disagreement of equivalent expressions from both radii. All local
  rounding bounds and outward rounding of the radius arithmetic remain
  obligations. The mathematical Real implementation is noncomputable; the
  formulas can be implemented with exact/enclosing arithmetic. No IEEE
  reassociation is enabled.
- `linear-solve-error-certificate` bounds the l1 error of a proposed solution
  using an approximate inverse and residual. It also proves injectivity
  when the maximum column sum of |I-BA| is less than one. The error theorem
  assumes existence of an exact solution; obtaining the approximate inverse,
  verifying bounds efficiently, proving factorization algorithms and
  handling ill-conditioning are future work.
- Mathlib CI now also runs on core changes and relevant pull requests, not
  merely research-file changes. No full Mathlib source compilation is needed.

## Round 7: typed operators, exact discovery and finite planning

Ten independent cases extend the structure-first program. They use the
existing pinned Mathlib import list and do not change the production core.

| Case | Established | Remaining obligations |
|---|---|---|
| `round7-diagonal-recognition` | Complete exact diagonal recognition; materialized diagonal; primal/transpose action | Dynamic/active or approximate recognition, backend lowering |
| `round7-sparse-row-storage` | Exact row compression to nonzero index/value lists; matvec equivalence | CSR/CSC layout, transpose storage reuse, sparse backend costs |
| `round7-block-band-check` | Sound/complete given-label block checker, band guard, restricted sums | Automatic graph-component/partition and bandwidth discovery; materialized support lists (current sums filter finite index sets) |
| `round7-lowrank-decomposition` | Nonzero pivot search; row/column elimination; exact factor reconstruction; strict active-row decrease; full decomposition within m row steps; guarded zero residual | Minimum-rank theorem, efficient residual materialization, stable pivoting, approximate rank |
| `round7-kronecker-recognition` | Complete exact recognition for supplied factor shapes and product indices; stored factors and shared intermediate contraction; transpose action | Factor-shape discovery, flat index/layout lowering, approximate factors |
| `round7-typed-operator` | Shape-indexed fixed linear IR; materialized vector interpreter; structural transpose; exact adjoint; common scale sharing; bottom-up scalar fusion and zero/unit elimination with primal and adjoint preservation | Integrate separate recognizers as IR producers; active coefficients, DAG sharing, new operator constructors and cost semantics |
| `round7-matrix-chain-planner` | Exact semantics and minimum multiplication count of the two three-matrix dense products; nested matvec equivalence | Arbitrary length matrix-chain DP, explicit materialization/reuse, additions and memory/backend costs |
| `round7-finite-plan-search` | Executable best accepted candidate, membership, validity, minimal score and failure iff no valid candidate; exact matrix denotation instantiation | Complete candidate generation, integration with the typed IR, cost/guard/lifetime/numerical policies |
| `round7-matrix-affine-composition` | Typed affine composition and associativity, identity and reverse linear action | Actual parallel scan and active-coefficient derivative implementation |
| `round7-approximate-operator-certificate` | Absolute forward row residual and reverse column residual bounds; additive combination with a supplied output rounding bound | Certified residual calculations and IEEE/enclosure backend, approximate-factor construction |

The diagonal, sparse, low-rank and Kronecker experiments concern fixed exact
coefficients over a decidable field. Recognizers are not automatically valid
for a matrix whose entries depend on the differentiated inputs. In particular,
a factorization observed at one parameter value cannot be used to replace an
active matrix on the basis of equality at that single point. The low-rank
reference residual can retain earlier matrix expressions; the row-count
termination theorem does not establish a fast or numerically stable
elimination implementation. Kronecker completeness applies only to the
specified factor dimensions and product-index convention.

`TypedOperatorPlan.lean` implements the first shape-indexed compositional
research IR and proves the semantics of its materializing interpreter and
structural transpose. The bottom-up optimizer currently changes scalar
scalings only. `FinitePlanSearch.lean` provides a generic selection algorithm
and an exact fixed-matrix certificate, not an integrated global optimizer or a
proof of optimal performance. Its cost ordering is meaningful only relative
to the supplied finite candidate set and supplied score. The three-matrix
planner's dense product semantics do not imply that Lean executes the
matrices with an optimized materialization schedule.

For approximate fixed operators A and P, the real certificates establish
`|(A*x-P*x)_i| <= sum_j |A_ij-P_ij| * s` when every `|x_j| <= s`.
The reverse bound uses the column residual sums instead. These can be
combined with an independent, supplied local rounding enclosure. This does
not yet authorize rounded or approximate rewrites in the production planner.

Next implementation gate: connect recognizers, typed operators and finite
search through a single compiler with a fixed-data/active-data distinction;
verify the emitted plans and their derivative actions; then implement a
reusable cost-aware DAG and arbitrary-length matrix-chain planner. Continue
numerical solver, higher-order smooth AD, IEEE and Rust correspondence work
independently. No production performance improvement is claimed in this round.

## Round 8: structured planning, staged execution, and bounded approximation

The following contracts advance the compiler research, without enabling new
rules in the production optimizer.

| Case | Established contract | Remaining obligations |
|---|---|---|
| `round8-component-discovery` | Edge merging finds the finest admissible bipartite nonzero-support partition, with correct restricted matvec | Fast union-find, block storage and block-kernel lowering |
| `round8-kronecker-shape-discovery` | Enumerates all positive ordered factor shapes; exact recognizer and flat forward/transpose action | Avoid trivial-only choices, efficient shape search, empty-shape policy and numerical recognition |
| `round8-minimum-rank` | Nonzero pivot drops algebraic rank exactly one; enough fuel gives minimum number of rank-one factors | Stable rank estimation and approximate factor selection |
| `round8-optimal-matrix-chain` | Bottom-up interval dynamic program finds minimum dense scalar multiplication count over every binary parenthesization | Actual matrix-chain schedule lowering and hardware-aware costs |
| `round8-fixed-operator-compiler` | Dense fallback and verified sparse, diagonal, low-rank and Kronecker candidates with forward and transpose semantics; minimum modeled score over enumerated candidates | Dedicated block kernels, composition-level search and actual cost/peak-memory measurement |
| `round8-shared-operator-memo` | Structural memoization is correct in a fixed evaluation context | Heterogeneous DAGs, hash-consing and integration with register allocation |
| `round8-fixed-active-staging` | Fixed coefficients are folded; residual functions agree for every active input; fixed compiler refuses remaining active coefficients | Mixed fixed/active structure lowering and versioned cache invalidation |
| `round8-cache-lifetime` | Backward liveness and trimming preserve requested outputs, including overwrite and missing-input cases | End-to-end DAG lowering, fast register allocator and optimal peak-memory scheduling |
| `round8-second-order-operator` | Composable first and second directional jets of active operators, conditional on valid differentiable leaf curves | Reverse-mode coefficient adjoints, mixed-mode HVP and transcendental leaf implementations |
| `round8-budgeted-compiler` | Bounded exact-rational forward and transpose residual errors; finite feasible weighted-score minimum with work, storage and tolerance budgets | Certified IEEE rounding reserve, peak memory, globally optimal approximation and end-to-end integration |

The exact low-rank result assumes a field with decidable equality; in a
floating-point setting, a pivot may be unreliable and rank is not a robust
numeric predicate. The budgeted compiler tests a finite set of approximate
candidates rather than proving the best approximation among all matrices.
Bounds are componentwise absolute errors for bounded inputs or seeds. Rounding
error is a supplied separate reserve, not a proved property of Rust or IEEE
arithmetic. Modeled storage counts retained coefficients, not peak resident
memory or bytes. The exact and budgeted compilers, memo interpreter, staging
and lifetime scheduler are research modules, not a single fully verified
model-to-runtime pipeline.

Next implementation gate: lower shared typed plans to a unified executable
schedule, carry fixed/active and domain information through the pipeline,
provide actual memory/work measurements, and check the numerical and derivative
semantics of that lowering before enabling transformations in production.

## Round 9: integrated exact compiler and pullbacks

The seven modules documented in [unified-compiler.md](unified-compiler.md)
close the first end-to-end integration gate for a pure shape-typed matvec/add
DAG with polynomial coefficients. Fixed literal entries are compiled with the
certified fixed-operator search; sparse active residuals remain differentiable.
The prepared API proves dense-reference value and second-order jet equality,
liveness-scheduled output preservation, shared reverse accumulation for both
input vectors and active parameters, and classical componentwise and seeded
real derivative contracts along valid curves. Exact rational execution checks
exercise repeated use, empty and rectangular shapes, and fixed-data lifetime.

This supersedes the earlier open mixed-kernel and reverse coefficient pairing
obligations only for the stated source language. Automatic CSE, global graph
rewrites and optimal scheduling, reverse liveness and mixed-mode HVPs,
transcendental primitives, numerical error propagation through this entire
compiler, Rust correspondence and Stan translation remain open. No approximate
operator is enabled, and there is no claimed native speedup. See the linked
document for the reproducible test and audit gates for future increments.

## Round 10: nonlinear compiler and portable research execution

The ten `Compiler*.lean` modules extend the integrated compiler to checked
nonlinear unary operations, vector reductions, exact syntactic sharing,
guard-aware scheduling, full reverse sweeps and mixed-mode differentiation.
Classical calculus and pullback differentiation are established along admissible
curves, and prefix replay has an exact equality proof. The interval module
provides mathematical enclosure and error-gating rules. The checked portable
loader accepts V2 shape-indexed programs and has executable rational fixtures.

The independent `research/runtime/` implementations and model-specific Stan
lowerings provide a runtime test path, not a proof of native correspondence.
The Python runtime has exact-rational, floating and interval modes and logical
block-replay storage measurements. The native f64 scalar runtime requires CI
compilation and testing; it lacks the structured kernels and replay/certification
features of the other implementations. Three allowlisted Stan sources have
manual lowerings, not a general importer. Numerical endpoint implementation,
IEEE and transcendental guarantees, native refinement, verified numerical
factorizations, globally optimal graph decomposition, full Stan semantics and
production promotion remain open. See `unified-compiler.md` and the runtime
README for the exact scope and continuation gates.

## Round 16 proof-first continuation

See `round16-proof-gates.md` for the checked normal derivative and reduction
schedule, conditional compression error bounds, lazy adjoint state
refinement, and reduction-tree/shard contracts. These connect specific
runtime algorithms to exact reference models, without proving machine
refinement or enabling any optimization. The next proof gate is contextual
fusion recognition and lowering, followed by concrete executor and parser
correspondence and IEEE arithmetic/error certification.

## Round 17 consolidated verification

See `round17-proof-gates.md`. The new exact reference contracts cover guarded
normal recognition and contextual substitution, seeded scalarized reverse
trace pairing, a bounded indexed token grammar, coefficient-occurrence
pullbacks, shared Bernoulli/Poisson log-link reductions and compression HVPs.
Independent exact-rational numerical checkers cover finite binary64 values,
local basic arithmetic result errors, exp/log/log1p approximation acceptance,
compression admission and exact cache input equality. These are soundness
results for checked inputs, not claims that all native outputs are accepted or
that the production Rust implementations refine the reference programs. The
complete parser, native trace generation/memory/FFI, floating error composition,
remaining functions and compiler mask/dependency proofs remain release gates.
