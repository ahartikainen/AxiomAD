# AxiomAD product specification

Status: target definition for development, not a declaration of shipped
features or verification maturity. Existing registered scopes, the actual
source and the verification ledger determine current capability.

## 1. Purpose

AxiomAD compiles a mathematical computation and the derivative quantities
requested from it into an efficient reusable representation. It should
recognize and exploit mathematical structure before differentiation. The
central question is not merely how to propagate derivatives through a given
graph, but **which equivalent primal and derivative computation is cheapest
under the required accuracy, memory and domain contract**.

Initially serve scientific computing, statistical inference and differentiable
physical models. AxiomInfer, AxiomGP and AxiomGeo should be able to consume the
same general AD engine through stable, language-independent interfaces; they
remain separate projects. Stan is an important interoperability and benchmarking
target, not the core language of the engine. AxiomAD is not a sampler,
probabilistic programming language, symbolic algebra system with unbounded
search, or a clone of another AD library.

## 2. End product and user workflow

An end user should be able to:

1. Construct or import a typed computation graph (eventually a supported Stan
   MIR, Python/JAX/PyTensor or other frontend subset) with parameters,
   runtime data, immutable fixed data and requested outputs.
2. Select a precision/numerical policy, derivative requests, resource
   constraints and optional optimization budget.
3. Prepare once: validate types/shapes and domains, analyze sparsity and
   activity, perform safe fixed-data specialization, recognize structured
   operators, select an admissible plan, and allocate a reusable workspace.
   Cache or serialize a versioned validated portable plan.
4. Evaluate many inputs without rebuilding the graph, invoking a model-specific
   compiler, or requiring Lean for the ordinary runtime. Mutable runtime data
   can change without recompiling; changing immutable structural data
   invalidates the appropriate plan/cache. Keep errors deterministic and
   documented for a selected policy. A certified mode may use a pinned
   verifier or independent certificate checker, with its trust boundary
   explicit; do not silently turn it into the fast mode.
5. Obtain requested scalar/vector/tensor outputs and JVP/VJP/gradient/HVP,
   optional Jacobian/Hessian or higher derivatives where supported, with
   explicit coordinates, shapes, domains, and numerical evidence when requested.
6. Reuse prepared plans in Rust or a binding, including separate workspaces per
   thread. Inspect capabilities, selected policy, plan diagnostics, unsupported
   operations, and reproducible benchmark/evidence metadata.

The deliverable is a packaged Rust library and stable Rust/Python interfaces;
R/Julia and other frontends are subsequent bindings to that same engine.
Lean is the authoritative specification/proof environment; the runtime is
precompiled Rust, not a dependency on Lean compilation for ordinary evaluation.
Portability, packaging and future frontends must be verified and measured before
being described as available. Start with Linux; test Windows/macOS explicitly.

## 3. Mathematical and coordinate conventions

For a fixed prepared program, write the smooth supported reference as
`f(x; d) : R^n -> R^m`, where `x` contains active input coordinates and
`d` holds inactive runtime data and fixed parameters of the plan. Let
`J = D_x f(x; d)`, input direction `v : R^n`, and output seed `w : R^m`.

| Request | Independent reference meaning | Shape |
|---|---|---|
| Value | f(x; d) | output shape, m flattened coordinates |
| JVP | J v | m |
| VJP | J^T w | n |
| Gradient | VJP with w = 1 for a scalar objective | n |
| Fixed-seed HVP | derivative w.r.t. x of J^T w along v | n |
| Variable-seed directional VJP | fixed-seed HVP plus J^T dw | n |
| Dense Jacobian | matrix with output rows and active-input columns | m × n |
| Dense Hessian | scalar-objective second derivatives | n × n |

These are specification targets, not claims of current support for arbitrary
tensors or nonsmooth functions. For discrete indices, predicates, branches,
singularities and extrema ties, specify inactivity, branch-local derivatives,
subgradient only if explicitly chosen, or rejection. Do not claim a classical
derivative at a nondifferentiable point. Distinguish a valid value-only
domain from a stricter derivative or certificate domain.

Preserve runtime input declaration order, distinguish scalar and width-one
vector, and document flattening and row-major or other explicit layouts.
The current facade uses compact active coordinates for directions and derivative
outputs, and full runtime coordinates for values (including inactive data).
A lower-level raw-word adapter may retain a zero-padded input-coordinate
projection; prove the mapping before exposing it as the compact API. Repeated
reads and shared inputs must accumulate every contribution. Constants have no
active coordinates. Multiple output seeds are one weighted pullback, not a
license to materialize a full Jacobian. Eager rejection of invalid dead nodes
is observable in current ordered paths: a rewrite may only remove work when
that policy permits it.

## 4. Compiler/runtime architecture

Keep one mathematical IR and coherent public facade, with explicit
lowering/refinement between each layer; avoid disconnected engines.

- **Specification**: Lean independent exact/rational and real semantics,
  shape/domain/admission/rejection, derivatives, operator algebra, error
  bounds and certificate definitions. Use Mathlib and pinned providers
  where needed. Existing exact Lean core remains usable without Mathlib.
- **Program and structure**: typed chronological SSA/DAG, scalar and structured
  nodes, precise output identity and shapes, control-flow regions when
  supported, static versus dynamic data, sparse dependency and activity
  information. Version the portable format and validate the parser/decoder.
- **Analysis and search**: discover CSE, fixed expressions, sparsity, dense,
  diagonal, triangular/block/band, CSR/CSC, low-rank/residual, Kronecker,
  Toeplitz and separable structure, repeated/pruned computation, algebraic
  families and alternative elimination orders. Extend GraphAtlas and
  constrained search; independently check proposals, do not trust a heuristic.
  Search is resource-bounded; when no superior admissible candidate exists,
  retain an eligible baseline or fail explicitly.
- **Scientific transformations**: fused distributions and GLMs, fixed-data
  and sufficient-statistics reductions, QR/compression, shared matrix solves,
  factorization reuse, stable log-domain formulas, implicit differentiation
  and ODE/quadrature adjoints. Proofs cover value and all applicable active
  arguments, domain/conditioning, error budgets and output coordinates.
- **Derivative planning**: elemental sparse linear maps and their transposes,
  forward/reverse/mixed mode, row/column coloring, arbitrary elimination and
  multi-output reuse. Prefer matrix-free JVP/VJP/HVP and structured operators;
  materialize dense matrices only when requested, within checked limits.
- **Native execution**: existing experimental Rust facade and V2/V3/V4 paths
  are the starting point. Converge via reviewed adapters rather than adding
  another executor. Validate tape extents, bounds, allocation, lifetimes,
  aliasing, repeated indices and chronological primal/reverse accumulation.
  Precompiled kernels and reusable workspaces; minimize allocations and
  memory traffic; distinguish preparation from repeated execution.
- **Numerical execution**: exact/checked/certified contracts are distinct from
  fast hardware policy. Specify representation and float modes, rounding,
  subnormal/zero/NaN/infinity, overflow/underflow, conditioning, error radii
  for values and derivatives, and fallback/rejection. Bind actual trace
  producers/consumers to the same execution. Never use a caller-supplied
  detached trace as proof of unrelated outputs.
- **Interfaces and performance**: versioned Rust API, safe C ABI/ownership and
  Python packaging, supported compiler importer features and capability
  queries; exact or high-precision reference tests. Add optimized SIMD,
  parallelism, optional BLAS/GPU/codegen only via explicit contracts and
  measurement. Hardware and library providers require a proof or a clearly
  excluded/trusted boundary.

Existing architecture/design documents ([ARCHITECTURE.md](../ARCHITECTURE.md),
[DECISIONS.md](../DECISIONS.md)) define the detailed implementation choices.
New designs must reconcile with them before changing the semantics.

## 5. Numerical and formal maturity

Use the repository's definitions in
[`maturity.json`](../research/verification/maturity.json). Track maturity per
operation *scope*: overload, backend, policy, precision, shape, activity,
output request, admission/rejection and trust boundary. Do not confuse these
levels with the historical verification ledger's evidence tiers.

| Level | Target | Minimum evidence |
|---|---|---|
| L0 | Specification | Independent function/relation, input/output types and shapes, domains, failure policy, supported/excluded scope |
| L1 | Derivative mathematics | Kernel-checked applicable value/derivative/branch identities, reviewed hypotheses |
| L2 | Numerical contract | Independently justified bounds or exact bit policy, rounding and exceptional behavior, proof of numerical assumptions |
| L3 | Executable reference or certificate | Executable reference/checker tied to mathematical model, independent fixtures and negative controls |
| L4 | Native refinement | Actual extracted/native source plus callers and result/error mapping; L0–L3 evidence; fresh pinned replay and lock/dependency closure; no unexpected axioms or unreviewed premises; independent regressions/mutations |
| L5 | Verified optimized implementation | Actual optimized path refines the declared policy, including resource/ordering/numerical contracts |
| L6 | Integrated and benchmarked | Verified path integrated through public interfaces/frontends, tested portability and reproducible fair performance comparisons |

L4 source refinement is not verification of arbitrary machine code, operating
system, hardware, runtime libraries or compiler. Explicitly record the
trusted computing base. If a boundary is not covered, the result must be
scoped accordingly, not relabeled complete. Exact, mathematical, rounded and
optimized results may differ under documented policies; no silent fallback or
reassociation, and no unspecified loosening of tolerance.

## 6. Implementation sequence and measurable gates

This sequence is a prioritized interpretation of the existing roadmap, not a
replacement for `ROADMAP.md` or the living obligation DAG. Workstreams with
independent subgoals can progress in parallel.

1. **Consolidate foundation / current campaign.** Validate the live scope,
   historical support and current candidate manifest; reproduce Closure 06–08
   dependencies and fix Closure 09 candidates. Move from preparation lemmas
   to actual extrema, selected-output and seeded AD adapter composition.
   Close shape, seed, activity, output and exact acceptance/rejection
   contracts before claiming full structured derivatives.
2. **Close common native boundaries.** Verify portable lowering/parser,
   scalar/structured builders, allocator, memory/scheduling, numerical
   providers and forward/reverse trace transport. Reuse these contracts
   across operations, avoiding per-operation duplicate proof engines.
3. **Expand operations and precision.** Add each missing reviewed overload
   and implementation with L0–L3 contracts, then actual L4 caller refinement.
   Prioritize existing supported binary64 paths; separately define and prove
   other precision/cast behavior. Cover matrix/tensor operators, reductions,
   stable elementary/special functions, probability kernels, transforms,
   solvers, quadrature and ODEs according to the obligation inventory.
4. **Complete production correspondence.** Connect staged modules to Rust
   public plans/workspaces and FFI/importers with explicit trust, error and
   ownership mappings; independently verify the integrated implementations.
   Perform reviewed lock migrations and scope registration. A passing staged
   component does not close a public path.
5. **Optimization after correctness.** Integrate verified transformations,
   fused normal/other distributions, fixed-data and QR/statistics,
   structured sparse/low-rank kernels, cache and memory optimization.
   Compare eligible plans using total cost (prepare + repeated execution),
   memory, requested derivative quantity and error budget. Prove equivalence
   under the selected numerical policy and measure actual improvements.
6. **Practical release and L6.** Stable API and packaging, interoperable
   language bindings, explicit supported frontend subsets, independent
   comparisons on PosteriorDB and representative scientific models against
   Stan/BridgeStan, JAX/PyTensor and relevant Rust AD engines. Reuse the
   native runtime in the Axiom family. Report compile/prepare time, warm
   and cold evaluation, gradient/HVP times, memory, accuracy and failures.
   Do not assert performance thresholds from noisy shared CI.

### Exit criteria

- The intended release scope is a reviewed finite set of supported
  interfaces/operations/policies and their precise exclusions. All scope
  obligations and discovered dependencies are reconciled; no IDs disappear
  just because a task or feature is difficult.
- Each advertised L4 path has fresh, source-bound proof and numerical
  evidence for actual native implementation and callers. Whole-library L4
  requires reviewed closure of *every* in-scope obligation, including common
  and public integration contracts, not only many passing individual lemmas.
  Existing atlas/promotion machinery may require a separately approved
  migration before registering whole-group maturity.
- No unsupported feature is represented as implemented or certified.
  Unsupported IR, malformed input, resource failure and conservative numeric
  rejection are observable, tested outcomes; safety is not traded for speed.
- Regression and negative/mutation checks pass against independent oracles;
  locks and theorem types match; all requested outputs map correctly. Run
  portability checks before packaging claims. L5/L6 claims additionally
  require native optimization refinement and reproducible benchmark evidence.
- End users can build/import, prepare, run repeatedly, request derivatives and
  inspect capability/error information through documented stable APIs without
  relying on the research workspace or manual proof-checking steps for
  ordinary evaluation.

No fixed number of theorems, no coverage percentage derived from overlapping
inventories, and no arbitrary date defines completion. Progress is reduction of
reviewed semantic and native correspondence gaps with usable functionality.
