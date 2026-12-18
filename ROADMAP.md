# AxiomAD development roadmap

The goal is a structure-first mathematical compiler, not a scalar tape with extra syntax. Maintain the exact Lean semantics, independent executable reference and precompiled Rust engine. See [status](STATUS.md), [verification](VERIFICATION.md), [architecture](ARCHITECTURE.md), [decisions](DECISIONS.md) and [benchmarks](BENCHMARKS.md). Historical plans remain in `docs/roadmap.md` and `research/mathlib/unified-compiler.md`.

The [product specification](docs/product-spec.md) consolidates the intended
user-facing product and release gates. [Agent tasks](research/agents/README.md)
provide bounded increments derived from the existing closure inventory. Neither
changes the registered proof scope.

## Ordered phases

| Phase | Deliverables | Dependency |
|---|---|---|
| 1. Foundation | reproducible audit; specification of shape, dependencies, domain, exact/float semantics and wire format | none |
| 2. Operators | dense, elementwise, reductions, broadcast/gather/scatter, diagonal, sparse CSR/CSC, triangular, block/band, low-rank/residual, Kronecker, Toeplitz, batched tensors and composition | 1 |
| 3. Compiler | fixed/active staging, automatic structure recognition, global CSE, algebraic normalization, variable introduction/elimination, optimal contractions, equality search, global decomposition, hardware/error-aware planning and persistent caches | 1-2 |
| 4. AD | structured JVP/VJP, mode selection, mixed mode, sparse Jacobian/coloring, HVP and sparse Hessian, higher derivatives, control flow, implicit differentiation and factorization | 1-3 |
| 5. Numerics | IEEE semantics, rounding bounds, outward intervals, special functions, stable distributions, conditioning, certified solves/Cholesky/QR/eigensolvers, mixed precision and fallback | throughout; required for certified rewrites |
| 6. Native performance | compact instructions, aligned buffers, workspace reuse, liveness, safe in-place and fused kernels, SIMD/runtime dispatch, threads, checkpoint scheduling, BLAS, optional codegen/GPU | 1-5, measured incrementally |
| 7. Correspondence | formal portable semantics and lowering; Lean-generated fixtures; differential, property and mutation tests; memory/index proofs; native refinement; small certificate checker | throughout; never infer proof from tests |
| 8. Frontends | general Stan MIR importer, overloads, constraints and Jacobians, loops/functions, transformed data/parameters, generated quantities, log-density API; then JAX, PyTensor, Python/Rust APIs | 1-7 |
| 9. Evaluation | operator and full-model comparisons, prep/run/memory, PosteriorDB, Stan/PyTorch/JAX/Enzyme, sampling, algorithm search/counterexamples and regression tracking | continuous |

## Round 11 batch

Steps 1-10 are recorded in STATUS.md. Native V3 remains experimental. A partial task is not promoted to complete merely because one theorem or a fixture passes.

## Round 12 batch (original priorities, see STATUS.md for scope)

1. Canonical portable grammar and checked parser/refinement for the V3 subset, including active coefficient staging and whole-program nonlinear lowering.
2. Expand native structured kernels: block/band/triangular, explicit broadcast/gather/scatter, dot and batched axes. Prove the exact interpreter and pullbacks and cross-check each kernel.
3. Reusable workspace and primal-only/reverse-only paths; eliminate dead values safely; measure allocation counts, logical slots and actual memory. Add structured replay/checkpoint scheduling.
4. Recognize richer fixed structure with checked certificates; compile mixed fixed/active graphs. Add arithmetic/conditioning gates and fallback before enabling automatic floating reassociation by default.
5. Benchmark vector kernels and SIMD on representative hardware; compare equal work and report preparation amortization. Retain scalar fallback. Only then extend multithreading and hardware dispatch.
6. Formal native numeric refinement, including verified bounds and independently checkable certificates; general Stan MIR lowering and independent log-density/gradient comparisons against Stan.

Every increment must specify semantics, reference implementation, proof scope, native implementation, negative/regression tests, measured performance and open obligations. Update STATUS.md rather than erase earlier limitations. No mandatory model-specific native compiler or Lean dependency in the eventual user-facing runtime.


## Next implementation order after round 12

1. Close the full portable grammar and active/nonlinear lowering proof gaps;
   add parser mutation/property tests and a native refinement strategy.
2. Add explicit gather/scatter/broadcast, reductions and general tensor axes;
   retain a shape-typed semantics for each. Extend the efficient structured
   interpreter and derivative contracts, including triangular solves.
3. Optimize allocation and liveness beyond full-tape workspaces, checkpoint
   adjoints/coefficient storage, then introduce reverse SIMD and batching.
4. Extend adaptive planning to V3 scalar/structured mixtures and a reusable
   hardware cost model; add independent candidate validation beyond one sample.
5. Improve conditioning-aware transformations and efficient rounding bounds,
   verify the numerical kernels and prove the checker implementation.
6. Expand the MIR importer one typed feature at a time (more constraints,
   indexing, loops, transformed data, user functions and distributions).
   Compare unconstrained log densities, gradients and HVPs against actual Stan.
7. Introduce stable Python/Rust APIs and end-to-end PosteriorDB and sampler
   benchmarks only once their required semantic subsets are supported.

## Remaining integration order after round 13

1. Establish canonical portable grammar, verified complete lowering and a
   native refinement strategy including FFI ownership, indexing and numeric
   conversions. Preserve negative tests and independent exact oracle.
2. Implement gradient-only and primal-only native bindings; fuse eligible
   kernels, optimize coefficient/adjoint storage and checkpoint planning.
   Extend tensor axes/reductions and structured solver contracts.
3. Implement global scalar/structured subgraph planning, contraction search,
   safe algebraic rewrites and persistent preparation. Do not equate finite
   calibration agreement with a proof over all inputs.
4. Extend certified numerical execution: efficient outward rounding,
   verified IEEE and transcendental contracts, conditioning-aware selection,
   Cholesky/QR and eigen algorithms. Keep Ordered default.
5. Expand pinned MIR semantics incrementally: user functions, dynamic loops
   and indexing, transformed data, all constraints/Jacobians and relevant
   overloads. Run BridgeStan harness on supported models, then widen to full
   PosteriorDB with explicit unsupported reporting.
6. Package Python/Rust APIs for multiple operating systems; integrate the
   scalar target with numba-samplers and measure full inference (including
   correctness, ESS/time and memory). Extend JAX/PyTensor frontends after
   core semantics are stable. Add threading/GPU only with measured need.

These are open work items, not completion claims. Maintain one implementation
and promote research proofs only at their actual semantic scope.

## Round 14 performance-driven order

With full/proportional target modes and a first-order path in place, the
measured large-N bottleneck is the separate observation-wise vector primitives.
Prioritize: (1) fused vector normal/lognormal/etc. kernels and their exact AD
contracts, (2) fixed-data staging and safe dead-constant elimination, (3)
QR/sufficient-statistics recognition with explicit numerical policies and
fallback, (4) typed portable/parser/first-order machine refinement, (5) wider
Stan frontend/overload and optimized Stan comparisons. Continue the larger
IEEE, factorization, graph optimizer and cross-platform roadmap in parallel
with bounded, tested increments. Do not equate exact-real proofs with machine
correctness or disable domain checks to gain speed.

## After rounds 113–115

The exact direct raw-word scope now includes bounded atomic fixed-seed
matrix-vector output, two-row arithmetic value/JVP composition, and
active-cotangent coordinate directional pullbacks. Extend next to:

1. Atomic whole-array active-seed pullbacks and output assembly.
2. Chronological scalar/structured SSA admission and shared forward/reverse
   schedules, including multiple outputs and repeated operands.
3. Verified seed and seed-direction generation for composed nonlinear
   objectives, then integrated HVP correspondence.
4. General rounded execution and error bounds, followed by public V3/V4
   lowering and workspace correspondence.

Retain distinct scope locks and do not infer whole-group L4 from these
local refinements.

## After rounds 116-120

Rounds 116 and 117 close bounded atomic active-seed materialization and
exact scalar forward SSA value/JVP. The three following implementation
stages are experimental until their formal obligations are discharged:

1. Round 118: prove reverse step, repeated-operand accumulation,
   descending sweep admission/termination and atomic forward/reverse policy.
2. Round 119: connect that reverse recurrence and its directional
   derivative to the classical scalar SSA gradient/HVP (including dead
   nodes, repeated operands and shared inputs).
3. Round 120: prove row-leaf construction, seed extraction, shape guards
   and output assembly for the nonlinear matrix-vector wrapper; combine
   the classical seed provenance with the round 116 coordinate contracts.
4. Round 121 onward: only after these, general rounded execution contracts,
   wider opcodes, multiple outputs, and public V3/V4 correspondence.
