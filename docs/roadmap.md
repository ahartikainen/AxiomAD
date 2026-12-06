# Research roadmap

AxiomAD is intentionally independent from samplers and modeling frontends.
Each stage should add formal contracts, executable tests and measurements
before claiming performance or verification.

| Milestone | Target and acceptance criteria |
| --- | --- |
| 0.1 Exact core (complete) | Shared DAG, formal polynomial JVP/VJP, verified rewriting and array refinement, portable execution. |
| 0.2 GraphAtlas (current) | Graph-native polynomial certificates, bounded atlas and cut search, shared/residual/interval/factor families, verified arbitrary elimination and array refinement. Remaining: local compositional certificates beyond polynomial budgets, canonical graph-isomorphism keys and generalized theorem synthesis. |
| 0.3 Mathematical operator algebra | Tensor/shape IR; diagonal, block, low-rank, sparse and Kronecker operators; prove operator composition and transpose. Graph coloring and mixed-mode elimination; exact small-graph optimizer as oracle. |
| 0.4 Recognition and reformulation | Verified model registry and automatic recognizers; pairwise-to-moments, affine/quadratic, separability, reusable matrix factorizations; compare equivalent candidates. Integrate partial evaluation and safe caching. |
| 0.5 Calculus bridge | Pin Mathlib; bridge the polynomial derivative to real `HasFDerivAt`; add division and transcendental primitives with domain hypotheses; formally check differentiability conditions. |
| 0.6 Structured control flow | Static/dynamic regions, guards, branch boundary semantics, loops, checkpointing and memory schedules; ensure runtime values need no native recompilation. |
| 0.7 Numerical specification | IEEE 754 model, stable kernels, exceptional values, FMA/reduction policy, error bounds and high-precision reference tests. Keep mathematical and floating-point rewrites distinct. |
| 0.8 Rust reference runtime | Implement portable interpreter and array workspace, then prove refinement or generate verified code. Stable C ABI; Rust, Python, R, Julia bindings. No native compiler needed for supported programs. |
| 0.9 Performance | Precompiled kernels, contiguous memory, vectorized forward/reverse, sparse scheduling, SIMD and multithreading. Native specialization optional; profile initialization versus repeated work. |
| 0.10 Scientific primitives | Probability log densities, parameter constraints, linear solves, Cholesky/QR, implicit differentiation, ODE adjoints, higher-order sparse derivatives. |
| 0.11 Frontends | PyTensor/PyMC, stanc3/Stan, Jaxpr and selected StableHLO; specify supported subset, semantics, log-Jacobians and importer validation. |
| 0.12 Benchmark integration | Stan/BridgeStan, JAX, PyTensor, Rust AD libraries, PosteriorDB and independently generated graphs; benchmark accuracy, prepare time, runtime and memory. |

## Long-term research questions

- Can a single operator/constraint IR express forward, reverse, mixed and
  implicit AD as linear-system application/elimination strategies?
- Can structural analysis discover families with better algorithms after a
  change of representation, including lifting, symmetry and factorization?
- Can an optimizer create shared expressions jointly across value, gradient,
  Hessian-vector and other outputs, with a proof-checked equivalence search?
- Can sparse, dynamic and static regions interoperate with a fixed portable
  instruction set and runtime guards?
- Which numerical properties are preserved by algebraic transformations and
  which require a separate stable implementation or explicit error bound?

Optimization completeness and global optimality are not promised. The planner
should search untrusted alternatives and accept only plans that satisfy the
mathematical contract; heuristic failure should leave a correct fallback.
