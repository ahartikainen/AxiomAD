# AxiomAD development roadmap

The goal is a structure-first mathematical compiler, not a scalar tape with extra syntax. Maintain the exact Lean semantics, independent executable reference and precompiled Rust engine. See [status](STATUS.md), [verification](VERIFICATION.md), [architecture](ARCHITECTURE.md), [decisions](DECISIONS.md) and [benchmarks](BENCHMARKS.md). Historical plans remain in `docs/roadmap.md` and `research/mathlib/unified-compiler.md`.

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

## Next batch (in order)

1. Canonical portable grammar and checked parser/refinement for the V3 subset, including active coefficient staging and whole-program nonlinear lowering.
2. Expand native structured kernels: block/band/triangular, explicit broadcast/gather/scatter, dot and batched axes. Prove the exact interpreter and pullbacks and cross-check each kernel.
3. Reusable workspace and primal-only/reverse-only paths; eliminate dead values safely; measure allocation counts, logical slots and actual memory. Add structured replay/checkpoint scheduling.
4. Recognize richer fixed structure with checked certificates; compile mixed fixed/active graphs. Add arithmetic/conditioning gates and fallback before enabling automatic floating reassociation by default.
5. Benchmark vector kernels and SIMD on representative hardware; compare equal work and report preparation amortization. Retain scalar fallback. Only then extend multithreading and hardware dispatch.
6. Formal native numeric refinement, including verified bounds and independently checkable certificates; general Stan MIR lowering and independent log-density/gradient comparisons against Stan.

Every increment must specify semantics, reference implementation, proof scope, native implementation, negative/regression tests, measured performance and open obligations. Update STATUS.md rather than erase earlier limitations. No mandatory model-specific native compiler or Lean dependency in the eventual user-facing runtime.
