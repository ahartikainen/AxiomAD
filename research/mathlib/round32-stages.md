# Ordered development stages after round 32

No entire stage is closed in this increment. Stage 1 and stage 2 progressed in
parallel only in the sense that their independent reference proofs and checker
were developed in the same patch. Stage 3+ were not started; this keeps the
existing runtime verification path stable while the earlier gates are closed.

| Stage | Target | Status and next gate |
|---|---|---|
| 1 | Finish high-priority gamma/beta/numerical reference proofs | Partial: Gamma/log-Gamma and signed nonpole polygamma interval jet soundness established. Next prove incomplete gamma/beta adaptive joint-jet convergence, inverse beta, remaining precision and boundary semantics. |
| 2 | Verify all seven Rust unary primitives | Partial: 7/7 exact mathematical contracts and independent result checkers; actual V2/V3/first-order trace validation passed. Next prove faithful source-level refinement of both Rust unary implementations and numerical error/rejection contracts; address wider ranges/exceptional cases. |
| 3 | Verify eight structured instructions | Open: Linear, Unary lifting, Add, Mul, Sum, Gather, Scatter, Solve. Verify shapes, layouts, repeated indices and derivatives for all representations. Reuse unary checker. |
| 4 | Verify native reverse and mixed executor | Open: link actual forward/reverse/seeded HVP graph to reference traces, workspace reset, reachability, aliasing and repeated writes. |
| 5 | Verify portable IR parser and compiler transformations | Open: all V2/V3 productions, lowering, shape validation, cache/dependency analysis, guard and target preservation. |
| 6 | End-to-end floating-point error certificates | Partial existing local research; new checker validates local outputs but does not propagate all graph errors or prove IEEE rounding. |
| 7 | Integrate fused normal incl HVP | Open: automatic guarded lowering, native HVP implementation, correspondence and tests. Existing explicit value/gradient prototype unchanged. |
| 8 | Sufficient statistics and QR | Open: automatic recognition and production factorization/error admission and fallback. |
| 9 | Native probability distributions and special functions | Open: add complete domain/derivative/numerical/native contracts per operation and overload. |
| 10 | Benchmarks against optimized Stan | Open: matched targets, dimensions, warmup, precision, hardware and sampling metrics; round-14 baseline not rerun. |
| 11 | Serial/SIMD/multicore/GPU optimization | Open: eligible backends only after correctness; performance, memory, race freedom, scheduling and numerical reduction checks. |

The earlier 72-package backlog remains in round31-backlog.md, with round-32
updates for B09/C05/B11, D02, G03 and H01 in round32-proof-gates.md and the new
registry. Do not equate 112 added registrations with 112 closed work packages
or an end-to-end verified Rust engine.
