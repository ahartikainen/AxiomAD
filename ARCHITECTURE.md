# Current architecture

See [structured IR](docs/structured-ir.md) for wire and native API details; [historical core architecture](docs/architecture.md) for the exact graph library.

```text
exact Lean graph / Mathlib typed operator compiler
    | exact semantics, certified fixed plans, AD contracts
    | partial typed wire exporter (full lowering still open)
portable V2/V3 vector program + fixed data
    | checked shapes, addresses, resource limits
    | stage fixed coeffs, share active scalar coeff DAG
    | optional bounded checked structure search
prepared Rust vector-register DAG
    | dense/diagonal/CSR/packed-row/batched axis actions
    | rank and Kronecker factors -> two smaller axis actions
    | unary/add/mul/sum/copy
    + forward value/JVP
    + seeded dual reverse: parameter and input pullbacks, derivatives
```

Lean remains a development/verification dependency, not a runtime dependency. V2 scalar Python (rational/float/interval) and Rust remain independent reference/compatibility paths. Native V3 keeps structured vector operations and does not expand explicit factors to dense matrices. Active coefficients remain shared scalar expressions; fixed coefficients are staged once. Explicit factor plans and opt-in recognized structures feed the same axis evaluator. Reverse accumulates all downstream contributions before processing a node. V3 full-tape execution uses a reusable `Workspace` with borrowed result buffers. `value_and_jvp` uses forward liveness and skips the reverse sweep. `run_checkpointed` saves live block frontiers and replays blocks. AVX2 accelerates independent forward lanes with a scalar fallback. The external API is a research Rust `Prepared` object, not yet stable bindings or an installable Python package.


Round 12 also adds an opt-in adaptive execution selector for eligible scalar V2
and vector plans, and an independent Python interval oracle for pointwise native
result acceptance. The selector is not a numerical certificate. A separate
bounded stanc3 MIR importer produces V3 wire plus fixed data and ordered
unconstrained parameter names. It is not a general Stan compiler yet.

Round 13 extends V3 with checked gather, scatter-add, broadcast, and packed
triangular solves. The reverse solver propagates cotangents via a transpose
solve and active coefficient contributions rather than a dense inverse. Reverse
matrix actions share the independent-lane SIMD dispatch. Eligible ordered V3
plans may be expanded to bounded scalar candidates; solves are explicitly
excluded from this expansion. Calibration can use several parameter/input
points, not merely one. It is not global subgraph planning or certification.

The Rust cdylib exposes a versioned C ABI. Python `PreparedNative` owns a
prepared handle, reusable native workspace, and staging buffers. It returns
owned result tuples, serializes calls on the same handle and exposes scalar
log-density/gradient and HVP methods; these currently compute the full six
vectors. The MIR importer remains a separate bounded frontend.
