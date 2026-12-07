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
    | dense/diagonal/CSR axis actions
    | rank and Kronecker factors -> two smaller axis actions
    | unary/add/mul/sum/copy
    + forward value/JVP
    + seeded dual reverse: parameter and input pullbacks, derivatives
```

Lean remains a development/verification dependency, not a runtime dependency. V2 scalar Python (rational/float/interval) and Rust remain independent reference/compatibility paths. Native V3 keeps structured vector operations and does not expand explicit factors to dense matrices. Active coefficients remain shared scalar expressions; fixed coefficients are staged once. Explicit factor plans and opt-in recognized structures feed the same axis evaluator. Reverse accumulates all downstream contributions before processing a node. The V3 implementation retains the full primal tape and allocates vectors during execution; workspace planning, replay and memory refinement are subsequent work. `value_and_jvp` skips the reverse sweep. The external API is a research Rust `Prepared` object, not yet stable bindings or an installable Python package.
