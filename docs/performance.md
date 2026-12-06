# Performance methodology

The first release is correctness-first and uses exact arithmetic. It is not a
benchmark against Stan, JAX or Rust and does not yet include SIMD or GPU code.

## Initial measurements

Native executable, Linux x86-64, Lean 4.36.0, 50 changing inputs per size. The
workload computes a sum of squares with a shared array-based forward/reverse
trace. Preparation is outside the timed region; each evaluation includes the
current workspace allocation and a scalar checksum. Inputs vary between
iterations to avoid hoisting an identical pure evaluation out of the loop.

| Inputs | DAG instructions | Mean value + gradient | Checksum |
| ---: | ---: | ---: | ---: |
| 1,000 | 2,001 | 214,231 ns | 200944 |
| 4,000 | 8,001 | 826,021 ns | 800944 |

These are one local run in a virtualized environment; the near-linear scaling
is illustrative and is not a promised throughput. The benchmark executable
validates the initial answer before timing. The CI smoke test has no absolute
latency gate.

```sh
lake exe axiomad-bench 1000 200
```

The demo gives a separate exact operation-count example: three outputs of
`a_i*b+a_i*c` use nine raw instructions or four after factorization and CSE.
The unit-cost planner chooses four; it retains the original graph when the
rewrite introduces more instructions (e.g. rewriting a shared `t+t` to `2*t`
adds a constant register).

## Performance work to prioritize

1. Workspace reuse, compact instruction/row storage and eliminating allocation
   in the hot loop. Prove refinement against the current array semantics.
2. Graph-native certificate checking; avoid expanding shared expression trees.
3. Exact sparse analysis, coloring, operator factorization, blocked and
   mixed-mode elimination. Add region-level cost models.
4. Static-data specialization and cross-output CSE/fusion, retaining expensive
   intermediates only when memory traffic permits.
5. Rust interpreter with stable C ABI, SIMD and hardware dispatch; compare
   against the same graphs before adding native specialization.
6. Float64 accuracy/error budgets and external model benchmarks, reporting
   warmup, compilation, allocation, value/gradient latency, memory, and
   numerical agreement separately.
