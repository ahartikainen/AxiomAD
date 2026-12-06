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

## Structure-first optimization in v0.2.0

One native Linux x86-64 run of `lake exe axiomad-structure-bench 64 1000`:

| Family | Arithmetic ops, before/after | Depth, before/after | Value + VJP, before/after | Preparation |
| --- | ---: | ---: | ---: | ---: |
| All except one | 2077 / 191 | 62 / 7 | 263.073 / 26.621 us | 42.159 ms |
| Overlapping windows | 1023 / 127 | 31 / 64 | 130.682 / 27.894 us | 12.088 ms |
| Reduction chain | 63 / 63 | 63 / 6 | 9.413 / 9.378 us | 0.825 ms |

Each measurement averages 1,000 exact integer evaluations, including workspace
allocation and checksum but excluding graph preparation. These are local
measurements, not guarantees of wall-clock speedup. Prefix sums reduce total
work at the expense of dependency depth; balancing a reduction mainly exposes
parallelism, not faster serial execution. No parallel runtime is claimed.

Offline `lake exe axiomad-atlas 2 5 1000000 atlas.json` examined 1,000,000
terminal candidates, including dead circuits, with 52,139 live certified
circuits. It retained 3,787 nondominated alternatives in 3,688 equivalence
classes. The resulting 818,528-byte JSON archive was reloaded and re-indexed.
This run reached the candidate budget, not exhaustive five-instruction
coverage. Counts and timings depend on enumeration and certificate limits.

## Performance work to prioritize

1. Workspace reuse, compact instruction/row storage and eliminating allocation
   in the hot loop. Prove refinement against the current array semantics.
2. Improve the existing graph-native certificate checker, including compact
   representations for high-degree or large polynomial expressions.
3. Exact sparse analysis, coloring, operator factorization, blocked and
   mixed-mode elimination. Add region-level cost models.
4. Static-data specialization and cross-output CSE/fusion, retaining expensive
   intermediates only when memory traffic permits.
5. Rust interpreter with stable C ABI, SIMD and hardware dispatch; compare
   against the same graphs before adding native specialization.
6. Float64 accuracy/error budgets and external model benchmarks, reporting
   warmup, compilation, allocation, value/gradient latency, memory, and
   numerical agreement separately.
