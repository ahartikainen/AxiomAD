# Native benchmark ledger

## Round 11: structured V3

Reproduce from the repository root:

```sh
cargo run --locked --offline --release --example structured_bench --manifest-path research/runtime/rust/Cargo.toml
```

Linux x86_64, AMD EPYC 9V74, Rust 1.100.1, one execution thread. Diagnostic benchmark in the shared execution environment, not a controlled hardware study. Median of three preparations and seven warm timing batches, allocation included. Each run produces all six result vectors (value, JVP, parameter/input pullbacks and differentiated pullbacks); no process launches in timed execution. Prepared `Ordered` and `Reassociate` use identical inputs. Exact or near-exact reference results are checked before timing using absolute 1e-8 plus relative 1e-9 tolerance. Raw CSV and toolchain details accompany the validation archive.

| Operator | Size | Scalar prep ms | Ordered prep ms | Auto prep ms | Scalar us | Ordered us | Auto us | Scalar/auto |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| dense | 128 | 22.609 | 1.482 | 2.550 | 260.965 | 177.927 | 183.014 | 1.43x |
| diagonal | 192 | 10.871 | 2.889 | 2.985 | 241.944 | 301.878 | 15.376 | 15.73x |
| sparse | 192 | 8.833 | 2.881 | 4.537 | 276.114 | 300.222 | 18.388 | 15.02x |
| rank2 | 192 | 5.888 | 3.106 | 4.391 | 64.267 | 326.707 | 20.635 | 3.11x |
| kronecker | 144 | 3.957 | 1.635 | 2.265 | 176.422 | 170.740 | 28.393 | 6.21x |
| mixed | 160 | 4.113 | 2.048 | 2.605 | 25.968 | 210.826 | 29.529 | 0.88x |

| Operator | Ordered coefficients | Auto coefficients | Ordered terms | Auto terms |
|---|---:|---:|---:|---:|
| dense | 16512 | 16512 | 16512 | 16512 |
| diagonal | 37056 | 384 | 37056 | 384 |
| sparse | 37056 | 768 | 37056 | 768 |
| rank2 | 37056 | 960 | 37056 | 960 |
| kronecker | 20880 | 432 | 20880 | 3600 |
| mixed | 25760 | 640 | 25760 | 640 |

Automatic recognition succeeds for the diagonal, sparse, rank-2, Kronecker and mixed fixtures. The dense fixture remains dense. The mixed fixture is slower than V2 in this run because the scalar DAG already shares repeated subexpressions; it is much faster than the ordered dense vector path. Future planning should consider both strategies. No universal speedup, formal cost optimality, or memory-byte measurement follows from these numbers. Factor counts include all stored matrix coefficient occurrences and the final reduction; term counts count logical matrix terms, not processor instructions. A separate native regression executes a 10000 by 12000 explicit rank-one operator with 22000 stored factors and no dense materialization. No peak RSS or throughput is claimed for that regression.

Timing is not a CI correctness threshold. Manual workflow dispatch publishes a fresh CSV for future comparisons. Real Stan/PyTorch/JAX native comparisons, representative data, allocation counts, RSS and multiple hardware architectures remain open. See previous round reports for scalar/Python research results.
