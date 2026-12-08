# Round 47: typed scalar native V4 and reverse/arena contracts

## Scope

V4 is an experimental independent Rust API (`axiomad_v2::v4`), not a new
portable wire ABI or a replacement for the V3 vector-register engine. Its
reference fragment has real arithmetic (literal, copy, add, multiply, negate),
checked i64 addition, explicit i64-to-f64 conversion, Boolean negation,
bounded categorical indices and equality, and typed discrete selection.
Selection is eager in the native SSA tape: an invalid unused producer can
reject an evaluation. No real-dependent Boolean controls are admitted.
Only active real inputs receive returned continuous gradients. The integer
reference uses exact integers, whereas native addition is checked and the
cast can round. These differences are explicit native refinement obligations.

## Proofs

- `TypedGraphReverse` (7 named theorems): a typed cotangent environment,
  accumulated local pullbacks, arbitrary whole-tape reverse transposition,
  and the classical directional derivative using `TypedGraphDerivatives`.
  Discrete inputs are fixed along the differentiating curve. This covers
  shared operands and fixed-discrete selection, not the native machine.
- `ChronologicalArena` (13 named theorems): an independent last-expiration
  validator for typed single-cell allocations with inclusive event bounds;
  global pairwise nonaliasing, capacity bounds, and preservation of live
  logical register values through an admitted sequence of physical writes.
  The simulation assumes a valid event schedule and correct logical values
  supplied to the writes. It is not a native schedule extraction theorem.

All five cases in the fresh dependency closure passed strict compilation
and kernel audit (63 registered theorems: 20 new and 43 dependencies;
671 local declarations and 295 local theorem declarations). The audit
allows only `propext`, `Classical.choice`, and `Quot.sound`.

## Native design

An immutable `Plan` validates absolute SSA references, literal and input
categories, types and continuous activity. `Plan::workspace` creates typed
flat primal buffers, an active-real adjoint buffer and a result buffer.
Primal lifetime events are forward writes/reads at register IDs, output
read at n, reverse reads at 2*n-r. Multiplication retains the opposite
operand for each needed active adjoint; selection retains its Boolean
condition. A heap/free-list planner can reuse a slot strictly after its
last use. An independent linear chronological validator checks capacity
and disjoint live allocations before execution. Workspaces borrow their
exact immutable plan. All instructions are evaluated eagerly; active
adjoints are reset before the reverse pass. Finite arithmetic and integer
addition are checked; a failed call publishes no result. There is no
adjoint reuse, checkpoint replay, native HVP, native f32, wire importer,
SIMD or automatic fusion in V4 yet. V3's execution behavior is unchanged;
only a buffer-capacity diagnostic was added.

## Tests and measurement

The seven V4 integration tests include 160 deterministic randomized graphs
with both branch values (320 evaluations), full-register forward-mode
comparison, bit-identical packed/unpacked comparisons, alias accumulation,
invalid types and references, categorical domains, integer overflow and
lossy cast, signed zero, finite primal/overflowing reverse rejection,
recovery after failure, zero-allocation checks and independent concurrent
workspaces. The complete debug and release suites have 39 passing tests.
The allocator instrumentation counts Rust alloc/alloc_zeroed/realloc only.
The generated native layout fixture also passes the independent Lean
checker and manually enumerated access checks (19 positive and two
negative/alias checks). It is a concrete witness, not universal Rust proof.

The matched benchmark uses the fixed-scale regression target
`-0.5 * dot_self(y - X * beta)` with four unconstrained parameters, no
prior and no dropped-constant ambiguity. Compare vector-register V3,
V4 scalar packed/unpacked and actual BridgeStan 2.9 / Stan 2.40 `--O1`,
C++ `-O2`. Each size checks 64 deterministic parameter vectors before
nine rotated timing batches. Timing uses direct Rust/BridgeStan C calls,
not Python or parsing/preparation. Preparation times in the CSV exclude
construction of the input wire/SSA, but include native plan preparation;
Stan preparation includes library loading and JSON construction. No
machine timings from different workloads are combined.

| N | V3 us | V4 packed us | V4 unpacked us | Stan O1 us |
|---:|---:|---:|---:|---:|
| 100 | 1.0691 | 8.0089 | 8.1369 | 0.5427 |
| 1000 | 9.7418 | 88.0722 | 92.0523 | 3.2502 |
| 5000 | 47.9159 | 484.9140 | 420.6954 | 12.4881 |

V4 packed/unpacked values and gradients agreed bitwise. All V3/V4/Stan
comparisons passed the benchmark tolerance; maximum absolute differences
were 1.22782e-11 for value and 1.00045e-11 for gradient. All three Rust
paths allocated zero times across their measured warmed 64-call batches.
Stan allocations are not measured. Reserved workspace buffer bytes at
N=5000: V3 360336, V4 packed 640104, V4 unpacked 1080128. V4 plan vector
buffers occupy 11990600 bytes; V3 plan and total process memory are not
measured. Numeric buffer diagnostics exclude Vec headers and allocator
overhead. The scalar plan is slower and larger than vectorized V3. Reuse
is a workspace-space optimization, not a demonstrated speedup. The
benchmark is a correctness/performance baseline, not a fair claim of
algorithmic superiority or a comparison with previous regression models.

## Reproduction

From the repository root with pinned Lean/Mathlib:

```bash
lake build AxiomAD
python3 scripts/run_research_audit.py --mathlib ../mathlib4 \
    --output ../axiomad-round47-audit --case-filter round47 --jobs 2 --timeout 7200
cd research/runtime/rust
cargo test --offline
cargo test --offline --release
cargo clippy --offline --all-targets -- -D warnings
cargo run --offline --release --example v4_bench
```

The optional Linux BridgeStan comparison accepts an absolute path to the
compiled `research/runtime/fixtures/bench/v4_fixed_scale.stan` model:

```bash
cargo run --offline --release --example v4_bench -- /path/v4_fixed_scale_model.so
```

The executable checks Stan 2.40, `--O1`, parameter count and names. The
optional benchmark dynamic loader is isolated in the example, not in
V4. Without a model, Stan measurements are `NaN`. The native library
fixture can be generated with `cargo run --offline --example v4_layout_fixture`
and compiled by Lean with `ChronologicalArena.olean` and its dependencies
in `LEAN_PATH`. FloatSpec cache is unchanged and no vendor patch is needed.

## Next

Keep scalar V4 as a correctness reference. Introduce typed vector blocks
and bulk reverse kernels to avoid scalarizing matrices and reductions,
then compact metadata, optimize adjoint lifetimes, and bind actual native
lowering/schedule/rounded arithmetic to the verified reference. No new
native refinement level is claimed for any operation.
