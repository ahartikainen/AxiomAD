# Round 48: shaped bulk V4 and explicit fused fixed normal

## Scope and plan design

The new `axiomad_v2::v4_bulk` module is separate from scalar typed V4 and
structured V3. It admits real scalars and nonempty real vectors, equal-shape
add/sub/mul, explicit scalar scaling, sum, negative half squared norm,
fixed row-major matvec and an explicit fixed unit-scale normal operator.
Matrices and observations are immutable plan data. The normal target is
`-0.5 * sum((X*beta-y)^2)`; the additive normalizer is omitted. No active
matrix coefficients, unknown scale, automatic fusion, generic V4 importer,
native HVP, mixed precision, or general SIMD implementation is introduced.
The shaped and discrete scalar APIs are not unified yet.

The immutable plan holds one forward record per operation, a pruned reverse
schedule and adjoint initialization records. Logical SSA widths, shapes,
references, finite data and total logical cells are checked during admission.
Forward events are absolute register IDs; output read/seed is n; reverse
for r is 2*n-r; gradient export is 2*n+1. Both primal and adjoint lifetimes
are inclusive. Adjoints are allocated only for active ancestors of the
selected output; active but disconnected inputs export zero. Variable-size
first-fit packing merges adjacent expired ranges, with a separate per-cell
chronological validator of every planned span. Workspace borrows the exact
plan. Each new adjoint lifetime is cleared once before contributions, and
operand aliases accumulate twice rather than overwrite. Diagnostic layout
certificates are returned by `prepare_with_layout` only when requested;
the normal plan drops them. All forward producers are evaluated eagerly.
Fused local scores have a separate small workspace (not lifetime-packed).

Slice splitting preserves safe Rust borrowing. Fixed matrix widths 1, 2,
3, 4 and 8 dispatch once per kernel to const-generic loops; other widths
use a generic fallback. There is no explicit FMA/reassociation or fast-math
setting. Local fused score accumulation has a different floating-point
schedule than generic reverse execution. Finite checks are applied to each
produced buffer and each reverse destination after its update. A failed
call publishes no result; a fresh call overwrites primals, score storage
and initializes every live adjoint. The fused operator may reject a
nonfinite local score even if subsequent multiplication by an adjoint
could otherwise yield a finite derivative; no claim of identical domain
admission to V3/Stan is made. Rust/LLVM correspondence remains open.

## Proofs

- `BulkVectorContracts`: 11 exact-real/field theorems, covering row-major
  index bounds, matrix transpose pairing, lane-wise add/sub/mul, scalar
  scale, sum, half-norm derivative, fixed matvec derivative, and fixed
  normal gradient and score tangent (HVP). These are local mathematical
  contracts, not a proof of native arithmetic or whole shaped AD execution.
- `BulkArenaContracts`: 11 theorems relating inclusive and half-open block
  lifetimes, disjointness of simultaneously live blocks, preservation by
  writes/clears/accumulation, ordered contribution folding and independence
  from previously stored values after clearing a reused block.

Fresh strict audit: 3/3 cases, 37 listed theorems (22 new and 15 historical
arena dependencies), 168 local declarations, 85 local theorem declarations,
no unexpected axioms. The native layout fixture checks actual exported
primal/adjoint layout certificates and independently enumerated accesses
for a particular mixed scalar/vector graph. It also rejects a deliberately
overlapping block pair. This is not a universal proof of Rust scheduling.

## Tests

46 native tests pass in debug and release (seven new). The new tests cover
shape/resource rejection, shared and repeated operands, active scalar
scaling, disconnected gradients, early or inactive output, forward and
reverse overflow recovery, zero allocation checks and packed/unpacked
bitwise equality. 512 randomized shaped DAG evaluations (32 graphs by
16 parameter vectors) are compared to an independent dense forward AD
oracle; 768 dense regression evaluations (four row counts by six widths
by 32 points) compare fused and expanded paths with an analytic gradient.
All five Rust paths in the benchmark have zero tracked alloc/alloc_zeroed/
realloc calls in warmed batches. C++ allocations are not measured.

## Matched performance benchmark

Same Round 47 fixed-scale regression fixture; four parameters, 64 input
vectors per size, nine rotated batches, single-thread direct native calls.
Stan 2.40.0/BridgeStan 2.9.0, stanc --O1, C++ -O2. No sufficient-statistic
compression, prior or hidden normalizer. Both V4 bulk and fused paths are
explicitly constructed by the benchmark; V3 and Stan model are unchanged.
Measured medians in us (see bench-final.csv in validation archive):

| N | V3 | V4 scalar packed | V4 bulk | V4 fused | Stan O1 |
|---:|---:|---:|---:|---:|---:|
| 100 | 1.0451 | 7.5716 | 0.7096 | 0.2141 | 0.4826 |
| 1000 | 8.9622 | 77.0640 | 6.4286 | 1.6446 | 2.8289 |
| 5000 | 44.2762 | 410.6462 | 32.3746 | 8.2161 | 12.5757 |

All 192 matched points passed numerical tolerances; maximum absolute
value/gradient differences across engines were 1.22782e-11/1.00045e-11.
At N=5000, reserved buffer bytes: V3 360336, scalar V4 packed 640104,
bulk 200072, fused 144. Scalar plan metadata (including embedded constants)
11990600 bytes, bulk metadata 1088, fused metadata 376, and each new plan
stores 200000 bytes of immutable numeric data. The buffers do not include
plan data, Vec headers, allocator overhead or total RSS; no Stan memory
measurement. Fused workspace scales with coefficient count, not rows.
At this width the fused kernel outperformed optimized Stan 1.53--2.25x;
this is one explicit matched kernel only, not a general performance claim.
Generic bulk remains slower than Stan at these sizes.

## Reproduction

```sh
lake build AxiomAD
python3 scripts/run_research_audit.py --mathlib ../mathlib4 \
    --output ../axiomad-round48-audit --case-filter round48 --jobs 2 --timeout 7200
cd research/runtime/rust
cargo test --locked --offline
cargo test --locked --offline --release
cargo clippy --locked --offline --all-targets -- -D warnings
cargo run --locked --offline --release --example v4_bench
# Optional Linux comparison: use the same Round 47 compiled Stan fixture.
cargo run --locked --offline --release --example v4_bench -- /path/v4_fixed_scale_model.so
```

Generate the independent layout fixture from the repository root:

```sh
work=$(mktemp -d)
lean -o "$work/TypedArenaContracts.olean" research/mathlib/cases/TypedArenaContracts.lean
LEAN_PATH="$work" lean -o "$work/BulkArenaContracts.olean" research/mathlib/cases/BulkArenaContracts.lean
cargo run --quiet --locked --offline --manifest-path research/runtime/rust/Cargo.toml \
  --example v4_bulk_layout_fixture > "$work/NativeBulkLayout.lean"
LEAN_PATH="$work" lean -DwarningAsError=true "$work/NativeBulkLayout.lean"
```

Next: bind actual shaped reverse schedule to the reference, implement
HVPs on the same arenas, generalize fused likelihoods (active scale,
Bernoulli-logit, Poisson), add stable data-only compression with admission
and automatic fusion. Keep scalar and generic paths as independent oracles.
FloatSpec and its cache are unchanged; no new native refinement promotion.

A final-source rerun after adding the diagnostic layout API confirmed fused
medians 0.2141, 1.6446 and 8.0170 us, versus Stan 0.4824, 2.7688 and
12.3758 us. See `bench-recheck.csv`; allocation and accuracy results agree
with the earlier run. The two timing runs are separate observations.
