# Round 50: opt-in normal fusion and augmented QR

## Interface and scope

`v4_bulk::Plan::prepare_optimized(inputs, ops, output, reuse, options)`
first admits the original graph and returns the plan and an optimization
report. `OptimizationOptions::default()` enables fixed-normal pattern
recognition only. Ordinary `Plan::prepare` is unchanged. Set
`normal_gram_tolerance: Some(tolerance)` to request preparation-time QR
compression. The tolerance is finite, nonnegative, and an absolute bound
on *each* entry of the augmented Gram matrix, not an end-to-end output
or derivative tolerance.

The matcher handles both signs of `MatVec - Constant` feeding
`NegHalfSquaredNorm`. All three removed vector registers must have a
single use, including output references and uses in otherwise dead code.
The original plan is retained while preparing and admitting the new one.
If rewritten preparation fails, the optimizer returns the baseline and
clears the accepted transformations. The original graph is not silently
relaxed to admit invalid shapes or references. Exact-real graph meaning
is preserved by the local rewrite, but machine rounding order and failure
behavior may differ (e.g. overflow of a removed intermediate). These are
opt-in numerical transformations, not an IEEE bitwise equivalence claim.

For fixed-design normal and normal with active log scale, streaming Givens
QR acts on [X,y], retaining p+1 rows, including the final residual row.
No division by a matrix diagonal or full-rank assumption is required.
Evaluation remains a sum of squares in the factorized representation,
not the cancellation-prone expanded Gram polynomial. For unknown scale,
subtract `(original_rows-factor_rows)*log_scale` using existing scalar
instructions. This preserves the original normalizer's parameter-dependent
term, its gradient, and its HVP. The fixed additive normalizer conventions
remain unchanged. The optimization is limited to 32 coefficient columns,
more rows than factor width, and 20 million row/width-squared work units
per factor; the original resource and shape checks also apply.

The reported factor data are the exact binary64 values copied into the
prepared plan (apart from the scalar count compensation). The admission
routine compares each original and factor augmented Gram entry using
outward interval multiplication, addition and subtraction, and rejects
nonfinite enclosures and budget violations. These operations rely on
binary64 RNE and gradual underflow; the native interval arithmetic has
not been universally refined against FloatSpec. There is no runtime
parameter-box gate and no automatic HMC error guarantee. The local
compression bound grows with parameter magnitude, scale and HVP direction.
Factorization and checking both take O(n p^2) preparation time, and only
O(p^2) factor scratch; the admitted plan retains O(p^2) fixed data for
these normal kernels. Peak preparation storage also includes the original
plan and data. A factor report contains a separate diagnostic factor copy;
it is not part of the execution workspace. Each warmed evaluation takes
O(p^2) rather than O(n p), when compression is accepted.

## Mathematical contracts and independent check

`AugmentedQrContracts` proves 23 named theorems: Givens pair-inner and
norm preservation; Gram symmetry, action, bilinear and residual identities;
entrywise budgets for Gram action, bilinear forms and residual norms;
count compensation and its derivative; fixed and active-scale score and
HVP error bounds; real-order interval enclosure lemmas; residual sign
symmetry. The native optimizer's single-use check and complete machine
rounding schedules are not universal formal proofs.

For x=(beta,-1), d=(v,0), w=exp(-2*log_scale), and a uniform augmented
Gram discrepancy bound eps, the mathematical compression-only local bounds
are: RSS <= eps*||x||_1^2; target <= w/2*eps*||x||_1^2; each beta score <=
w*eps*||x||_1; scale score <= w*eps*||x||_1^2; each beta HVP component <=
w*eps*||d||_1 + 2*w*|ds|*eps*||x||_1; scale HVP <=
2*w*eps*||d||_1*||x||_1 + 2*w*|ds|*eps*||x||_1^2. The count term cancels.
These exclude evaluation roundoff, errors in exp, and propagation through
other graph nodes. The existing round49 exact derivative contracts supply
the local normal scores and HVP formulas.

`v4_qr_certificate` exports original and compressed data and the reported
bound as binary64 bit words. `scripts/check_qr_certificate.py` independently
calculates each augmented Gram entry using exact Python Fractions, without
assuming QR is correct or reusing the Rust interval arithmetic. This checks
concrete represented factors and budgets, not universal code correctness
or external dataset provenance. The six checker tests include corruption
of the factor/tail, subnormals, malformed dimensions and invalid bounds.

## Matched benchmarks

Reuse Round 49's exact Stan 2.40 / BridgeStan 2.9 model libraries, stanc --O1,
C++ -O2 and -O3, and a distinct -O3 nested-AD build. No new Stan compilation
was needed; hashes and original compile logs are included in validation.
The existing benchmark now additionally runs accepted QR plans for both
normal families. Fixed normal starts from a genuinely unfused graph and
uses the automatic matcher. Timing uses 64 parameter vectors, nine rotated
repetitions, at least 64 passes per compressed batch. The preparation times
are single measurements and include baseline admission, QR and the
certificate. They are separate from warmed evaluation time. Both QR
variants pass value/gradient/HVP comparisons with their uncompressed V4
reference at 384 parameter/direction points. All 768 previous matched Stan
points pass. The final same-factor control supplies the same QR data to
Stan -O3. For unknown scale, the linear original-count correction is
applied outside BridgeStan and included in timing; its HVP is zero. This
is not an automatically optimized Stan importer. HVP comparison returns
value, gradient and H*v; the Stan API needs a separate gradient call.

Final same-factor run at N=5000, p=4, median microseconds:

| Target | Direct V4 gradient | V4 QR gradient | Stan O3 original gradient | Stan O3 QR gradient | V4 QR value/grad/HVP | Stan O3 QR value/grad/HVP |
|---|---:|---:|---:|---:|---:|---:|
| Fixed normal | 8.2298 | 0.0646 | 12.7384 | 0.2588 | 0.0935 | 1.1116 |
| Normal log scale | 13.9065 | 0.1509 | 12.2646 | 0.3464 | 0.2415 | 2.1472 |

At N=5000 the factor data are 200 bytes (208 including count correction
for active normal), versus 200000 original data bytes. Gradient/mixed
workspace reserved bytes are 144/352 (fixed), 184/448 (active scale).
Plan metadata is 392/1216 bytes respectively. No warmed Rust heap calls
were observed. These numbers exclude allocator and object overhead, and
do not measure Stan's memory. The Gram enclosure bound at N=5000 is
6.734808267e-10 (budget 1e-8). Max observed absolute direct-vs-compressed
value/gradient/HVP differences in active normal at N=5000 are
5.275069270e-11 / 1.309672371e-10 / 3.055902198e-10. The results are
workload-specific; the primary speedup versus original-data Stan is
algorithmic compression available to both engines.

## Reproduction

From the repository root, with the existing pinned Rust and Lean/Mathlib:

```sh
cargo test --locked --offline --release --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_glm_bench --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --quiet --example v4_qr_certificate --manifest-path research/runtime/rust/Cargo.toml > qr.jsonl
python3 scripts/check_qr_certificate.py qr.jsonl
python3 scripts/test_qr_certificate.py
python3 scripts/run_research_audit.py --mathlib ../mathlib4 --output ../round50-audit --case-filter round50 --jobs 1 --timeout 7200
```

Pass `-- /path/to/round49/stan` to the GLM benchmark to use all six
matched Stan libraries. The Portable runtime manual workflow exports the
extended benchmark and independent QR report. No FloatSpec vendor changes.
