# Rounded SSA endpoint refinement (Round 142 progress)

This is a supporting native proof stage, not a complete rounded AD contract
or an operation-group maturity promotion. The 22 registered targets cover:

- finite-word admission, sign and magnitude masks;
- Rust's ordering key and min/max selection, refining signed magnitude rank;
- complete predecessor/successor policy (including signed zeros, subnormals,
  inward/outward finite-extremum steps, and nonfinite rejection);
- unit adjacency in the discrete magnitude-index lattice.

The rank is an integer **index**, not the scaled binary64 numerical value.
Numerical decoding/ULP interpretation, interval construction, zero and
positivity guards, the arithmetic interval kernels, and graph-wide classical
error bounds remain open. No new Rust algorithm is introduced.

`RoundedEndpointExtraction.lean` is a deterministic projection of 15
verbatim declaration blocks from the full, freshly extracted rounded SSA
source. The only import substitution is `Aeneas.Std.Scalar` for `Aeneas`.
This avoids loading the entire Aeneas/AD dependency graph for scalar proofs.
The projection must not be imported together with the original full generated
modules, because the native symbols are intentionally identical. The audit
checks the existing snapshots and the projection, compiles each of the three
modules with warnings as errors, checks the kernel declarations and axioms,
checks transitive local proof dependencies, and compares the lock. The previous
interval lock is inherited as a source binding, not as evidence of a fresh
rebuild of that interval proof in this focused audit.

Run from the repository root with the pinned tools:

```sh
python3 scripts/run_rounded_ssa_endpoints.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-endpoint-audit
```

For an offline archive with a different compiled Aeneas layout, specify
`--aeneas-lean-lib /path/to/lib/lean`. The output directory must not exist.
The audit uses the repository's existing tool pins and Mathlib dependency
revision checks. The two complete native neighbour theorems have no extra
caller premises. The existing exact and rounded SSA maturity entries are
unchanged.
