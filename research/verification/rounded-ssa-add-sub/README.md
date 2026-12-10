# Round 144: native rounded interval addition and subtraction

The existing native `rounded_ssa.BoundedWord.add` and `.sub` operations now have
real enclosure soundness contracts. In a single Lean environment, the proof
connects the original wide binary64 nearest-even kernels to the independently
decoded endpoint ranks. The exact numerical sum of the signed parts agrees with
the decoded values, including cancellation, signed zero and subnormals. The
virtual overflow neighbour participates in nearest rounding, but a nonfinite
result is never interpreted as an admitted finite endpoint.

Eleven named theorem targets:

- `lattice_eq`, `parts_real`, `packed_rank`, `magnitude_nearest`,
  `signed_sum_real`: the exact numerical bridge between the two representations.
- `wide_add_neighbors`, `add_endpoint`, `sub_endpoint`: finite native results
  satisfy both nearest-neighbour comparisons needed for outward padding.
- `bounds_input_finite`: successful native padding implies finite input endpoints.
- `add_numerical`, `sub_numerical`: for every successful native result `c`,
  `valid c` holds and for all real `x`, `y` enclosed by the operands, `c`
  encloses `x + y` or `x - y`. Subtraction uses the crossed endpoints of the
  second interval. The four native WP contracts have no extra top-level
  propositional premises. Their success-conditional conclusions are explicit.

The runtime and all previously established locks are unchanged. This stage
proves soundness of successful interval operations, not a complete iff for
operation-level rejection or an end-to-end AD graph. No maturity-registry or L4
promotion is claimed. Multiplication, division, FMA, square root, local jets,
reverse accumulation and the full rounded classical AD graph remain open. Round
141's standard-layout matrix proof lock is still outstanding.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_add_sub.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-add-sub-audit
```

Use `--aeneas-lean-lib /path/to/lib/lean` for the offline archive layout and
`--memory-mib 3400` for a 4 GiB environment. The output directory must not exist.

The focused runner verifies the pinned versions and Mathlib dependency revisions,
regenerates the full extraction, compares all 461 declarations to the existing
snapshots, and selects 15 endpoint-related blocks without changing their bodies.
The two raw guard declarations are supplied by the full `NativeGuards` module,
not duplicated. In the generated build copies of two endpoint proof modules,
the `bind_tc_ok` tactic normalization also handles the direct bind form used
with the full Aeneas import. This does not edit the existing theorem statements
or the locked source files. All required dependency modules and the new proof
are compiled separately with warnings as errors. The new proof module receives
a kernel inventory and axiom audit; only the usual Lean axioms are permitted.
The new contract lock binds the prior locks, dependency sources, and the runner.
It does not claim that every prior lock was regenerated in this combined layout;
the standard earlier audits remain independent CI gates.
