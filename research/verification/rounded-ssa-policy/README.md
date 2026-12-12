# Bounded rounded SSA exact-policy integration

**Status: pending standard native audit and registry review.** This is an
append-only stage after the established rounded-ssa-classical (round 150)
audit. The previous success-conditional L4 registry entry is unchanged.

## Provenance and dependency graph

Run 49029773289, attempt 1, commit
`bec8d764371f102b56efcd96acc2592f4b8d0ff1` passed 90 kernel proof targets and
one evidence review. The 90 `.lean` modules here are byte-for-byte copies
of the winning audited sources, including the historical prerequisites.
Their module names, namespace names and import DAG are intentionally
preserved. The lock records each registered kernel theorem type, the
per-module declaration inventory (including definition bodies and generated
helpers), registered premises, axiom sets, source bytes and archived log
hashes. The same imported equation lemma can be generated in more than one
module, so declaration fingerprints are module-local, not a global count
of distinct mathematical results. The 396 records contain 348 distinct names.

The native audit uses fresh round 150 extraction and all of its locked
predecessors. It compiles each module with strict warnings and only the
registered dependency libraries; the archived log hashes are provenance,
not a substitute for re-execution. Every observed declaration record is
compared against the historical kernel fingerprint. The three top-level
public contracts must have exactly the input and code binders and no extra
premises. No stale `.olean`, unreviewed lock bootstrap or automatic L4
promotion is accepted. A changed declaration or helper fingerprint is a
review failure even if its theorem remains true.

## Scope

The proposed `typed-ssa` scoped path is
`bounded_rounded_ssa_exact_policy_words` (see `scope.json`). It combines exact
rounded reference equality, including rejection, with classical value/JVP,
input gradient/HVP and success-conditional real error radii. It is the
bounded direct binary64 nine-opcode scalar SSA path with a final-position
objective. Exact policy does not imply acceptance of every finite input;
overflow and domain rejection remain possible. No broader graph, arbitrary
seed, caller, FFI, allocator, compiler or machine-code claim is made.

## Run the standard audit

The Native refinement integrity workflow invokes this runner instead of
invoking round 150 separately, preserving the existing round 150 report
location. No manifest input or additional configuration is needed. The
new `rounded-ssa-policy/report.json` must pass before the new registry scope
is reviewed and registered. The existing maturity registry and earlier
locks are not edited by this stage.

For a local native setup:

```sh
python scripts/run_rounded_ssa_policy.py --check-only
python scripts/test_rounded_ssa_policy.py
python scripts/run_rounded_ssa_policy.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/charon/sysroot --output /new/path/to/policy-report
```

This path requires the pinned Lean/Mathlib/Aeneas/Charon toolchain and fresh
native source extraction. The full runtime/compiler/OS trusted boundary is
unchanged. All prior proof locks remain immutable.
