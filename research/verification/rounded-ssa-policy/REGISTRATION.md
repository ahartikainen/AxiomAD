# Registered bounded rounded scalar SSA L4 path

The maturity registry entry `typed-ssa / bounded_rounded_ssa_exact_policy_words`
is a native-source refinement claim for the direct typed Rust API
`rounded_ssa::{rounded_ssa_forward, rounded_ssa_ad}`. It supersedes neither the
older successful-result entry nor the exact-only paths. It is not a claim that
the entire typed-SSA group or the library is L4.

The 90 permanent locked Lean targets reproduce the declared rounded policy
(including rejected outcomes), together with classical forward/reverse
numerical guarantees. On acceptance, the returned finite interval endpoints
bound the values and directional derivatives, input gradient and HVP. The
38-theorem classical dependency proves the exact real absolute-error radius;
there is no guarantee of optimal interval widths or a floating-point
implementation of the radius. The path has all-active input leaves, nine
opcodes, final-position scalar objective and the existing 1,048,576-position
resource bound. Acceptance is not promised for every finite input.

The reviewed artifact is `native-refinement-49049102933-1.zip` from
[Actions run 49049102933](https://github.com/ahartikainen/AxiomAD/actions/runs/49049102933),
commit `3f6c9f92fce161f8b63b53b2f4e39c7bd978eb3e`. The accompanying receipt
binds the archive and selected evidence bytes, the permanent and classical
proof locks, the 43 mutation expectations, and the certified fixture counts.
This historical review is not a signed build attestation or machine-code proof.
The original `scope.json` status and policy runner's candidate report wording
are deliberately retained as locked historical audit inputs; the separate
maturity entry and registration report carry the registration state.

Normal native CI verifies the locked scope, rebuilds and audits the native
proofs, runs the mutation controls and runtime checks, and finally runs
`check_rounded_ssa_registration.py --report-dir` against the fresh output.
The resulting `rounded-ssa-registration.json` distinguishes a fresh run from
historical review. To recheck the original artifact (without building):

```sh
python3 scripts/check_rounded_ssa_registration.py --historical-archive /path/to/native-refinement-49049102933-1.zip
```

This path excludes arbitrary/multiple output seeds, inactive inputs, structured
or mixed-precision graphs, other opcodes, distributions, special functions,
V3/V4 lowering, importer and Python/FFI correspondence, allocator/OS failure,
and machine-code/compiler/ISA correctness. The pinned extractor, Lean kernel,
Mathlib/Aeneas/Charon model and Rust compiler/machine integer semantics remain
the trusted boundary. No Rust runtime implementation or existing proof lock
is changed by registration.
