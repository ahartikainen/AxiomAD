# Round 41: IEEE compatibility and Pff resource limits

Evidence: GitHub Actions run 47949066831, attempt 1, all-production scope;
`floatspec-report-47949066831-1.zip` and `logs_129632640740.zip`.
The source and Lean/Mathlib revisions are unchanged.

## Observed results

- 66 explicit source targets, 67 distinct resolved modules (the linter
  umbrella was an additional dependency). 50 passed, two failed and 15
  were blocked. Among the successful modules, 4,070 declarations and
  3,173 theorems were audited with no unexpected axioms. Two unsafe
  declarations remain flagged separately.
- `Calc.Round` passed with 173 theorems, confirming the Round 40 repair.
- All substantive property modules passed: Relative (133 theorems),
  Plus_error (52), Mult_error (23), Div_sqrt_error (80), Sterbenz (7),
  Double_rounding (593), Round_odd (121).
- `IEEE754.Binary` emitted three `linter.concreteInstances` diagnostics
  at 1422:18, 1581:18 and 2783:18. The definitions explicitly requested
  `Valid_exp (FIX_exp 0)` even though `FIX_exp_valid` is a global instance.
- `Pff.Pff` (75,812 source lines) stopped after 226.311 seconds with exit
  status -6 and `lean::memory_exception: excessive memory consumption
  detected at 'interpreter'`. The previous Lean memory threshold was
  6,000 MiB. This is a resource failure, not a reported failed proof.

## Repairs

Apply `vendor/floatspec-lean436-binary-instances.patch` after the import
and rounding-instance patches. It removes only the three reported concrete
instance binders from the active nearby-integer definitions. The global
FIX instance is still required by type checking. No proof body or linter
setting is modified. Explicit downstream uses of the old implicit argument
must still be checked in the next build. The local patched Binary source
SHA-256 is `87d79ee97591202f257f1d078700e8fbf888c3d564d154d5fac5ce4ad74bba7d`.

The CI workflow now uses `--memory-mib auto`, estimated from Linux
MemAvailable and applicable cgroup v2 limits, with an estimate of
reclaimable file-cache pages and a reserve of at least 1 GiB and 20%.
The whole-library run uses one Lean thread to reduce parallel elaboration
memory pressure. The estimate is not a hard RSS cap and does not guarantee
that the large Pff module will fit. The chosen limits are reported.
A Lean memory-threshold exception receives a distinct `memory_limit`
outcome; it remains a non-success and cannot populate the successful cache.
The report distinguishes explicit targets from the resolved dependency
closure and counts the linter umbrella as an explicit production target.

The `ieee-and-error-bounds` scope now selects `FloatSpec.src.Prop` as
well as `FloatSpec.src.IEEE754` and `FloatSpec.src.ErrorBound`. The pinned
source import graph contains 57 FloatSpec modules in this targeted closure,
with no Pff module. This scope is sufficient to pursue the required
binary64 and numerical error theorem integration without waiting for the
legacy Pff library. It is not a full-library audit.

## Validation and next run

All 12 harness tests pass (six existing Lean audit tests and six new
memory-budget tests). All three vendor patches apply in order to a freshly
extracted pinned FloatSpec source ZIP, and the final Binary source matches
the local edited file byte-for-byte. Workflow YAML parsing and bash syntax
checks pass. The local container has a 4 GiB cgroup memory ceiling; this
round does not claim a fresh successful compilation of IEEE754.Binary or
Pff.Pff. Run `ieee-and-error-bounds` first to obtain the needed verified
cache; run `all-production` separately if full FloatSpec coverage is
wanted. If Pff still runs out of memory, use a larger runner or an upstream
module split; do not lower proof checking standards. The native Rust
operation correspondence and theorem instantiation remain separate tasks.
