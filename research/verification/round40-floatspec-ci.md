# Round 40: FloatSpec rounding-instance compatibility

Evidence: GitHub Actions run 47945359603, attempt 1, all-production scope,
report `floatspec-report-47945359603-1.zip` and associated CI logs.
The pinned source and toolchain are unchanged from round 39.

## Observed results

- 37 of 66 modules built; one failed and 28 were dependency-blocked.
- 2,771 declarations, 1,966 theorems and zero unexpected axioms in the
  successful-module kernel audit. Two unsafe declarations were counted;
  their individual origins are not established by this report.
- `Calc.Round` was the sole direct failure (30 `linter.concreteInstances`
  diagnostics promoted to errors by the strict warning policy).
- `Core.Round_NE`, `Core.Ulp`, `Core.FLT`, `Core.FLX`, `Core.FIX`, and
  `Core.FTZ` passed. The IEEE754 and relative-error modules were blocked.

## Repair

The second vendor patch, `vendor/floatspec-lean436-round-instances.patch`,
removes 30 redundant `Valid_rnd` typeclass binders for floor, ceiling,
truncation, nearest-even and nearest-away rounding. `Valid_rnd` is a
proposition, and the respective global instances are available in
`Core.Generic_fmt`. The generic theorems retain their abstract `Valid_rnd`
assumptions. All affected theorem conclusions and proof bodies remain
unchanged. The concrete wrapper signatures lose one implicit instance
argument, so downstream explicit applications must be checked by the full
build. No lint setting or warning-as-error policy is disabled or changed.

The original patched `Calc.Round` source SHA-256 matches the failing CI
report exactly (`e8928b574fdf5da51aacb5395036cece74668ab2598f26f0af11308953243c9d`).
After the second patch its SHA-256 is
`9fa6da5bcdaae2b14810fcd4d52ac0a33e06102af7a511c27a4dbdf918bc9967`.
The workflow applies both vendor patches in order before the strict build.
The vendor patch was applied locally, but the complete changed module and
its downstream dependencies have not yet been rebuilt. Run the existing
all-production workflow again to verify them. Do not treat this repair as
an audited build until the new report passes.

## Coverage caveat

In the pinned source, `ErrorBound/{Absolute,Compose,MakeRounding,RExpr,Types}.lean`
and `ErrorBound/Examples/FPBench.lean` each contain only a newline. Their
successful builds and zero-theorem audit entries are not error-bound proofs.
The actual floating-point error analysis in `Prop.Relative`,
`Prop.Plus_error`, `Prop.Mult_error`, `Prop.Div_sqrt_error`, and related
modules still needs to pass the build and semantic review. AxiomAD must
separately establish binary64 model correspondence and compositional bounds
for its own runtime operations. No production Rust code changes here.
