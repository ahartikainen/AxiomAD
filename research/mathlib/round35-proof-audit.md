# Round 35: historical proof audit and sharp numerical admission

## Scope and reproducibility

Baseline: uploaded AxiomAD-main.zip (Round 34), not an authenticated Git
checkout. Its 269 cases register 1,988 distinct theorems. Core library rebuilt
with Lean 4.36.0 and strict warnings. Audit.lean reports 2,029 core declarations,
including 822 theorem declarations, and zero unexpected axioms. The original
seven Python harness tests pass. The registered research cases have not all
been rebuilt in this environment.

A fresh, 180-second, two-worker audit of the original registry passed eight
cases (nine registered theorems). Two further cases timed out at the global
budget; 259 were not run. No proof error was observed in those ten attempts.
Mathlib loading in the 4 GiB memory-limited container dominated elapsed time.
A separate strict rebuild of the revised NativeIntervalGate passed all ten
registered statements (three existing and seven new), audited 14 local
constants including 11 theorem declarations, and found no unexpected axioms.
Four executable rational examples checked. The extra theorem was a generated
unfolding equation. Axioms allowed: propext, Classical.choice, Quot.sound.

## Stronger audit

The new runner compiles each selected module and its manifest dependency
closure once in a new temporary directory. It records source hashes and
checks the Lean, Mathlib and Mathlib package revisions. Failed or timed-out
prerequisites block dependent modules. A time budget, if supplied, produces
explicit not_run results. The old isolated runner remains available for
independent reproduction. The shared audit adds an import of ResearchAudit
and appends a command to the original source. The helper uses Lean's local
kernel constant map, not source-level regex counts, and checks all local
constants including private and generated declarations. Each registered name
must be a local theorem. Unregistered theorems and unsafe counts are reported;
unsafe executable code is not proven correct merely by an axiom audit.
The external Mathlib and core compiled caches are still trusted imports;
rebuild the core before running. The research CI workflow now uses the fresh
DAG audit; its complete execution is not yet locally established.

Run after building the core:

```sh
lake --no-cache --wfail build AxiomAD
lake env lean -DwarningAsError=true Audit.lean
python scripts/test_mathlib_research.py
python scripts/test_research_audit.py
python scripts/run_research_audit.py --mathlib /path/to/mathlib4 \
  --output /tmp/axiomad-full-audit --jobs 1
```

Increase jobs only when memory permits. Omit the case filter for all cases.
The tests exercise the real kernel audit on both module-mode and legacy
sources, private helpers, unused private axioms, registered non-theorems,
imported-but-not-local registrations, and failure propagation through the DAG.

## Improved numerical proof

`NativeIntervalGate` formerly gave an absolute endpoint-radius sufficient
condition. The new lemmas show its optimality. For the relative criterion
`|reported - exact| <= atol + rtol * |exact|`, both sides are piecewise affine
in the exact result. Checking the two endpoints and zero when it is enclosed
is necessary and sufficient for all possible real results in that interval.
The rational executable `relativeGate` is proved equivalent to that universal
condition and rejects inverted intervals and negative tolerances. The old
conservative separate numerator/denominator bound may reject a valid result:
for enclosure [1,2], reported 1, absolute tolerance 0 and relative tolerance
1/2, the new gate accepts. Zero-crossing and malformed-input regressions are
also checked. This improves the *reference* certificate; no native admission
policy is changed. The new registry contains 1,995 entries across 269 cases.

## Next obligations (retain the distinction between proof and implementation)

- Finish the historical clean rebuild, review all unregistered declarations
  and classify every conditional contract by its premises and their producer.
- Strengthen convergence to joint gamma/beta value and shape derivative jets,
  active-shape inverse-beta derivatives, and explicit boundary contracts.
- Bind the scalar reference to Rust using the pinned Aeneas/Charon toolchain;
  then verify the real V3 parser, typed lowering, indexed storage, schedules,
  reverse and mixed-mode execution. An extracted definition alone is not a proof.
- Establish concrete binary64 rounding and transcendental error contracts;
  connect FloatSpec only after its complete version-compatibility audit.
- Use the sharper reference gate in a separate proposed native integration
  with binding and regression evidence. Do not equate exact-real proof or
  finite differential tests with universal machine refinement.
