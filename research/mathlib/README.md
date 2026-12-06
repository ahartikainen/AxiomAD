# Remote Mathlib research

This experimental workspace is separate from the dependency-free AxiomAD library.
It does not change AxiomAD's Lake dependencies or the existing core CI. The
**Mathlib research** workflow uses Linux, Lean 4.36.0 and the pinned Mathlib
v4.36.0 revision already used by the offline-packaging workflow.

## Run and read results

Pushing changes to this directory, the harness or the research workflow starts a
run. Alternatively use **Actions > Mathlib research > Run workflow** on the
GitHub website. Leave `case_filter` empty for the full batch or enter a substring
such as `softplus` to isolate related cases.

The workflow fetches the official Mathlib cache for the modules listed in
`imports.txt` and their dependencies. It also attempts to reuse a GitHub Actions
cache of the extracted workspace between runs; if evicted, the official cache
can be fetched again. It does not build Mathlib from source or upload the cache
as an artifact. Adding a new import changes the cache key; listing just `Mathlib`
is possible if the full library becomes necessary (with higher storage costs).

The research job builds the ordinary AxiomAD library, then runs the case files
independently in the Mathlib Lake environment with access to AxiomAD's compiled
modules. Each listed theorem is audited with `#print axioms`. Missing audit
results, unexpected axioms, Lean warnings, proof errors and timeouts fail the
case. A failed case does not prevent subsequent independent cases from running.
Only `propext`, `Classical.choice` and `Quot.sound` are accepted.

The workflow publishes a small artifact named `mathlib-research-RUN_ID-ATTEMPT`,
even when proof cases fail. It includes a Markdown summary, machine-readable
`results.json`, each case's compiler output, source snapshots, and setup/build
logs when those steps were reached. The Actions job summary gives the headline
results. No multi-gigabyte archives are needed.

For authenticated GitHub CLI access:

```bash
gh run list --workflow mathlib-research.yml --limit 5
gh run view RUN_ID --log > mathlib-research-console.txt
gh run download RUN_ID -p 'mathlib-research-*' -D mathlib-research-results
```

The artifact is sufficient to share results when direct access to GitHub logs
is unavailable. If setup failed before the artifact was created, share the
console text instead. Review outputs for sensitive information before sharing.

## Add experiments

1. Add a standalone `.lean` case under `cases/`. Do not import other research
   cases; this keeps failures isolated. Imports from the ordinary AxiomAD library
   are supported.
2. Add any new Mathlib module imports to `imports.txt` (one module per line).
3. Register its ID, file, fully qualified theorem names, and relevant operation
   names in `cases.json`. Every intended proof must be listed to receive an audit.
4. Commit and push. Failed proof attempts can stay in a research branch, with
   the failure recorded explicitly rather than hiding it using `sorry`.

The initial batch covers real exponential/logarithm rewrites and derivatives,
exact-real softplus reformulation and differentiation, and import compatibility
with the existing AxiomAD polynomial library. These cases are proposed proofs
until the first real Mathlib CI run confirms them. Their identities do not
authorize IEEE floating-point reassociation or establish numerical stability.

The same infrastructure can host matrix identities, domain guards, probability
sufficient statistics and real-calculus soundness experiments. Keep the
measured proof status separate from runtime implementation and numerical tests.
For long graph enumeration or numerical benchmark jobs, use separate bounded
workflows and machine-readable artifacts rather than the proof timeout.

## Research round 2: real scalar contracts and structured operations

The first remote run (GitHub Actions run 47701311332, attempt 1) reported 8/8
cases and 9/9 listed theorems passing, with no unexpected axioms, at AxiomAD
revision `4a24b76a7011fcd5c5844c919b2571d741e58486` and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is recorded from the run's
actual results.json and source/log snapshots, not a local Mathlib build.

The second batch adds 31 independent cases and 36 candidate theorems (39 cases
and 45 theorem statements including the original batch). These are proposed
proof scripts, pending the next Mathlib run. The important additions are:

- Classical directional derivative contracts for division, reciprocal, square
  root, integer/fixed real powers, and composition with exp/log.
- An attempted induction connecting the existing `AxiomAD.Expr.jet` on real
  inputs to Mathlib `HasDerivAt` along a straight-line input perturbation.
  This is more than an import check; it is not a full graph-runtime or general
  Frechet derivative proof.
- Shared-exponential sigmoid, log-sigmoid, shifted log-sum-exp, and normalized
  exponential identities; structured diagonal-minus-rank-one operator action.
- Finite-sum aggregation of exponential-family kernels, grouped logits/log-rates,
  and normal residual moments, including a centered alternative.
- Matrix product/transpose/diagonal/adjoint identities, low-rank-plus-residual
  matvec, Gram symmetry, affine recurrence composition, and stationary distance
  translation invariance.

All rules are exact-real or algebraic contracts with stated domains. Probability
kernel identities do not establish full Stan density semantics (including
normalizers, support, broadcasting, or proportional-density conventions).
No rewrite is enabled in the production optimizer by this patch. Numerical
stability, finite precision, recognition, lowering and performance remain
separate research tasks.

### Operation-level report

`corpus_operations.csv` contains the 101 operation names and static call counts
from the earlier PosteriorDB MIR study (120 models, stanc3 2.40.0, PosteriorDB
revision `299b77cfbf813ba581620622b2826592512b5d98`). Its experimental reverse-mode
call counts sum to 2,387. It is an inventory snapshot, not a new corpus scan.
`operation-coverage.csv` is generated for every run that completes case execution.
It lists registered, attempted, passing and failing case IDs for each operation.
A filtered run does not classify unselected cases as failures. Counts of
operations with a passing case and with a failing case may overlap. A passing
case associated with an operation is not a verified implementation of that
operation, a proof of all its optimizations, or a measure of runtime coverage.
The `scope` field of each case in the JSON report explains its limitations.

### Round 2 results and targeted corrections

Run 47702602232, attempt 1 (2026-12-06), completed all 39 cases. The
uploaded console logs record 30 passing cases and 36 accepted theorems,
three cases rejected solely by the unused-tactic linter despite clean axiom
queries, and six other failed cases. Five failed cases emitted `sorryAx`
via Lean's error recovery; one theorem was not declared. No failed case is
counted as verified. The AxiomAD build completed all 44 jobs, the selected
Mathlib cache decompressed 2315 files, and the proof cases took 52.001 seconds
in aggregate. The research artifact (38603 bytes) was uploaded successfully.

The follow-up patch changes only the nine failing sources and this note:
use eta-expanded derivative lemmas for pointwise addition and negation;
replace three redundant tactic combinators as recommended by the linter;
and delimit finite-sum summands explicitly (including the centered-moment
hypothesis). The intended aggregation formulas are unchanged, but some
previously parsed Lean statements had incorrect scope. The 30 passing case
sources, theorem registry, import list, audit policy, and workflow are
unchanged. All nine corrections are candidates until the next real CI run.

### Round 2 confirmed; round 3 candidate proofs

The supplied artifact from run 47704285730, attempt 1 (2026-12-06), at
AxiomAD revision `4e81302f696f2ff2c8937e33f5b1709639ebbb6c` confirms 39/39
passing cases and 45/45 accepted listed theorem statements, with no unexpected
axioms. The local pre-patch sources match all 39 SHA-256 hashes in the report.
The 44-job library build passed and the cases took 50.879 s in aggregate.
In particular, `polynomial_jet_real` now establishes classical `HasDerivAt`
correctness for the actual `Expr.jet` on all supported polynomial expressions.

Round 3 adds 14 isolated cases and 17 listed candidate theorems (53 cases and
62 listed theorems cumulatively). It uses the same Mathlib modules and leaves
all 39 previously accepted case sources unchanged. The new targets are:

- Classical directional and coordinate derivatives of the actual array-backed
  `Graph.jvpWorkspace` and `Graph.vjpWorkspace`, conditional on valid graph,
  correctly sized workspaces and bounded seeds; classical derivative preservation
  under the existing `Expr.optimize`.
- A research-only recursive smooth IR with exp, log and reciprocal, including
  primal consistency and a general directional derivative theorem with recursive
  domain hypotheses. Its real semantics are noncomputable Lean definitions;
  it is not a floating-point implementation or a replacement for the shared DAG.
- Exact-real FMA derivative and factorization; elementwise multiplication
  adjoints; finite gather/scatter-add (duplicates included), broadcast adjoints,
  rank-one action, and a logit/sigmoid inverse identity.
- Normal linear-regression residual quadratic in terms of yTy, XTy and XTX;
  lognormal data transformation, inverse-gamma sufficient statistics and a
  positive-scale Cauchy kernel identity. These are not full Stan density or
  finite-precision contracts. Raw Gram statistics may lose numerical accuracy.

The expanded manifest associates research cases with 63/101 operation names
(2121/2387 experimental reverse-mode static call sites), including previously
accepted cases. This is target association, not verified implementation
coverage. None of the 17 new theorem statements is marked as verified before
an actual Mathlib run. All previous cases will be rerun. No production library
files, workflow files, import/cache key, or audit-policy changes are included.
