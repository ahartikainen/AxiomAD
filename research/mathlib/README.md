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
