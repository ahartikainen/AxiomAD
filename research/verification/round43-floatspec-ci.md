# Round 43: resume FloatSpec compilation

## Evidence from run 47990896881, attempt 1 (all-production)

- 56/67 resolved modules built; 2 failed and 9 blocked.
- Kernel audit: 11,751 declarations, 8,799 theorems, no unexpected axioms.
- 13 unsafe declarations reported by the auditor; their origins remain to be reviewed.
- Pff.Pff built in 383.16 seconds, 3,466 theorems.
- All 12 harness tests passed in the uploaded CI log.
- Memory threshold 11,744 MiB, one Lean thread; no memory failure.
- Bits lines 1956 and 2012: the proof supplied a positivity conjunct already
  discharged by simplification. The remaining conjunction is the canonical
  mantissa and exponent bound. The repair uses the existing boundedness lemma
  result, simplifying the bitvector append representation consistently.
- Pff2FlocqAux lines 2408 and 2450: the concrete-instance linter rejects
  Prec_gt_0 24 and Prec_gt_0 53 binders. Instead of assuming these facts,
  construct local witnesses with norm_num, following the adjacent theorems.

## Local continuation

After the existing build process exits, update the Round 42 AxiomAD checkout
with the Round 43 Git patch. Apply only the new vendor patch to the already
Round 42-patched FloatSpec checkout:

```bash
cd ~/axiomad-build/AxiomAD
git -C ../FloatSpec apply --check "$PWD/research/verification/vendor/floatspec-lean436-normal-bits-precision.patch"
git -C ../FloatSpec apply "$PWD/research/verification/vendor/floatspec-lean436-normal-bits-precision.patch"
```

Keep the original `floatspec-build` directory. The builder validates source,
transitive dependency and artifact hashes before reuse. Rerun:

```bash
set -o pipefail
python3 scripts/build_floatspec_offline.py \
  --source ../FloatSpec --mathlib ../mathlib4 --build ../floatspec-build \
  --threads 2 --memory-mib auto --timeout 7200 --audit --audit-timeout 3600 \
  2>&1 | tee ../floatspec-build/run-round43.log
```

For the targeted IEEE scope, append the three module flags
`--module FloatSpec.src.IEEE754 --module FloatSpec.src.ErrorBound --module FloatSpec.src.Prop`
before the shell redirection. A successful all-production audit also covers
these targets. Do not edit the sources or use the same build directory from
multiple builders concurrently.

The patch is a compatibility candidate. The failing source hashes match
CI, and application is checked against the Round 42 source and repository.
The new proof bodies have not been compiled locally, and downstream modules
may expose further failures. No production AxiomAD arithmetic changes.
