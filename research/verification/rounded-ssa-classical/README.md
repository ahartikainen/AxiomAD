# Round 150: classical rounded SSA derivatives and numerical error radii

The reference is a real function of arbitrary input curves, built from
chronological SSA instructions without native arithmetic or admission
outcomes. The independent primitive formulas are add/subtract/multiply,
negation, square, reciprocal, division, fused multiply-add, and square root.
The local calculus proves the ordinary derivative and every ordered local
coefficient derivative; repeated operand occurrences are preserved.

The forward calculus identifies the real reference jets from round 149 with
values and derivatives of this independent evaluation along the affine input
line. Valid chronological indices and the nonzero/strict-positive domains
hold in a neighbourhood of the accepted input point. The reverse calculus
proves a differentiated reverse sweep and its transpose identity, using the
actual final-position seed and an ordered fold over all edge occurrences.
Applying the transpose to a coordinate perturbation proves that the input
adjoints equal the objective's classical coordinate partial derivatives.
Differentiating these equalities along the affine line proves the directional
partials (Hessian-vector product in the accepted smooth domain).

For every certified word with real estimate `m`, lower bound `l`, and upper
bound `u`, the contract gives `l <= y <= u`, `l <= m <= u` (via validity),
and the exact real bound

```
abs(m - y) <= max(m - l, u - m).
```

The error radius is nonnegative. It is defined in exact real arithmetic on
the decoded finite binary64 words, not by a possibly under-rounded native
floating-point subtraction. The public forward contract covers each value
and JVP. The public AD contract also covers the classical input gradient and
HVP, and the real adjoint recurrence at every tape position. These contracts
require no additional caller-supplied propositional premise. They are
success-conditional and make no promise of acceptance for every finite
input. Complete rejection-policy equivalence, optimal interval width,
compiler/machine-code verification, allocator failure, matrix composition,
V3/V4 lowering, arbitrary output selection and additional opcodes are not
claimed. Round 141's standard-layout audit is independent.

## Reproduction

```
python3 scripts/run_rounded_ssa_classical.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-classical-audit
```

The output directory must not exist. The official runner rebuilds round 149
and its earlier dependencies from fresh extraction, compiles the new modules
in the standard separate-module layout, audits the kernel and theorem
premises, and verifies the dependency/source lock. It never replaces an
established contract lock. The Python integrity checks and append-only CI
lock check protect the scope and source bindings.
