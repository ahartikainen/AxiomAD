# Round 149: native rounded SSA graph enclosures

This stage connects the native `rounded_ssa_forward` and `rounded_ssa_ad`
entry points to independent exact real recurrences. It builds on round 148's
local dispatcher theorem without changing the existing Rust algorithms or
proof locks.

## Reference and scope

`NativeRoundedForward.forwardRef` starts with the real interpretation of the
binary64 input value and direction words. Each instruction extends the
reference with its real value/JVP and ordered list of coefficient and
directional-coefficient pairs from the local reference. The prefix stability
and `reference_instruction` theorems identify every final reference position
with its original chronological evaluation. `visited` records valid operand
indices and local real-domain conditions; `saved_edges_earlier` proves that
each saved real derivative edge targets an earlier tape position.

`NativeRoundedReverse.initialRef` seeds the final tape position with (1,0)
and every other position with (0,0), including the input-only graph case.
`reversePrefix` traverses the saved real edge lists in descending instruction
order. `nodeRef` folds every edge occurrence in order, preserving aliases;
`accumulateRef` updates just the target position using exact pair arithmetic:

```
new_adjoint = old_adjoint + seed_adjoint * local_coefficient
new_directional_adjoint = old_directional_adjoint
    + seed_directional_adjoint * local_coefficient
    + seed_adjoint * directional_local_coefficient
```

The seed pair is captured once per node. The same seed is used for every
occurrence even if target indices repeat. The native traversal proofs use
loop invariants and decreasing natural measures, checked vector indexing,
word/pair enclosure theorems and the saved edge correspondence. The public
AD theorem has no additional caller-supplied propositional premise. On
success it establishes all output lengths, the nonempty resource cap, valid
chronological indices, real domains, and componentwise enclosures for the
entire forward trace and reverse result. The public forward theorem does
not require successful reverse accumulation.

The result is a success-conditional numerical refinement of a real AD
recurrence, not yet a proof that this recurrence equals classical derivatives
of the composite function. Round 150 will connect it to classical value,
JVP, gradient and Hessian-vector product and derive quantitative error bounds.
Complete acceptance/rejection equivalence, optimal interval widths, allocator
failure and unverified machine-level/compiler behavior are not claimed. No
L4 maturity entries are promoted, and round 141's standard-layout audit is
unchanged.

## Reproduction

```
python3 scripts/run_rounded_ssa_graph.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-graph-audit
```

The output directory must not already exist. The runner reproduces round
148 and its arithmetic dependencies from fresh extraction, verifies the
reviewed declaration bodies, and projects the 19 unmodified graph
structures/functions/loop bodies. It audits both graph proof modules and
checks the new contract lock. The CI gate keeps established locks immutable.
Focused Rust tests check all forward/reverse positions of a shared graph
against exactly representable independently differentiated reference values,
including repeated edges, an unused input and a final-input seed. Tests do
not replace the kernel proof.
