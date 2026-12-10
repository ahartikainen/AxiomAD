# Round 121: ordered reverse recurrence refinement (Round 118 closure)

`reverse_complete` proves complete native correspondence for the extracted
internal reverse helper. The independent policy specifies the unit final
seed, descending chronological instruction order, both edge contributions
and left-before-right accumulation. In particular, if both references are
identical the right update reads the already updated left entry. It also
proves termination, vector bounds, output length, and unique success or
rejection for the raw-word policy, with no external premises on the helper.

This is not yet a classical gradient/HVP theorem, and the helper is not the
public API. No new scoped maturity promotion is assigned to this lock.
The 18 target theorems use the prior forward SSA contract and exact arithmetic
policies. Run the existing full exact SSA audit with `--ssa-reverse` appended.
