# Round 134: independent extended SSA calculus

The real-valued operation semantics, coefficients and domains are defined
independently of the machine-word policies. The eight locked theorems
cover all nine arithmetic operators:

- `local_chain`: the classical chain rule along arbitrary differentiable
  operand curves in the specified domain.
- `coefficient_differentiable`: differentiability of local derivative
  coefficients, including reciprocal, division and square root on their
  required domains.
- `coefficient_targets`, `fold_length`, `fold_pairing`, `step_pairing`,
  `sweep_length`, `sweep_pairing`: ordered arbitrary-edge accumulation and
  the global transpose pairing for chronological graphs. Repeated
  references are not required to be distinct.

Use the existing exact SSA flags plus `--ssa-extended-native` and
`--ssa-extended-calculus` (requires the prior transpose audit). The lock
binds both the native admission and the previous mathematical transpose
source closures. These mathematical theorems have explicit domain and
chronology hypotheses. They are not yet a full public native AD theorem.

Remaining: link every admitted native local jet and its derivative
coefficients to the independent real curves; propagate that relation
through the forward and reverse sweeps; show accepted input neighbourhood
regularity and identify the resulting adjoint curves with classical
partials and their directional derivatives. No extended-graph L4
promotion is claimed.

**Round 135 update:** the classical graph refinement gap described above
is closed for the direct exact nine-operator scalar API. See
[`exact-ssa-extended-classical`](../exact-ssa-extended-classical/README.md)
and use `--ssa-extended-classical` for the complete public audit.
