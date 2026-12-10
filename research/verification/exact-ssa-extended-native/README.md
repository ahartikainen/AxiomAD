# Rounds 131-133: extended native SSA admission

These proofs extend the reviewed nine-operator extraction from rounds
128-130, without changing any Rust algorithm. The local policy independently
specifies the operand bounds, primitive exact admission, result pair and
ordered unary/binary/ternary coefficient placement. The forward and reverse
policies are deterministic relational folds over a chronological tape.

- `local_complete`: the actual dispatcher returns the unique local policy
  result, including complete rejection correspondence. Its postcondition
  is deliberately limited to policy correspondence; it is not the graph
  derivative theorem.
- `input_spec`, `forward_spec`: exact ordered input and instruction
  traversal, length invariants and propagation of failed admission.
- `initial_spec`, `reverse_spec`: exact output seed initialization and
  descending ordered adjoint accumulation, including repeated targets.
- `admission_complete`: public `exact_ssa_extended_ad` has a unique result
  according to the entire independent word-level policy. Any accepted result
  has two correctly sized tapes. No caller-supplied validity, success or
  domain premises are needed.

Run `scripts/run_exact_arithmetic.py` with the extended extraction/edge
flags from the previous round and `--ssa-extended-native`. Both the exact
sqrt/FMA dependency lock and the extended edge lock must match first.
The ordinary audit never overwrites a lock.

This scope does not yet prove that the local coefficient words correspond
to arbitrary real operand curves, nor that the full public gradient/HVP
corresponds to classical derivatives on a neighbourhood of accepted inputs.
No new scoped or whole-group L4 claim is made. The exact policy remains
conservative and excludes allocator failure and general rounded execution.

**Round 135 update:** the classical graph refinement gap described above
is closed for the direct exact nine-operator scalar API. See
[`exact-ssa-extended-classical`](../exact-ssa-extended-classical/README.md)
and use `--ssa-extended-classical` for the complete public audit.
