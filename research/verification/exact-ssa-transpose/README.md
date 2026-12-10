# Round 123: global chronological SSA transpose identity

The independent real reverse recurrence satisfies the shrinking-prefix
pairing identity `reverse_pairing` for any chronological tape, admissible
prefix size and tangent satisfying the local operation rule. The proof
updates the left edge, then the right edge, so repeated references are
included twice. `basis_pairing` specializes the remaining input pairing
to one coordinate. The proof is independent of binary64 representation
and does not require distinct operands or a tree topology.

This is the mathematical transpose bridge; proving that the independent
real graph's classical derivatives satisfy the tangent premise and
specializing to native admitted input coordinates is a separate step.
Audit with `--ssa-transpose` after the Round 122 flags. No new public
native L4 claim is made by this bridge alone.
