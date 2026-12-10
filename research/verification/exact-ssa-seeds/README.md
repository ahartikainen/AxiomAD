# Round 122: exact SSA real adjoint curves

`ad_complete` specifies the native forward and reverse call chain, including
unique admission/rejection. Accepted tapes match independent real value curves
and independent reverse adjoint curves, including their derivatives at zero.
The reverse recurrence uses both chronological operand edges, in their specified
order, including repeated operands. It inherits the exact binary64 admission
policy and tape cap. It does not yet identify the reverse recurrence with the
classical coordinate gradient of the full scalar objective; that is a separate
transpose/chain-rule obligation. No maturity promotion is assigned here.

Audit with the Round 121 flags plus `--ssa-seeds`. Eleven target theorem
fingerprints and their transitive dependency lock are recorded.
