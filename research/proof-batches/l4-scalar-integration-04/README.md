# Scalar graph integration 04: public rounded SSA AD

Run 48971288278 proved all 65 targets of integration 03, including the five new exact traversal contracts (14 cumulative integration contracts). The prior manifest and the 1,368-target master ledger remain unchanged. The receipt binds the previous successful proofs to the archived context; it is not an official certification lock.

This batch selects the audited winning tactics for the 65 previous targets and replays five existing master proofs: two input-admission proofs and three exact reverse-seed proofs. Seven new contracts connect these foundations:

- `input_trace_policy`: complete exact optional input arena, rejecting either nonfinite word component.
- `input_trace_contract`: exact input arena plus independent real enclosure and length.
- `guarded_forward_policy`: independent list policy covering all size and empty-program guards, input and instruction rejection, exact tape and saved edge output.
- `public_forward_policy`: exact public forward projection, including rejection.
- `initial_adj_contract`: reuse the existing audited initial-adjoint seed and join the exact arena with its numerical enclosure.
- `public_ad_policy`: exact optional tape and adjoint output through both public traversal stages and seed initialization.
- `public_ad_contract`: exact public AD policy joined to the independent real-valued forward and reverse enclosure, without caller-supplied reference traces or admission hypotheses.

Local testing used Lean 4.36.0 and actual Aeneas Vec/Result/WP with reconstructed control flow, abstract native word types and assumed previously audited contracts. The tested variants compiled with warnings as errors; an additional guard-unfolding candidate follows the archived extraction proof shape. No local harness, axioms, certification locks, workflow changes or native modifications are included. Fresh extraction and full dependency replay in Actions are required before these candidates can count as audited evidence.

The 77 targets form a connected native shard. Run the existing simplified workflow with `manifest=current`. Official scope-lock integration and certification remain open; this batch does not promote any L4 claim.
