# Scalar graph integration 03: exact rounded traversal

Run 48965224830 completed all 60 targets of integration 02, including the nine integration contracts, with a matching fresh rounded-graph support lock. `integration-02-receipt.json` binds all winners and theorem fingerprints to their archived verification context. The 1,368-target master ledger is not modified.

This batch replays the 60 existing targets in their original dependency graph and adds five candidates:

- `forward_nodes_policy`: exact optional rounded tape and saved edge output for the extracted forward traversal under its resource bound, via a separate bounded list evaluator.
- `reverse_loop_policy`: exact optional output for the entire descending reverse loop, under the arena shape invariant. The independent list reference captures a node seed before all ordered updates.
- `reverse_policy`: exact guarded reverse output for arbitrary input/edge/arena lengths, including shape rejection.
- `forward_exact_contract`: exact rounded policy plus the previously audited numerical and prefix guarantees.
- `reverse_exact_contract`: exact rounded policy plus the previously audited numerical and frame guarantees.

The two independent reference recurrences do not call the native traversal. They compose the previously audited local and reverse-node policies. Local testing used Lean 4.36.0 and the actual Aeneas Vec/Result/WP library with reconstructed loop bodies, abstract word types and assumed prior contracts. It is conditional testing, not fresh extraction or official certification. No new axiom, sorry, certification lock, workflow setting or native code is added by this patch.

There are 65 scheduled targets in one connected native shard. The existing simplified workflow defaults to manifest `current`. Exact input-trace construction, full guarded forward/public AD result equality, and integration into official scope locks remain future obligations.
