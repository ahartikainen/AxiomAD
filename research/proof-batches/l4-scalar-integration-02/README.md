# Scalar native integration 02

Run 48954659637 (0dbee74187239d2c9974845921d61519ce3c3636) replayed all
51 historical prerequisites and proved four integration-01 contracts. The
fifth failed because its `open` command referenced `AxiomADBatch.L4Bank1`,
which is not imported by the local-dispatch module. Removing that unrelated
namespace fixes the import scope without changing the theorem or proof term.
The original manifest and templates are preserved to retain their input
hashes. See `integration-01-receipt.json` for the partial-run evidence binding.

This batch replays all 55 passing targets and retries the repaired local
contract. It also adds four new contracts over the actual native traversal:

- `forward_nodes_prefix`: the forward loop extends the input tape exactly
  and preserves the existing numerical/edge invariant; uses the local contract.
- `reverse_loop_frame`: all adjoint positions untouched by any saved edge
  are preserved by the entire reverse loop, including repeated targets.
- `reverse_frame`: the same frame through the guarded reverse entry point.
- `reverse_contract`: combine frame and real-valued reverse enclosure on the
  same native call, under the existing numerical input matching hypotheses.

There are 60 scheduled Lean targets, all using the locked rounded-graph
support profile. No resume state or historical compiled modules are used.
The four new loop contracts and repaired local contract remain candidates
until fresh extraction and kernel audits complete. These contracts give
success-conditioned graph structural guarantees, not yet full equivalence
of graph-wide rejection/acceptance to an independent bit-level evaluator.
No official certification locks, runner settings or master ledger entries
are changed. Run the existing workflow with manifest `current`.
