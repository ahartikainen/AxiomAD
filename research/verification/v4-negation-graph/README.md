# Round 101: exact raw-word scalar negation graph L4

The public Rust function `v4_negation_graph::evaluate_graph` now has a total
refinement theorem. It covers the entire original raw SSA graph, not just
an already-correct schedule or a local negation. Inputs are absolute
register indices, followed by literal and negation rows. Every row is
validated, including unused rows. The existing bounded register count is
part of the raw contract; valid finite requests are never rejected.

Each output has a unique ancestor (an input or a finite literal) and a
negation parity. The extracted compiler resolves this ancestor and computes
the active-coordinate rank. The extracted evaluator checks every input and
direction word before returning the exact primal and tangent; indexed
getters return the exact gradient and zero Hessian-vector product. The
independent inductive graph semantics hold for every real perturbation of
all active coordinates. Classical derivative theorems identify the JVP,
partial derivatives and HVP of that model. Signed-zero word behavior is
specified separately from real equality.

`evaluate_graph_refinement` has no extra propositional premises. Its
postcondition is an exact success/rejection dichotomy and zero-error
mathematical outputs. The raw entry point neither allocates a numerical
arena nor calls a floating-point candidate generator or external verifier.
The extracted proof assumes the pinned compiler/extraction/Lean foundations
as usual. The two generated unsafe enum constructor-index helpers are
explicitly outside the proof closure.

## Production integration and boundaries

The opt-in `integer_checked_workspace()` now uses this engine for scalar
negation/literal graphs, after the existing typed planner has admitted them.
It caches the prepared origin and reuses input and direction word buffers;
all other graphs retain their earlier arena execution. This is a new
specialized execution algorithm, not a proof of the old reverse arena.
The typed descriptor conversion, f64 bit conversion, dense output adapter,
allocation and outer plan selection are covered by regression tests and
source hashes, not by the raw-word theorem. The raw theorem is a scoped
complete graph-level L4 path. Strict whole-operation-group L4 remains open.
The default workspace remains unchanged. Signed zero in the new exact path
may differ from the historical multiply/accumulate reverse schedule.

## Reproducible audit

```sh
python scripts/run_rounded_arithmetic.py --mathlib /path/to/mathlib4 \
  --aeneas /path/to/aeneas --nightly /path/to/nightly \
  --output /tmp/axiomad-round101-audit --timeout 600 \
  --wide --v4 --negation-graph
```

The audit re-extracts production sources, compares the prior 240 extraction
blocks and all 30 new blocks to the checked snapshots, checks the fixed
40-target inventory, audits dependency closure and theorem premises, and
compares the reviewed contract lock. CI invokes this extension. The
round-101 validation freshly compiled/audited the six new modules and
reused prior audited dependency records. A complete clean CI rerun was
not performed. The Rust suite includes 2,048 independent forward graph
oracles and 256 typed workspace comparisons (128 graphs x two reuse modes).
