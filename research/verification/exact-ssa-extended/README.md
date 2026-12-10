# Rounds 128–135: extended exact scalar SSA

The new public Rust module `exact_ssa_extended` supports nine operations:
add/sub/mul, negation, square, reciprocal, division, FMA and square root.
All initial scalar input words are active. Instruction references are
absolute chronological tape indices. The final position is the objective.
`exact_ssa_extended_ad` returns the existing `SsaResult` forward and reverse
traces, or atomically rejects. The original verified `exact_ssa_ad` is
unchanged.

Each node obtains its value/JVP and local pullback coefficient/directional
coefficient from the existing integer exact jets. The reverse sweep visits
nodes in descending order and accumulates every edge in left-to-right
order, including repeated unary/binary/ternary targets. Exact admission is
conservative: all required local jets, ordered products and accumulations
must admit. For example, a positive square root can reject when its local
derivative is inexact. This FMA policy is exact intermediate arithmetic,
not general hardware fused rounded arithmetic. Dead nodes are evaluated
and can reject. A cap of 1,048,576 positions bounds logical tape size,
not total memory or allocation failure.

`ExactSsaExtended.lean` is the reviewed combined Charon/Aeneas extraction
of the extension and nested negation dependency. The extraction check
compares all 337 previously reviewed declaration blocks before checking
this snapshot (40 new blocks). Run the existing exact arithmetic audit
with `--extended --sum --dot --matvec --pullback --matvec-hvp --matvec-all
--matvec-graph --matvec-dynamic --matvec-active-all --ssa-forward
--ssa-extended-extraction`. The generated module compiles, but this alone
is not an end-to-end proof of the extended AD graph.

`NativeExactSsaExtendedEdges` proves the shared extracted accumulation
and `reverse_node` against an independent ordered list policy. The
policy has a unique result and rejects on failed product, invalid target
or failed sum. Optional edges execute sequentially against the updated
list, even when they alias. The single-edge accepted write preserves list
length. Eight targets are locked with no extra premises on
`reverse_node_spec`. This is a supporting native proof; it does not yet
establish local coefficient provenance, the whole reverse loop or classical
derivatives for the extended graph. To reproduce the edge lock, also pass
`--ssa-reverse --ssa-extended-edges`. The exact arithmetic runner checks the
prior reverse lock and the reviewed local arithmetic source closures.

`cargo test --offline --test exact_ssa_extended` checks 512 mixed-op
independent forward-differentiation cases, repeated FMA edges, malformed
indices, domain failure and reverse-only rejection. General graph-level
native refinement, local curve correspondence, full classical gradient/HVP
and rounded arithmetic remain open. No new scoped L4 is claimed here.

**Rounds 131-133 update:** the full native admission and traversal policy
is now verified and locked separately in
[`exact-ssa-extended-native`](../exact-ssa-extended-native/README.md).
Run the previous flags plus `--ssa-extended-native`. The remaining gap
is classical graph derivative correspondence, not word-level traversal.

**Round 134 update:** independent real chain rules and global transpose
pairing are locked in [`exact-ssa-extended-calculus`](../exact-ssa-extended-calculus/README.md).
Use `--ssa-extended-calculus` in addition to the native flags and the
prior transpose audit.

**Round 135 update:** the public exact nine-operator graph now has complete
scoped L4 classical refinement in
[`exact-ssa-extended-classical`](../exact-ssa-extended-classical/README.md).
Add `--ssa-extended-classical` to reproduce the 42-target lock. The earlier
open obligations above describe historical milestones. General rounded,
shaped and public V3/V4 execution remain outside this scope.
