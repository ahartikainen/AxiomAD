# Rounds 118-120: experimental exact reverse SSA and integrated matrix-vector AD

The Rust implementation `exact_ssa_ad` returns an atomic forward/reverse
trace over chronological scalar add/sub/mul instructions, and
`exact_matvec_ssa_ad` composes that graph with active row-major A*x inputs.
The last tape position is the scalar output. The wrapper returns the final
value/JVP and vector then row-major matrix gradient/HVP pairs. It generates
cotangent pairs by a descending reverse sweep; left and right edges are
accumulated sequentially, including repeated operands. It uses the round
116 active-cotangent array routine. Each intermediate operation must admit
exactly; failure of any stage rejects the complete result. Dead operations
are still evaluated, so their arithmetic can cause rejection. Limits bound
logical tape/output sizes, not all allocation or runtime costs.

The `ExactMatvecSsa.lean` snapshot is freshly extracted native code, NOT a
proof of its integrated gradient/HVP semantics. The reverse traversal,
classical gradient bridge, downstream seed provenance and wrapper
refinement remain open. No scope promotion is justified by tests alone.
The existing typed and structured engines are unchanged. General rounded
arithmetic, additional opcodes, multiple outputs, inactive inputs, V3/V4
lowering and heap failure are outside this experimental path.

`cargo test --offline --test exact_ssa` exercises malformed shape/index/
opcode, exact-admission rejection and independent i128 forward-mode
reference comparisons of shared graphs, including 1,024 random scalar
and 256 matrix-vector cases.
