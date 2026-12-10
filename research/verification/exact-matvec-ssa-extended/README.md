# Round 137: exact matrix-vector wrapper for the extended scalar SSA engine

`exact_matvec_ssa_extended::exact_matvec_ssa_extended_ad` uses the existing
exact row construction, nine-operation scalar SSA engine and active-seed
matrix pullback to return an objective value/JVP followed by vector and
row-major matrix gradient/HVP pairs. Shapes, chronology, the 1,048,576
position/output cap and all exact arithmetic policies can cause rejection.
No partial result is exported.

The 16 locked theorem targets cover the native wrapper policy and
conditional real calculus. The native wrapper policy proves the call chain, row input ordering, seed
projection, complete acceptance/rejection and output ordering. Its separate
real calculus proves the downstream chain rule and coordinate partials
conditional on `TraceOK` at the specified real point. Native local and
scalar AD contracts are inherited without changing their locked sources.

The final classical derivative correspondence for this integrated wrapper
is **not** registered as a scoped L4 path. In particular it must transfer
native row curves into the extended graph and use eventual domain validity
along the original matrix/input line to obtain each classical HVP.

CI: append `--matvec-ssa-extended` to the complete exact arithmetic audit.
