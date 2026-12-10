# Round 124: classical exact scalar SSA gradient and HVP

The independent `along` evaluator constructs the scalar objective on arbitrary
real input curves. The `partialCurve` definition differentiates that composed
objective along an input coordinate, at points on the original affine input
line. It contains no reverse derivative recurrence. The transpose identity
specialized to these basis perturbations proves `adjoint_partial` at every
point on the line. Together with the exact native adjoint-curve correspondence,
`classical_complete` proves complete ordered admission and the classical value
and JVP trace plus the classical gradient and Hessian-vector coordinates at
every initial active input. Returned internal adjoint pairs still follow the
independent reverse recurrence. No external numerical candidate is assumed.

This scope is the direct raw binary64 all-active add/sub/mul scalar SSA API,
with the last tape position as the sole scalar objective, cap 1,048,576, exact
arithmetic on all admitted prefixes and atomic rejection. It does not cover
rounded arithmetic, multiple outputs, additional opcodes, arbitrary shaped
operators, public V3/V4 lowering or allocation failure. The matrix wrapper's
end-to-end classical objective chain rule remains a separate obligation.
Audit with `--ssa-classical` after `--ssa-transpose` and all prerequisite flags.
