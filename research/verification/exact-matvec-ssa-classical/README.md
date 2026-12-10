# Rounds 126–127: exact classical nonlinear matrix SSA AD (scoped L4)

The existing native `exact_matvec_ssa::exact_matvec_ssa_ad` evaluates
`f(A,x) = g(Ax)` for a row-major rectangular all-active matrix and vector
and a chronological downstream scalar add/sub/mul graph. The final tape
position is the scalar objective. Output pairs are the objective value/JVP,
vector gradient/HVP, then row-major matrix gradient/HVP.

`NativeExactMatvecSsaCalculus` proves the chain rule on the actual
matrix/vector path (not an affine approximation of `A*x`), with independent
coordinate partial derivatives of the composed objective.
`NativeExactMatvecSsaClassicalProof.classical_complete` connects the
native wrapper's unique ordered admission policy to that classical output
contract, with no extra caller premises. Accepted words have zero real
error. Rejection is allowed for inexact intermediate arithmetic even when
the final mathematical answer would be representable. Resource caps are
logical bounds; heap failure is not modeled. Only words actually read are
subject to rejection; unread words are zero-extended in the model.

The 16 target theorems and their full dependency source closure are locked
against **both** the Round 124 scalar classical and Round 125 matrix wrapper
proof locks. The earlier APIs and locks remain unchanged.

Audit with `scripts/run_exact_arithmetic.py` and the preceding flags
`--sum --dot --matvec --pullback --matvec-hvp --matvec-all --matvec-graph
--matvec-dynamic --matvec-active-all --ssa-forward --ssa-reverse --ssa-seeds
--ssa-transpose --ssa-classical --matvec-ssa-wrapper --matvec-ssa-classical`.
The required toolchain paths are documented by `--help`.

This scope does not include extra opcodes, arbitrary shaped DAGs, general
rounded arithmetic, multiple selected outputs, inactive inputs, V3/V4
lowering, SIMD or FFI. It is not a whole-operation-group L4 promotion.
