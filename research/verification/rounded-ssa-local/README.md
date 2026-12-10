# Round 148: native rounded local SSA derivative jets

This stage connects the actual native `rounded_ssa.local` dispatcher to an
independent real local-jet reference for all nine `Instruction` constructors.
No runtime algorithm is changed. Each successful result has:

- admitted operand indices within the input trace;
- a valid finite value and directional derivative enclosure;
- a valid finite local coefficient and directional coefficient enclosure for
  every operand occurrence, in the original order, including repeated indices;
- nonzero real denominator for reciprocal/division, or a strictly positive
  real operand for square root.

The numerical claim is conditional on the supplied trace already enclosing
the given real value/direction pairs. This relation belongs inside the
postcondition; no caller-side assumption is needed to establish the extracted
function's total specification. The conditional form is essential for the
forward and reverse invariants in round 149. Admission is conservative: the
contract does not assert that every mathematical-domain input is admitted.

## Reference jets

For real operands x, y, z and directions dx, dy, dz:

| Opcode | Value | Direction | Local coefficients | Directional coefficients |
|---|---|---|---|---|
| Add | x+y | dx+dy | (1,1) | (0,0) |
| Sub | x-y | dx-dy | (1,-1) | (0,0) |
| Mul | xy | dx*y+x*dy | (y,x) | (dy,dx) |
| Neg | -x | -dx | -1 | 0 |
| Square | x^2 | 2*x*dx | 2*x | 2*dx |
| Reciprocal | 1/x | -dx/x^2 | -1/x^2 | 2*dx/x^3 |
| Div | x/y | (dx*y-x*dy)/y^2 | (1/y,-x/y^2) | (-dy/y^2,2*x*dy/y^3-dx/y^2) |
| Fma | xy+z | dx*y+x*dy+dz | (y,x,1) | (dy,dx,0) |
| Sqrt | sqrt(x) | dx/(2*sqrt(x)) | 1/(2*sqrt(x)) | -dx/(4*sqrt(x)^3) |

The algebraic reference does not repeat the native rounded evaluation order.
For reciprocal, division and square root, real algebra derives the canonical
formulas from the already-proved interval operations. For FMA the value
uses the native fused interval operation while the tangent follows the
separate multiply/add sequence. Each proof carries finite endpoint validity
through every admitted operation. No assumption of exact intermediate
floating-point arithmetic is introduced.

The local specification is a formula-level enclosure contract, not yet a
classical proof about the full differentiated graph. No L4 maturity entries
are promoted. Round 149 will prove the chronological forward trace and
ordered reverse accumulation enclosures; round 150 will connect them to
classical derivatives and explicit numerical error bounds. The outstanding
round 141 standard-layout lock remains unchanged.

## Reproduction

```sh
python3 scripts/run_rounded_ssa_local.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly-sysroot --output /tmp/rounded-local-audit
```

The output directory must not already exist. The runner reproduces rounds
144–147 from fresh extraction, checks all reviewed declaration bodies,
projects only the twelve required unmodified declarations, audits the local
kernel and checks the new contract lock. The `Instruction` enum has the
same compiler-generated constructor-index helper as the prior exact SSA
projection. The audit permits only that known generated helper and rejects
any target proof dependency reaching it. The focused Rust test checks
exactly representable value/JVP/gradient/directional-gradient reference
components for all nine opcodes, plus unused input positions and final seed.
Tests are not a substitute for kernel verification.
