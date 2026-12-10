# Rounds 138–140: experimental rounded scalar SSA and interval foundations

The separate `rounded_ssa` module exposes `rounded_ssa_forward` and
`rounded_ssa_ad` for the same nine-operation chronological scalar code as
the exact engine. Each value/JVP/adjoint/directional adjoint is an estimate
and two finite raw binary64 endpoint words. It uses existing integer-only
nearest-even arithmetic. Endpoint rounding is padded by one representable
neighbor; multiplication/division use four corners, FMA uses eight. The
seeded reverse sweep accumulates all edges, including shared operands.

The API rejects invalid/nonfinite inputs, references, nonfinite intermediate
words or outward endpoints, intervals containing zero for division and
intervals not strictly positive for square root. It also checks the tape cap
and rejects atomically. Interval dependency loss can cause rejection even
when the underlying real expression is defined. The rounded forward API
also constructs local derivative coefficients, so its admission is not a
minimal forward-only policy. No allocation-failure guarantee is claimed.

The 17 locked targets in `RoundedSsaIntervals.lean` establish independent mathematical enclosure
rules: nearest-rounding neighbors, real interval arithmetic, value/tangent
pair multiplication and addition, reverse-edge accumulation and absolute
error conditional on an enclosure. It does **not** establish that the Rust
raw-word endpoints implement these rules, or that its whole graph outputs
contain the classical derivatives. The reviewed `RoundedSsa.lean` snapshot
is freshly extracted, not a proof of its numerical behavior. No scoped L4
promotion, completeness guarantee, or certified rounded bound is claimed.

`check_rounded_ssa.py` compares all returned coordinates to an independent
200-digit Decimal forward-AD calculation. It is a regression oracle, not
a formally certified exact real reference. Rust tests include repeated edges,
subnormals, signed zeros, nonfinite inputs and conservative domain rejection.

CI: use `--matvec-ssa-extended --rounded-ssa` with the full exact audit,
followed by the existing fresh wide-arithmetic audit and the rounded oracle.
