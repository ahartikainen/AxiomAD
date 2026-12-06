# Contributing

Keep changes small and independently reviewable. The Lean semantics are the
contract for future backends. Implement a mathematical reference and proof
before optimizing a kernel; prove refinement or document the exact gap.

## Checks

```sh
python scripts/check.py
```

Lean 4.36.0 is pinned in `lean-toolchain`. Do not change toolchain pins or
introduce external dependencies silently. All proofs must compile with
warnings treated as errors, and both axiom audits must pass. Do not use
`sorry`, `admit`, `native_decide` in library proofs, custom axioms, or opaque
unjustified claims. The standard Lean kernel axiom allowlist is documented in
`docs/verification.md`.

New rewrites should have value and derivative-preservation proofs, positive
and counterexample tests, explicit domain assumptions, and a numerical-policy
classification. Never treat a real algebraic identity as automatically safe
for finite-precision arithmetic.

For performance changes, include a benchmark with varying inputs and an exact
reference check, measured preparation and execution time, and memory effects.
Do not add fixed CI timing assertions on shared runners. Extend the deterministic
model suite with any regression that reveals an algorithmic weakness.

Use small commits with imperative subjects. The default CI runs on Linux;
run the manual portability workflow before claiming platform support.
