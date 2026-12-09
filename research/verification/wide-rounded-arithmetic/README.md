# Rounds 97–98: unrestricted finite add, sub, and FMA

The public `wide_rounded_arithmetic::{wide_add_words,wide_sub_words,wide_fma_words}`
functions in the actual Rust crate return `Some(word)` for every finite input
combination and `None` for any nonfinite input. Infinity is an output when an
exact finite-input result rounds beyond the finite binary64 range. Signed zeros
and subnormal midpoint ties are included. No float candidate or external
verifier is used at runtime.

## Why no multiword allocation is needed

For nonnegative dyadics A >= B, compare A+B to C. If C < A, the sum is
larger; if C = A, only B's zero status matters; if C > 2A, the sum is
smaller. Otherwise A < C <= 2A. Align only A and C and subtract A from C,
then compare B to that exact difference. In this last case, the aligned
coefficients fit: when A is shifted to C's exponent it is <= C's coefficient;
when C is shifted to A's exponent it is <= twice A's coefficient. With the
proved input coefficient bound of 2^110, all machine arithmetic fits u128.
Opposite signs use the equivalent comparison of the larger term against the
smaller term plus the midpoint. This removes arbitrary exponent-gap alignment
restrictions without big integer allocations. Exponents are not truncated.

The rounding loop uses the same strictly increasing binary64 midpoint lattice
and parity convention as the round-96 proof, including the virtual overflow
neighbor. FMA forms the exact coefficient product and shifts the addend to
common 2^-2148 units; it rounds their exact sum once. The proof of
`sumMag_signed` connects the sparse magnitude/sign policy to the exact signed
integer sum. `sumNegative_zero` captures the signed-zero tie rule.

## Formal scope

`NativeWideRoundedProof.wide_add_total`, `wide_sub_total` and `wide_fma_total`
are total weakest-precondition contracts of the extracted public Rust functions
with no additional propositional premises. Each asserts both nearest-even
correctness and an iff for admission on finite inputs. The underlying pinned
Lean/Mathlib/Aeneas/Charon model and compiler remain trusted. The proof does not
establish full IEEE handling of nonfinite operands, flags, alternate rounding
modes, or AD jet and V4 graph execution. The original bounded kernels and the
existing V4 candidate/certificate provider remain unchanged. No whole-operation
L4 or additional AD-jet L4 promotion is made.

## Reproduction

Run from the repository root with the pinned tools on PATH:

```sh
python3 scripts/run_rounded_arithmetic.py --wide \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/nightly --output /path/to/new-audit --timeout 600
(cd research/runtime/rust && cargo build --locked --offline --release --example wide_rounding_probe)
python3 scripts/check_wide_rounded_arithmetic.py \
  research/runtime/rust/target/release/examples/wide_rounding_probe \
  --output /path/to/new-audit/wide-integer-oracle.json
```

The first command audits the existing round-96 closure, checks its existing
lock, freshly extracts the wide module, then audits the new proof module and
checks its separate lock. CI invokes this route. The oracle independently
rounds exact Python integers using bit length and quotient/remainder, not the
Rust midpoint search. The initial local audit reuses source-matched round-96
declaration records; it is not a full clean CI run.
