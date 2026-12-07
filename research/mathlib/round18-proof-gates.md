# Round 18: numerical range-reduction certificates

This increment adds executable exact-rational reference checkers and their
Lean/Mathlib soundness proofs. No compiler, Rust, numerical-policy, or
benchmark code changes. Counts are registrations, not unique mathematical
facts or native implementations. Prior registrations are unchanged.

## New contracts

| Module | Statements | Precise scope |
|---|---:|---|
| `BinaryRangeReduction` | 30 | Checked dyadic exponential reduction with uncertainty in log(2), automatic nearest-index guard for abs(x) <= 1024, adjustable log(2) order >= 8, conservative binary64 input tails, exact numerator/denominator bit-length log normalization to [1/2,2], uniform logarithmic remainder. |
| `StableRangeCertificates` | 22 | Exact rational endpoint arithmetic, monotone log enclosure, expm1/log1p, stable softplus/sigmoid/log-sigmoid/complement and curvature using exp(-abs(x)). |
| `StableReductionCertificates` | 11 | Automatic list maximum, repeated-lane-preserving shifted sum, positive denominator floor, nonempty log-sum-exp and individual softmax certificates. |
| `ElementaryRangeCertificates` | 7 | Sign-aware scaling, monotone exp enclosure, positive-base real powers, negative-domain log1mexp, logit by exact ratio, independent square-root bracket and result acceptance. |
| `NativeRangeAdmission` | 5 | Finite bit-decoded input and output certificate with absolute-plus-relative tolerance relative to the exact result; general unary soundness and exp/log instantiations. |

## Key numerical choices

* The central exp reducer uses `k=floor(x/logApprox(2,l)+1/2)`, not a
  floating approximation whose accuracy is assumed. The interval for
  `x-k*log(2)` includes `abs(k)*logRadius(2,l)`. Both endpoints are
  checked against [-1,1], enclosed with the exp series and scaled by
  exact rational `2^k`. For all rational abs(x)<=1024, l>=8 and n>0,
  automatic selection passes the guard. `expFull` uses l=24 by default;
  the explicit `expAutoPrec` permits refining both orders independently.
* `expFull` is total for rational x<710 and n>0. For x<=-746 the true
  result is at most 2^-1075; an interval from 0 to this bound is returned.
  For x>=710, `expFull` rejects and the exact real result exceeds 2^k
  for every integer k<=1024. These are conservative cutoff proofs, not
  the exact IEEE overflow or underflow rounding classification. The
  negative-tail enclosure does not shrink with series order, and the
  central default log(2) order can limit achievable tolerance.
* Log uses integer bit lengths and exact rational scaling; for x in
  [1/2,2] it uses k=0, preserving near-one behavior. The transformed
  mantissa has abs(z)<=1/3 and radius <= (9/4)*(1/3)^(2*n+1).
  The full radius includes abs(k) times the independently bounded
  log(2) error. Positive rational inputs are always admitted to an
  enclosure; nonpositive inputs are rejected.
* expm1 and log1p use exact rational subtraction/addition before
  enclosure checking. The sigmoid curvature uses t/(1+t)^2, not
  subtracting a rounded sigmoid from one. Logit uses a single log of
  x/(1-x), avoiding cancellation between independent log intervals.
* Shifted log-sum-exp preserves list multiplicity and chooses an actual
  maximum; it certifies a denominator >=1. Empty input is rejected.
  The helper `shiftedSum` is sound for the intended shifted sum only
  under its supplied maximum guard; `logsumexpFull` and `softmaxFull`
  establish that guard themselves. The denominator is recomputed in
  the reference checker, not a native caching or reduction algorithm.
* Native admission checks exact rational interpretations of both
  finite binary64 bit patterns. For an enclosure [l,u], the lower
  bound on abs(exact) is max(0,l,-u). Consequently acceptance implies
  `abs(reported-exact) <= atol + rtol*abs(exact)` with nonnegative
  tolerances. The checker does not assume the reported value is correct
  in order to compute the relative budget.

## Conformance fixtures

The NativeRangeAdmission source contains 56 input/output bit-pair
fixtures generated independently using Python's math library and stable
formulas. They are executable checks, not premises of the theorems.
Mixed tolerances are 2^-1074 absolute and 2^-49 relative; this is not a
correct-rounding or ULP guarantee. Cases include ordinary and extreme
exp, zero, underflow and subnormal results, max/min normal and minimum
subnormal log inputs, neighbors of one, tiny expm1/log1p, values near
log1p's -1 boundary, saturated sigmoid and curvature, logit at 1/2,
and negative log1mexp. Additional fixtures cover deliberately wrong
results, NaN/infinity rejection via finite decoding (infinity tested
here, NaN in the existing Binary64Certificate fixture), invalid domains,
empty reductions, duplicates, extreme log-sum-exp, power and sqrt.

## Remaining numerical obligations

* The executable checker and mathematical enclosures are proven sound,
  not complete: valid native answers may be rejected by an enclosure
  that is too wide, or because a guard/tolerance is unsupported.
  `powFull` and `log1mExpFull` may reject uncertain domains/ranges.
  sqrt accepts a checked bracket; it does not construct one. Nonpositive
  base real powers and zero-power corner cases are not covered here.
* No actual f64 implementation or hardware instruction has been proved
  to refine these checkers. Signed-zero-sensitive behavior, NaNs,
  exceptions, rounding modes, correct rounding at halfway points and
  the exact binary64 overflow/underflow thresholds are separate gates.
* Exact rational evaluation is an independent certification reference,
  not the desired fast native hot path. Resource bounds, outward-rounded
  dyadic interval alternatives, SIMD/GPU implementations and correspondence
  of their bit extraction and certificate checks remain open.
* The current proofs certify the listed numerical functions at exact
  decoded inputs. Propagating uncertainty through every native AD trace,
  parameter transform, reverse gradient and HVP (including softmax's
  entire Jacobian/HVP) is still an implementation-level gate.
* Full numerical contracts for log-base variants, trigonometric argument
  reductions, gamma/log-gamma/digamma/trigamma, erf/normal CDF and tails,
  and other special functions are not supplied by this increment. Their
  existing mathematical identities are not numerical approximation proofs.

The full pre-existing 165-case research suite and Rust/Python runtime
suites are unchanged and are not rerun by this proof-only increment.
