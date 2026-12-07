# Round 17: consolidated proof gates

This increment changes only Lean research cases, their registry and documentation.
It does not activate any optimization, change the portable IR or the native
runtime, or claim end-to-end verification. All theorems use the pinned Lean
4.36.0 / Mathlib revision and must pass strict compilation and axiom auditing.
The 10 new modules register 74 statements; the combined registry contains
165 cases and 690 theorem statements. Counts refer to registrations, not unique
mathematical facts or independently verified machine instructions.

## New checked contracts

| Module | Statements | Precise scope |
|---|---:|---|
| `GuardedNormalRewrite` | 9 | Canonical normal-region syntax and four explicit masks; recognition soundness/completeness for this language; source/fused equality, guard retention, fallback, contextual equality and first/second Frechet derivative equality. |
| `ReverseTracePairing` | 10 | Exact scalarized reverse-trace pairing invariant, repeated operands, local add/mul edges, lazy seeded sweep; assumes earlier edges and forward tangent consistency. |
| `V3IndexedWire` | 7 | Shape-indexed token grammar for copy, sum, elementwise add/mul, gather, scatter and broadcast; bounded serialization roundtrip and selected rejection properties, final output. |
| `Binary64Certificate` | 10 | Bit extraction/reconstruction, exact rational value of finite binary64 fields, special-value rejection, independent local result/error checker for add/sub/mul/div/FMA. |
| `SpecialFunctionCertificate` | 8 | Rational Taylor exp on abs(x) <= 1, transformed log on positive arguments, log1p on x > -1; analytic remainder and sound acceptance of reported approximations. |
| `CompressionHvp` | 6 | Directional derivatives of exact regression scores and componentwise compression-induced HVP error bounds for positive scale; bounded parameters and directions, no full-rank assumption. |
| `FusedLogLink` | 8 | Shared logit Bernoulli and shared log-rate Poisson with fixed observations; exact count aggregation, score, directional score derivative, fixed Poisson offset independence. |
| `NativeVectorPullback` | 5 | Row/column/coefficient occurrence-based JVP/pullback pairing, address bounds in mathematical naturals, and exact private-shard scatter/adjoint merge. |
| `CompressionRationalGate` | 8 | Exact rational statistics, compression budgets, pointwise value/gradient/HVP acceptance, exact equality-based cache reuse and stale-data rejection. |
| `QuotientError` | 3 | Denominator separation, reciprocal and perturbed quotient error including a supplied local rounding bound. |

## What the proof chain does and does not establish

* Recognition and contextual substitution: the exact normal syntax is a
  reference region language, not the production V3 DAG matcher. The source
  guard and supplied masks are preserved, not inferred from arbitrary Stan
  syntax or autodiff/data annotations. Equality of Frechet derivatives follows
  from equality of functions; interpreting those derivatives as classical
  model gradients/HVPs needs the appropriate differentiability domain.
* Native execution: reverse pairing is proved for a supplied valid scalarized
  trace with consistent forward tangents. Row-occurrence pullbacks account for
  repeated input and coefficient IDs. This is not a proof that every actual
  native instruction constructs the valid trace, or that its memory accesses,
  reuse, FFI and integer arithmetic refine it.
* Wire: the bounded token-level reference grammar is not the full V3 parser.
  Raw lexing, resource limits, physical layout/aliasing, native integer
  overflow, structured operators and all production instructions remain open.
* Binary64: finite bit patterns have exact rational semantics; nonfinite
  values are rejected and signed zeros agree as real numbers. Acceptance
  proves a checked local error, not that every CPU/GPU operation meets a
  proposed tolerance, rounding mode or IEEE exception policy. It does not
  model signed-zero-sensitive operations or all special cases. Certificates
  are not wired into execution. Total error propagation through native
  evaluation still needs to be established.
* Special functions: exp/log/log1p acceptance is independent of native libm on
  the stated domains. Full exp range reduction and efficient log reduction,
  lgamma/digamma/trigamma and other functions, and sound propagation into
  gradients/HVPs remain open. No uniform error bound for arbitrary libm calls
  is asserted.
* Compression: the rational gate bounds compression-induced error only. It
  checks the original and compressed coefficient statistics as exact
  rationals, with the supplied parameter/direction bounds and positive scale;
  it is not a verified floating QR implementation, nor a certificate of
  evaluation rounding. Actual represented factors and residual tail must be
  tied to the checker inputs. Exact cache equality is sufficient but is not a
  production fixed-data/dependency analysis or a collision-free hash proof.
* Distributions: the added Bernoulli and Poisson results concern shared scalar
  predictors and fixed observations, not the entire family of vectorized,
  weighted, truncated or hierarchical likelihoods. Stan proportional masks,
  support/exception semantics and other overloads remain unproved.
* Parallel execution: exact private shard contributions can be merged even
  when indices repeat. This does not establish thread race freedom, GPU
  barriers, determinism in binary64, reduction overflow or a profitable
  execution schedule. Round-16 reduction bounds require sound local errors.

## Remaining mandatory release gates

1. Define the actual complete portable instruction semantics and resource /
   memory layout validity; connect the raw production parser and writer to
   the typed specification. Establish total validation for malformed inputs.
2. Prove native instruction-to-reference refinement (value, JVP, reverse,
   HVP), including actual trace construction, traversal/liveness, all aliases,
   memory arithmetic and workspace reset. Close the FFI and unsafe boundaries.
   For parallel backends additionally establish partition coverage and race
   freedom, with documented deterministic/error-bounded reduction semantics.
3. Connect the real compiler pattern recognizer, mask and data-dependency
   analysis, guard/shape validation and fallback to the checked substitution
   theorems. Include Stan parameter transforms/Jacobians and precise target
   conventions. Verify every supported likelihood overload separately.
4. Provide binary64 rounding and exceptional-domain semantics or sound
   translation validation of actual operation traces. Compose local error
   bounds through forward/reverse/mixed execution. Supply practical verified
   range reduction and special-function certificates; ensure any fallback is
   correct and independently checkable. Prove native certificate checker
   correspondence and outward rounding if used instead of exact rationals.
5. Connect actual fixed-data analysis, immutable input lifetime, computed QR
   factors and statistics to the rational certificate, then bound full
   evaluation rounding. Enforce admission/fallback over the actual parameter
   and direction domain. An approximation error certificate alone is not a
   proof of sampling from the original exact posterior.
6. Expand proof coverage of remaining primitives and distributions and
   exercise frontend/runtime cross-language conformance, including invalid
   shapes and numerical edge cases. Keep actual optimized Stan comparisons,
   independent derivative tests and statistical sampling tests as separate
   evidence, not replacements for the proof gates.

The full pre-existing Mathlib registry is not re-audited in this increment.
No runtime code or benchmark configuration is changed. Performance work
remains deferred until the relevant compiler and execution gates are met.
