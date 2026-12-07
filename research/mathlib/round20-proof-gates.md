# Round 20: inverse-function certificates

Base: round 19 (`0658726dba7ecf7b09f4100e4bd090d6dc68412d`). Proof-only increment; no compiler or native runtime changes.

## Checked scope

| Module | New theorems | Scope |
|---|---:|---|
| InverseTrigCertificates | 8 | Full rational-input arctan range reduction via the zero, one and reciprocal branches; totality of the reducer; monotone interval composition; guarded asin/acos, including endpoints, with independent square-root brackets. |
| InverseHyperbolicCertificates | 6 | Sign-reduced asinh, acosh and atanh enclosures; exact first derivative contracts for asinh and acosh. |
| InverseNormalCertificate | 2 | Strict monotonicity of the integral-defined normal CDF; conditional soundness of a rational quantile bracket checked against both CDF endpoints. |

16 new theorem statements; 180 total registered cases and 848 total registered theorem statements. All three new source modules compiled with Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and `-DwarningAsError=true`. The import-based audit checked all 16 registered statements and found no missing or unexpected axioms (permitted: `propext`, `Classical.choice`, `Quot.sound`). The build reused existing round-19 and earlier dependency oleans; the historical 177 cases and isolated clean dependency rebuilds were not rerun. The runtime suites were not rerun because no runtime files changed.

## Guarantees and remaining limitations

- Arctan range reduction succeeds for every rational input and any nonnegative series orders. Its accuracy depends on the selected orders, not just successful reduction; the interval acceptance checker is still required for a requested tolerance. The small-series argument has magnitude at most 1/2. For the middle branch, `(x-1)/(x+1)` is used, and for large positive x the reciprocal is used. Negative inputs use odd symmetry.
- Asin/acos reject arguments outside [-1,1]. Interior arguments require a sound rational bracket for sqrt(1-x^2); a bracket including zero can be rejected by the quotient. Endpoints are handled separately by the certified pi enclosure. Relative accuracy near zero or cancellation in acos near one may require refinement.
- Asinh reflects negative inputs before taking the logarithm. Acosh admits x>=1, including its endpoint; atanh admits only -1<x<1. Square-root brackets must be supplied by a caller and checked. These are sound reference enclosures, not fast native functions. Only the two stated first derivative contracts are added; no blanket first/second derivative numerical certificate is claimed.
- For a proposed normal quantile bracket [lo,hi] and 0<p<1, the checker accepts only if an upper enclosure of Phi(lo) is <=p and a lower enclosure of Phi(hi) is >=p. Strict monotonicity proves every z satisfying Phi(z)=p lies in that bracket. This is a conditional enclosure theorem, not an inverse search algorithm or a new proof of existence of the quantile. The CDF quadrature may reject or give a wide interval; a tight bracket can require refinement. No correct rounding guarantee.
- Remaining special-function families include regularized incomplete gamma/beta, negative-domain gamma and its derivatives, atan2, general power domain semantics, higher polygamma, complete derivative numerical certificates and correct IEEE rounding. The native implementation and compiler correspondence and end-to-end AD rounding propagation remain separate obligations.

## Reproduction

Run `python scripts/run_mathlib_research.py --mathlib /path/to/mathlib4 --output /path/to/results --case-filter round20 --timeout 240` under the pinned Lean toolchain. The `round20-fixtures.lean` file can be executed with `lean -DwarningAsError=true research/mathlib/round20-fixtures.lean` once the research imports have been compiled in dependency order and LEAN_PATH includes the Mathlib and research oleans. The fixture file exercises 23 reference-value and rejection checks; it is not a native ULP or performance test. Seven Python registry tests passed.
