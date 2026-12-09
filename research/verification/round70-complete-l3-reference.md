# Round 70: complete scoped L3 reference coverage

## Scope and evidence

The milestone is all 39 entries of `maturity.json` at reference level 3.
It is not a census of every Stan overload or a promotion to native level 4.
The original 27 L3 entries retain their historical scoped evidence. Three
arithmetic entries (`sub`, `div`, `sqrt`) now explicitly reference the
Round 68/69 finite-word acceptance and local-jet proofs. For these entries,
all 62 audited Rust source hashes, all 46 non-generated Lean module hashes,
the native registry, the specification lock and both audit sources were
compared against the successful Round 69 native report. No native source,
contract or specification was modified in this round.

## Executable reference algorithms

- `DensityExpressionReference.lean`: independent exact-rational point and
  interval interpreter, using the existing certified elementary, pi and
  gamma-family enclosures. Structural induction proves enclosure soundness,
  seeded first differentiation, validity of the first derivative expression,
  and the mixed second directional derivative. No rounded candidate enters
  the reference calculation. Gamma-family arguments must have singleton
  rational bounds; the elementary series order and gamma-tail depth are
  independent finite budgets. The interpreter may reject rather than return
  an unjustified result. The generic derivative interpretation has explicit
  domain and supported-expression hypotheses.
- `ScalarDensityReference.lean`: standard normalized scalar Cauchy,
  lognormal, logistic, Bernoulli-logit, Poisson-log, gamma (shape/rate) and
  beta log probabilities. Support checks imply the derivative hypotheses.
  The normalized formula is independently specified over the reals; the
  executable reference encloses its value, its fixed seeded directional
  derivative and its second mixed directional derivative. Unit directions
  recover score/Hessian entries; a fixed direction and a basis direction
  give a Hessian-vector component. The acceptance gate checks exact-rational
  reported candidates against the proved enclosures and absolute tolerance.
  Discrete observations are fixed. Invalid domains or insufficient budgets
  return rejection. Full vector/broadcasting, boundary conventions,
  Stan `propto`, native floating-point error and native caller refinement
  remain separate obligations.
- `ExecutableOptimizationReference.lean`: exact-rational scalar constant
  folding preserves results and eager failure, including missing inputs and
  division by zero. A pure pointwise chunk/tail lane scheduler preserves the
  exact ordered list of outcomes for any positive width, including errors.
  These are executable reference algorithms, not extraction/refinement proofs
  of the native shaped folder or AVX2/AVX-512 instructions.

Three new ordinary research cases register 25 theorem statements. The
Mathlib research workflow also runs the maturity and implementation-census
checks. The test freezes the 39-group milestone while allowing additional
operations to enter the registry below L3. Each new promotion references
its evidence case(s) and registered theorem names. The census now explicitly
includes the two optimization labels, with their already available scoped
Rust paths, rather than counting them as new native implementations.

## Native L4 boundary

The certified arithmetic workspace from Round 69 is still the nearest
substantial L4 candidate. The outstanding obligations include signed
absolute rounding budgets, graph-wide propagation of primal, tangent,
adjoint and mixed-adjoint errors, and complete dispatch, representation
and access correspondence. The numerical checker rejects unaccepted
candidates; add/sub/FMA may conservatively reject large exponent gaps.
No native L4 field has been promoted. Proofs of local arithmetic and the
new exact-rational references do not imply complete native execution.

## Validation

Fresh `run_research_audit.py --case-filter round70-l3 --jobs 1` passed
13/13 cases: three new cases and ten dependencies, 135 registered theorem
statements, 679 local declarations and 358 local theorem declarations, no
unexpected axioms, no blocked or unattempted cases. The three new modules
account for 441 local declarations, 212 local theorem declarations and 25
registered statements. The auditor reports three unsafe declarations in the
new modules (Lean-generated declarations; no handwritten unsafe code).
The eight density fixtures and five invalid continuous support checks passed;
an independent 80-digit calculation confirms the fixture targets. Core Lean
build and tests, research harness tests, maturity/float trace tests, inventory
tests and native integrity policy tests passed. All thirteen audited source
snapshots match the repository. The audit was taken from the Round 69 baseline
working tree with the new reference files, not from a clean post-commit build.
The historical 27 L3 scopes and prior native audit are not fresh rebuilds.
Native code and native contract locks are unchanged; Rust regressions,
performance, full historical Mathlib/FloatSpec and remote CI were not rerun.

The repository has 299 ordinary research cases (2352 ordinary theorem
registrations), 77 FloatSpec registrations and 379 native registrations,
2808 registrations in total. The implementation census has 169 labels
including the two newly listed optimization labels; 92 still need dedicated
implementation or integration. The census is not a maturity census.
