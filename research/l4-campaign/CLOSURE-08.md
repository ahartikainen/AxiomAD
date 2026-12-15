# Closure 08: transport the dense-core contract through the native wrapper

This patch is stacked on Closure 07. Closure 06's three hosted workflows are
confirmed successful. Closure 07 was not visible on the remote at preparation;
its earlier local verification receipt is not a hosted receipt.

## New checked component

`NativeSeededTransport.lean` lifts any successful dense-core postcondition
with the full adjoint tape shape through `seeded_wrapper_exact`. The generic
postcondition is an explicit theorem argument, not a new axiom. The proof
retains the masked input witness, preserves the primal tape and specifies the
entire projected adjoint tape by the independent list projection. The
projection is admitted whenever the already shape-correct core succeeds.
`project_get` provides its dependent-index form. Both theorems were checked
locally with Lean 4.36.0, warnings as errors, using the prior extraction whose
SHA-256 matches Closure 07's lock. Their axiom sets are foundational only.

## Candidate classical/numerical specialization

`NativeSeededClassicalProof.lean` specializes that bridge to the previous
dense-core classical theorem. It targets certified value and directional jets,
weighted partial derivatives along the activity-masked input line, numerical
certificates for the whole projected adjoint tape, and exact zero words for
inactive inputs. This **is a candidate**: the complete specialization and its
25-module classical replay have not yet been checked in this local session.

`run_closure08.py` first freshly runs the complete locked Closure 07 native
audit, including its extraction mutation probes. It then replays the transport,
the 25 source-hash-checked classical dependencies and the needed prefix of the
Closure 03 dense-core proof. Only generated extraction import routing changes;
all proof bodies in that prefix are retained. The candidate must pass the Lean
kernel, warnings-as-errors and foundational axiom checks. It emits theorem
fingerprints for review; a successful exploratory run is not an automatic new
certification lock. It must not be used to promote the production registry.
The existing Closure 07 compiled regression task is carried unchanged in the
new manifest. No production code, prior proof lock or registered maturity
claim is modified.

Apply Closure 07 before this patch. Either run Closure 07 independently first,
or run `current` after applying both patches: the Closure 08 native audit
subsumes the Closure 07 native replay, and the unchanged regression task is
included. Record successful run receipts with the existing atlas generator;
never record a local or failed run as hosted success.

## Retry 01: native bind compatibility

Hosted batch #41 (run `49625834125`, commit
`f8176b7b2f21b5b910bacd8f79c3a411314b95f9`) was incomplete. Its independent
Closure 07 compiled regression task passed (43 tests and three mutation
controls), and its classical-bridge task completed the fresh locked Closure 07
extraction, proof replay and mutation checks as well as `NativeSeededTransport`.
The latter task stopped in `NativeRoundedEndpointProof`: `bind_tc_ok` did not
simplify the binds in the full native extraction. The specialization was not
reached. Do not record that incomplete batch in the reviewed full-run ledger.

The retry adapts the exact affected tactic lines in the temporary replay
sources, *after* verifying each historical source hash. The full extraction
uses the native `Std.bind` form, whose simplification theorem is `bind_ok`.
The endpoint module needs three such changes and the bounds module one. The
historical source files, generated snapshot definitions, theorem statements,
production code and contract locks remain unchanged. The manifest checks the
exact transformed source hashes and the adaptation inventory. No linter,
axiom check, proof goal or certification gate is disabled.

The versioned `l4-expansion-05-07-closure-08-retry-01.json` manifest runs only
the failed classical bridge task. It retains the required fresh exact-wrapper
replay and all previous success gates. The successful independent Rust
regression is not rescheduled. The atlas continues to count only successful
full-manifest receipts as reviewed evidence; the partial success is recorded
here rather than promoted to a new registered L4 path.

Local validation of Retry 01 recompiled the exact archived extraction from
run #41 (SHA-256 matches the Closure 07 extraction lock), replayed all four
wrapper support/proof modules and matched all 233 of their declaration
fingerprints. All 25 historical classical modules, the retained dense-core
classical proof and the two new classical wrapper targets passed Lean 4.36.0
with warnings as errors and the kernel axiom audit. The final specialization
needed only five deprecated `if_pos`/`if_neg` theorem names replaced by
`ite_eq_left`/`ite_eq_right`; its statement and postcondition are unchanged.
The retry gates additionally bind the two transport, one dense-core and two
classical target fingerprints from the local replay. These are exploratory
retry expectations, not new production certification registrations. A new
hosted fresh-extraction replay of this repaired chain is still required.
