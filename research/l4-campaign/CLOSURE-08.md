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
