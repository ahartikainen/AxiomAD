# Local agent development guide

Read [AGENTS.md](../../AGENTS.md), [product specification](../../docs/product-spec.md),
[contribution rules](../../CONTRIBUTING.md) and [roadmap](../../ROADMAP.md).
This directory is a **planning and handoff interface**, not a new verification
registry. It is designed to work with local coding agents and small context
windows without any model-specific runtime or external Python dependency.

## 1. Discover one task

From a clean checkout containing this guide:

```bash
python scripts/agent_tasks.py check --paths
python scripts/agent_tasks.py list
python scripts/agent_tasks.py show closure09-audit
```

`list` shows prioritized starter tasks; `show` returns the bounded task card,
actual source paths, write scope (an instruction, not a filesystem sandbox),
steps, acceptance criteria and linked canonical contracts. `--json` before
the subcommand emits machine-readable output, including the inventory source.

Fourteen initial tasks cover the current extremum preparation campaign, strict
extremum and selected-output derivative routes, matrix/SD adapters, shared scope
and trust, allocator/provider gaps, facade lowering, and statistical/operation
expansion. The catalog is deliberately small. It is not a replacement for the
1,341 historical obligations and does not declare any of those items closed.

The current candidate on the inspected branch is
`research/proof-batches/l4-expansion-05-07-closure-09-100.json` (100 theorem
candidates). The default pointer at the inspected commit still selects
Closure 08 retry 01. Inspect Git and Actions for newer evidence. Closure 09
helper proofs, even if all pass, do not establish the full extrema AD adapter.

### Inspect the whole obligation graph without loading it into context

```bash
python scripts/agent_tasks.py inventory --workstream shared
python scripts/agent_tasks.py inventory --match operation:min: --limit 20
python scripts/agent_tasks.py inventory --workstream implementation --limit 25
python scripts/agent_tasks.py show operation:min:numerical
python scripts/agent_tasks.py inventory --wave 1 --limit 12 --offset 0
```

The selector reuses the existing `plan_campaign.py` and verifies the historical
inventory hash against its existing registration baseline. It preserves all IDs,
derives waves and workstreams from actual dependencies, and rejects duplicate
or cyclic tactical tasks and unknown canonical IDs. A wave orders dependencies:
it is not evidence that prerequisites have closed. The historical snapshot has
1,341 obligations and 169 operation labels in ten waves; the existing planner
also reports 25 historical implementation-gap labels. Staged implementations do
not remove those gaps automatically. The 1,368 historical proof targets are
support, not 1,368 certified native operations.

### Reconcile against current source

Use new paths per attempt, outside the worktree:

```bash
EVIDENCE=$(mktemp -d)
python research/proof-batches/l4-campaign/review.py --output "$EVIDENCE/live.json"
python research/l4-campaign/plan_campaign.py --live "$EVIDENCE/live.json" \
  --output "$EVIDENCE/plan.json"
python scripts/agent_tasks.py --live "$EVIDENCE/live.json" check --paths
python scripts/agent_tasks.py --live "$EVIDENCE/live.json" list
```

Without `--live` the selector uses only the historical planning snapshot;
it explicitly says so. Supply only a fresh reviewed output from the existing
`review.py` on the actual checkout. It is not a kernel replay. The existing
planner refuses missing historical IDs or unreviewed promotion and reports
new obligations, changed contracts and disconnected work. The selector refuses
`next` on such drift. Inspect the change and reconcile with the coordinator;
do not edit the historical baseline or invent closure.

## 2. Run several local agents safely

Use a single coordinator (human or external supervisor), separate Git worktrees
and one assigned development branch per worker/task. Do not have multiple
workers editing the same checkout.

```bash
git status --short
git branch --show-current
git rev-parse HEAD
git worktree add ../axiomad-agent-extrema-spec -b dev/agent/extrema-spec HEAD
git worktree add ../axiomad-agent-scope -b dev/agent/scope-census HEAD
```

Run these from an agreed clean base (not an arbitrary dirty HEAD); replace
paths/branch names if already in use. The coordinator chooses the base and
assigns disjoint read/write scopes. Shared source files and proof locks may be
read concurrently, but require a new explicit assignment if they need changes.

The CLI is read-only. It has **no atomic cross-process reservation facility**
and never updates a shared status file. Only the coordinator assigns tasks and
records which are reserved, blocked or reviewed in its own local state (or
scheduler), outside the repository. It must serialize selection/assignment to
avoid duplicate work. Review here means the bounded task's work product is
accepted, not L4 certification or closure of the mapped obligations. Do not pass
`--done` merely because an agent attempted a task or wrote some code.

```bash
# Example, ONLY if closure09-audit has actually been reviewed:
python scripts/agent_tasks.py --json next \
  --done closure09-audit --reserved scope-census --reserved trust-boundary
```

Repeat `--done TASK_ID` and `--reserved TASK_ID` for the coordinator's current
state. `next` picks the first candidate in priority/order whose tactical
dependencies have been reviewed and which is not reserved. It returns
`"task": null` when no candidate is available. The dependency list does not
replace the full canonical obligation graph or authorize a certification claim.
Workers cannot review their own task. Review records must identify the actual
work-product commit and proof/evidence state; re-review if source context drifts.

A useful initial assignment from the current catalog is:

| Worker | Task | Work product |
|---|---|---|
| Proof repair | closure09-audit | Exact candidate audit and fixes |
| Math/reference | extrema-spec | Independent strict winner and derivative specification |
| Scope/review | scope-census | Actual supported route sample and missing contracts |
| Native proof | selected-output-adapter | Actual selected-output wrapper proof |
| Structured math | matrix-adapter or sd-adapter | One staged builder contract |

The coordinator can start fewer agents based on available RAM/CPU. Avoid
simultaneous unrestricted Mathlib builds; allocate per-worker resources and
share only pinned read-only dependency installations. Keep each worker's
build, proof output and logs separate. Dependencies from independent
extractions cannot be equated by name only.

## 3. Agent prompt

Use a short prompt for each assigned worktree, for example:

> Read AGENTS.md and the product specification. Work on task extrema-spec
> from scripts/agent_tasks.py show extrema-spec. Inspect the actual source and
> existing theorems. Complete one meaningful bounded increment with the pinned
> checks. Do not weaken proofs, change locks, promote maturity, push to main or
> merge. Commit only to the assigned development branch, report the exact
> evidence and remaining gap using the handoff template, then stop or request
> the next assignment.

For continuous development the external supervisor can repeatedly launch this
prompt with a different task ID. A local agent need not maintain the history of
the original chat or a million-token context. Persist checkpoints and reopen
with a new context after each coherent increment. No agent should keep trying
a failing theorem indefinitely; after a bounded attempt/time budget, record
the smallest unproved goal, the exact error, and a suggested next step. A
failed attempt may be accepted as a documented blocker, but do not pass it as
`--done` if downstream tasks require artifacts that do not yet exist or have not
been checked.

## 4. How to verify

Use the repository's existing checks and pinned toolchain definitions as the
source of truth. This guide requires no new Python dependency. The user-facing
Rust facade does not require Lean for ordinary evaluation; native proof work
does require the formal toolchain.

### Basic development checks

```bash
python scripts/test_agent_tasks.py
python research/l4-campaign/test_plan_campaign.py
python scripts/agent_tasks.py check --paths

# Exact core:
python scripts/check.py

# Rust unified facade:
cargo test --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml
```

Run the checks relevant to changed paths, plus broad regressions before
integration. Source inspection or Python syntax checks do not substitute for
Lean kernel execution or native tests. Prefer WSL2/Linux for the native proof
toolchain; the pinned workflow is the reference setup for native builds.

### Native proof campaign (local)

Read [the proof-batch workflow](../../.github/workflows/proof-batch.yml)
at the actual checkout. It pins Lean via `lean-toolchain`, Mathlib revision,
Aeneas release/checksum, Charon nightly and Rust. At the inspected December 2026
commit the versions are Lean 4.36.0, Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Aeneas
`nightly-2026.12.07-7d2dc39`, Charon Rust nightly
`nightly-2026-11-25` and runtime Rust 1.100.1. Use the actual pins in the
checkout; do not upgrade or replace them silently. Use the workflow's
Mathlib cache, archive checksum and native setup commands when installing
locally. Ensure the installed `lean`, Aeneas/Charon binaries, compiled
Aeneas/Mathlib libraries and package revisions match the runner's checks.
If they are not available, use hosted verification and label local checks
unrun; do not bypass the runner.

Example for the Closure 09 manifest (the same process applies to a new
committed candidate manifest):

```bash
# MATHLIB and AENEAS must be the actual installation roots.
: "${MATHLIB:?Set the pinned Mathlib checkout path}"
: "${AENEAS:?Set the pinned Aeneas installation path}"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export CARGO_NET_OFFLINE=true
NIGHTLY="$(rustc +nightly-2026-11-25 --print sysroot)"
EVIDENCE=$(mktemp -d)
MANIFEST=research/proof-batches/l4-expansion-05-07-closure-09-100.json

# Commit the candidate on the assigned development branch first.
# The planner/runner require matching tracked contents and commit.
python scripts/test_proof_batch.py
python scripts/proof_batch.py plan --manifest "$MANIFEST" \
  --shards 1 --output "$EVIDENCE/proof-plan.json"
python scripts/proof_batch.py run --plan "$EVIDENCE/proof-plan.json" --shard 0 \
  --output "$EVIDENCE/results" --scratch "$EVIDENCE/scratch" \
  --mathlib "$MATHLIB" --aeneas "$AENEAS" --nightly "$NIGHTLY" \
  --memory-mib 8192 --budget-seconds 14400
```

The 8 GiB limit and 4-hour budget are example local allocations, not proof
changes; adjust to the supervisor's resources. The runner validates exact
commit, source hashes and dependency context and records each attempt. If a
new proof needs an independent manifest, follow an existing candidate manifest
and register exact targets, dependencies, commands, collected evidence and
JSON gates. Template placeholders belong in a manifest only where the existing
runner supports them. Do not invent a successful receipt.

For a new mathematical task use Lean/Mathlib's independent reference and
kernel audit; for an actual Rust correspondence task use fresh pinned
extraction, verify old lock bytes and scope, and compose with existing audited
theorems. Include a semantically meaningful negative control; a tool or
syntax failure does not count as a rejected semantic mutation. A native
contract cannot gain new unreviewed propositional assumptions. Conditional
mathematical lemmas may have explicit necessary hypotheses; inventory them
instead of registering them as unconditional native contracts.

### Hosted checking

On the exact development branch use
[AxiomAD proof batch](https://github.com/ahartikainen/AxiomAD/actions/workflows/proof-batch.yml)
with the candidate manifest. The existing workflow exposes one input, with
`current` as default. Choose the explicit versioned manifest if the pointer
references an older campaign. If authorized and the candidate branch already
exists remotely, an authenticated coordinator can run:

```bash
gh workflow run proof-batch.yml --ref dev/agent/extrema-spec \
  -f manifest=research/proof-batches/NAME-OF-COMMITTED-CANDIDATE.json
```

Replace the example branch and manifest with the actual committed ones; never
dispatch an unrelated branch. Review run identity, head SHA, manifest, all
shard receipts, theorem/axiom and mutation logs. Keep the existing combined
artifact beginning with `zip-`; do not treat upload success as proof success.

### Failure recovery

1. Read the relevant module/attempt log and confirm correct commit, manifest,
   toolchain, imports and dependency replay. A stale .olean, timeout or setup
   failure is not a counterexample to a contract.
2. Minimize to the failing goal. Find existing helper lemmas first. Preserve
   theorem statement, quantifiers, proof bounds, failure behavior and all
   relevant checks. Report an actual counterexample if the statement is false.
3. Create a versioned correction candidate/manifest; never overwrite a reviewed
   manifest, lock, recorded evidence or earlier successful contract to make a
   retry pass. Retain the prior attempt. Re-run the failing dependency group
   with the existing validation harness.
4. Verify the corrected full scoped batch before recording it. If still blocked,
   hand off actual failed lemma signatures, error location, hypotheses and
   prerequisite gaps. Do not invent progress by pumping out trivial lemmas.

The proof-batch resume code conservatively fingerprints **all tracked non-batch
files**, including new documentation and task tooling. Adding this package
changes that context. Historical receipts remain historical; on retry use the
existing supported fresh-replay/recovery mechanism or a reviewed new retry
manifest. Never change context hashing or old receipts to carry results across
the change.

## 5. Evidence and integration gate

Evidence state is distinct from task assignment:

| State | Meaning |
|---|---|
| candidate | Written, no successful fresh check |
| reference_checked | Exact mathematical/executable reference proof checked |
| native_component_checked | Actual scoped native component checked; caller/numerical gaps may remain |
| scoped_native_ready_for_review | All stated native/caller/numerical/audit and regression gates for that scope reproduced |
| registered | Only the existing reviewed certification registry establishes this status |
| blocked | Missing prerequisite, counterexample, infrastructure or unproved goal documented |

Never promote maturity from a tactical task status or a local test alone.
A worker supplies actual source, candidate lock/report, proof artifacts,
premises, exact scope and exclusions. The coordinator reviews with the existing
registries and ledger. Do not edit generated README progress, HTML or SVG.
After a successful full hosted batch, the coordinator may use the established
`scripts/update_verification_progress.py --record-run RUN_ID` process and
`--check` (see [atlas maintenance](../progress/README.md)); it binds evidence to
the audited commit and does not promote maturity. Scope changes require reviewed
`--refresh-scope` and the existing reconciliation policy.

Use the [handoff template](handoff-template.md) for all stopped, completed or
blocked tasks. Retain logs and per-attempt receipts in distinct local output
directories. Do not commit generated .olean files, caches, downloaded toolchain
archives or large evidence ZIPs to a working branch. Do not expose credentials.

## 6. Grow the task catalog

When initial tasks are exhausted, choose a concrete unresolved obligation from
a fresh canonical review, inspect its exact dependency graph and source, and
propose a smaller actionable task with a stable task ID and source paths.
Include a scoped deliverable, explicit acceptance and prerequisites; add it to
`tasks.json` after coordinator review. Do not remove historical obligations
because a tactical step is complete. Separate spec, derivative, numerical,
implementation, caller and certification work when they have distinct
dependencies. Use existing candidate/runner conventions. Add regression tests
to the selector if the task schema changes.

The complete work goal and phase gates are in [product specification](../../docs/product-spec.md).
Use the historical/live obligation graph for the exact backlog; keep this
small overlay easy for agents to query and maintain.
