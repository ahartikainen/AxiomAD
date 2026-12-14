# Manual proof batches

The batch engine is for **exploration**, not automatic L4 promotion. A problem
is a fixed statement or a declared verification task. GitHub Actions tries the
committed candidates in order, audits successful Lean declarations in the
kernel, and runs dependent problems only after their prerequisites pass.
The workflow does not use a language-model API, invent new proofs, push source
changes, or rewrite existing contract locks. Human review and the existing
native extraction/contract-lock/certification workflows are still required.

## Run a batch

Push the workflow and the manifest to GitHub. The workflow must exist on the
default branch before manual dispatch is available. Open
[Actions - AxiomAD proof batch](https://github.com/ahartikainen/AxiomAD/actions/workflows/proof-batch.yml),
select the branch, leave the single **manifest** field at `current`, and press
**Run workflow**. The workflow resolves `current` from the committed
`research/proof-batches/current.txt` on that branch. To run another committed
manifest, enter its repository-relative JSON path instead. Update the pointer
in the same commit as each new wave; it never guesses from filenames,
timestamps or a different branch.

The workflow centrally fixes the other settings to their existing defaults:
all targets selected by the manifest (including prerequisites), up to 16
independent shard jobs (at most eight concurrently), a 240-minute execution
budget per shard, and individual shard cleanup only after verifying the
published combined artifact. Tool installation is outside the budget; native
support rebuilds are inside it. Individual candidate timeouts remain defined
in the manifest. The batch planner still supports advanced local options such
as `--only` and `--shards`; these are no longer manual dispatch fields.

Or use GitHub CLI (`gh auth login` first, if needed):

```sh
gh workflow run proof-batch.yml --ref main
# Explicitly run the old pilot:
gh workflow run proof-batch.yml --ref main -f manifest=research/proof-batches/round151-pilot.json
gh run list --workflow proof-batch.yml --limit 20
```

**Verification context:** workflow changes are tracked in the strict context
fingerprint. Import evidence from an existing campaign against its original
checkout before updating the workflow. A retry ledger from an earlier context
cannot skip proofs in a changed context; the existing planner will schedule a
fresh replay. The simplified dispatch does not exempt workflow changes from
that rule.

Separate manual dispatches may run concurrently. No branch-level cancellation
or overwrite is configured. Dependency-connected problems stay in one shard,
where they execute topologically and reuse only that invocation's accepted
modules. Independent components are distributed across the requested shards.
A failure does not stop other shards or unrelated problems. A single fully
connected dependency graph cannot be split across runners by this version.

Artifact names use the actual checked-out commit subject, normalized to lowercase
ASCII letters, digits and hyphens and capped at 64 characters, followed by its
12-character SHA, run ID and attempt. Example:
`axiomad-proof-batch-expand-l4-problem-bank--921b92e4a023--48651750963-1-s0`.
Reruns have different attempt IDs. Older unlabelled artifact names remain
supported by the local collector and evidence importer. Upload is attempted even on normal failure
or cancellation. Hard runner termination can prevent uploading; missing shards
are reported as incomplete, never certified. Artifacts expire after 30 days
unless repository retention limits are shorter.

## Automatic collection and timing

A final collector job waits for all matrix jobs (including unsuccessful proof
jobs), reproduces the plan hash, and downloads only shard artifacts from its
own run ID and attempt. It publishes one downloadable artifact named
`zip-axiomad-proof-batch-<clean-subject>--<short-sha>--<run_id>-<run_attempt>-combined`.
The `zip-` marker is used only for the combined download; individual shard
names stay unchanged and earlier combined names remain accepted.
The original commit identity and run/attempt checks are retained; the label is
only descriptive. It preserves the exact
original shard ZIPs, not just their successful results. The artifact contains:

- `collection.json`: plan identity, missing shards, counts and coverage. Full
  collection means all expected evidence arrived, not that every proof passed.
- `combined-summary.json`: all problem statuses, attempts and retry IDs.
- `problem-timing.csv`: per-problem elapsed, candidate and subprocess times.
- `workflow-timing.json`: GitHub job/step durations, summed runner time and
  solve wall time (including setup and upload), plus collection time before
  upload. The collector cannot observe its own final completion at this point;
  its full job duration is available in Actions once it finishes.
- `plan.json`, `bundle.manifest.json` and `proof-batches.zip` (or consecutive
  parts of at most 150,000,000 bytes), including every original shard ZIP.

With cleanup enabled, the collector re-downloads the **published** combined
artifact, verifies all files and inner checksums, and preflights every original
artifact ID against GitHub metadata before deleting those exact shards. Only
this final job has `actions: write` permission; the solvers are read-only.
If a shard is missing, the combined artifact is marked incomplete and no
individual artifact is deleted. A failed upload, checksum mismatch or API
error also prevents deletion. Cleanup outcomes are logged in the Actions job
summary. Cancellation or hard runner termination may prevent collection;
any previously uploaded individual artifacts remain available. Full workflow
reruns use separate attempt IDs; rerunning failed jobs only may produce a
partial attempt, which is intentionally not merged with prior attempts.

Download the `zip-...-combined` artifact from the Actions page. Normally it is small
enough to upload directly to ChatGPT; if large, extract the outer GitHub ZIP
and upload the manifest, summary, timing files and all numbered inner archive
parts. The 150 MB limit applies to the inner parts, not GitHub's outer ZIP.
The local collector also recognizes combined artifacts and deduplicates their
embedded evidence if individual shards remain. No automatic deletion of the
combined artifact itself occurs.


## Define a proof problem

The JSON schema is intentionally small. Commit a manifest with `schema_version`
1, a `batch_id`, and `problems`. IDs use lower-case letters, digits and hyphens.
For a Lean problem, use a unique module name, a template with exactly one
standalone `{{PROOF}}` line in a `by` block, and named candidates:

```json
{
  "id": "my-proof",
  "module": "BatchMyProof",
  "theorems": ["AxiomADBatch.my_proof"],
  "template": "research/proof-batches/my-proof.lean.in",
  "depends_on": [],
  "timeout_seconds": 180,
  "candidates": [
    {"id": "simp", "tactics": "simp"},
    {"id": "explicit", "proof_file": "research/proof-batches/my-proof-tactics.txt"}
  ]
}
```

Example template:

```lean
module
public import Mathlib.Data.Nat.Basic
public section
namespace AxiomADBatch

theorem my_proof (a b : Nat) (h : a < b) : a + 1 <= b := by
  {{PROOF}}

end AxiomADBatch
```

An accepted candidate is compiled with warnings as errors, using the existing
`ResearchAudit.lean` and `NativeIntegrity.lean` kernel auditors. A `sorry`,
unapproved axiom, unsafe/partial declaration or missing target cannot count as
proved. The theorem statement is held fixed in the template. The actual kernel
type hash, axioms, premises and declaration inventory are recorded. The proof
body is retained. Dependent problems can `public import BatchMyProof`, with
`"depends_on": ["my-proof"]`. Imported Mathlib packages and Lean are pinned and
checked. No cached exploratory `.olean` is shared between runs. This is a
trusted-code workflow: only reviewed repository manifests and tactic bodies
should be executed, not arbitrary inputs from strangers.

For native verification pipelines, use `kind: "command"`. Each candidate has
`steps` (argv arrays) and the problem has common mandatory `verify_steps`.
Each candidate runs in an isolated checkout of the planned commit; the runner
can export a plain diff of declared paths and collect evidence from scratch.
Command success is `check_passed`, **not** an automatic proof certification.
Set `native: true` to provision Aeneas, Charon and pinned Rust, or
`mathlib: true` for a Mathlib-only command. Example for the existing rounded
SSA audit, suitable as a check of a committed source revision:

```json
{
  "id": "rounded-audit",
  "kind": "command",
  "native": true,
  "timeout_seconds": 7200,
  "depends_on": [],
  "candidates": [{"id": "standard", "steps": [
    ["{python}", "scripts/run_rounded_ssa_classical.py", "--mathlib", "{mathlib}", "--aeneas", "{aeneas}", "--nightly", "{nightly}", "--memory-mib", "{memory_mib}", "--output", "{scratch}/audit"]
  ]}],
  "verify_steps": [["{python}", "scripts/test_rounded_ssa_classical.py"]],
  "require_json": [{"root": "scratch", "path": "audit/report.json", "key": ["status"], "equals": "passed"}],
  "collect": [{"root": "scratch", "glob": "audit/**/*.json"}, {"root": "scratch", "glob": "audit/**/*.log"}]
}
```

Supported substitutions: `{python}`, `{repo}`, `{attempt}` (persistent evidence),
`{scratch}` (temporary checkout/build parent), `{mathlib}`, `{aeneas}`,
`{nightly}`, `{memory_mib}`, `{dependency:problem-id}` (successful direct
prerequisite's evidence directory). Direct prerequisite evidence paths also
appear in `PROOF_BATCH_DEPENDENCIES`. Use `{scratch}` for heavy temporary
builds and `collect` to select diagnostics, not compiled caches. Add
`export_paths` (explicit paths relative to the candidate checkout) to retain
`solution.patch` for review. New candidate locks can be exported but are not
committed by the runner. Changes to existing tracked `*lock.json` or
`maturity.json` are rejected. Command stages that rely on a prior candidate's
patch must explicitly apply it; the runner never merges patches implicitly.

## Per-problem evidence

Each shard contains the plan, exact input templates and proof candidates,
runner/toolchain diagnostics, and checkpointed `results/summary.json`.
`results/problems/<id>/` has the fixed definition, each numbered candidate's
source, exact argv, timing, log/checksum, exit code, kernel audit (if applicable)
and final result. `solution.json` points to the successful attempt; failed
candidates remain present. Dependencies of failed problems are marked `blocked`.
`results/completed.json` exists only after all selected tasks in that shard
passed, and binds the summary SHA-256. `workflow-status.json` records setup
failures too. The full actual candidate script/log is preserved even if the
candidate fails. Timeouts and incomplete attempts remain visible in checkpoints.

## Collect, split and verify

On your own computer, use authenticated `gh` and Python 3.11+ (Linux, WSL2 or
Windows). The collector lists artifacts from the exact selected completed
workflow runs using GitHub's paginated artifact API. Download the original
artifact ZIPs without modifying them, check CRC and available remote SHA-256,
collect summaries, and create one ZIP with embedded original ZIPs, receipt and
combined summary. If needed, split into raw ordered chunks of **at most
150,000,000 bytes** each. The manifest contains every chunk's size and hash
and the whole ZIP hash. Different workflow attempts are never silently merged.

```sh
python scripts/proof_batch_artifacts.py collect --repo ahartikainen/AxiomAD --run 123456 --run 123457 --out batch-001
```

Replace the example IDs with actual run IDs. Add `--include-round141` to
collect a Round 141 audit run as well. If you already downloaded ZIPs manually:

```sh
python scripts/proof_batch_artifacts.py pack --input first.zip --input second.zip --out batch-001
```

Upload `bundle.manifest.json`, `combined-summary.json`, and **all** listed ZIP
parts (or the single ZIP) to ChatGPT. Parts are consecutive byte ranges, not
separately extractable ZIP files; verify/restore works identically on Windows
and Linux:

```sh
python scripts/proof_batch_artifacts.py verify --manifest batch-001/bundle.manifest.json
python scripts/proof_batch_artifacts.py restore --manifest batch-001/bundle.manifest.json --out restored.zip
```

The destination directory and restored ZIP must not already exist. The
collector retains failed and blocked results, reports missing shards, and
never claims a whole batch passed merely because one shard passed. To get a
comma-separated retry list for the next dispatch after editing candidates:

```sh
python scripts/proof_batch_artifacts.py retry-list --summary batch-001/combined-summary.json --run 123456 --attempt 1
```

Pass a nonempty result as `only`. An empty result means no unfinished problems;
do not dispatch an empty `only` unless you intend to rerun the entire manifest.
Dependencies are rebuilt, not trusted from a different run's exploratory cache.

## Delete old output safely

After the archive has been downloaded, verified, sent and accepted, preview
the exact remote artifact IDs in the collection receipt:

```sh
python scripts/proof_batch_artifacts.py prune --manifest batch-001/bundle.manifest.json
```

Then, only once you are satisfied with the received evidence:

```sh
python scripts/proof_batch_artifacts.py prune --manifest batch-001/bundle.manifest.json --sent --execute
```

The script revalidates the local bundle and every remote artifact's identity,
run, size, creation time and digest before deletion. It only deletes those
artifact IDs, never entire workflow runs/logs, never all artifacts matching a
name, and never an undownloaded artifact. The user needs GitHub Actions write
permission for deletion. A deletion ledger is written after each successful
delete. If deletion was partly successful, use `--artifact-id <remaining-id>`
(one or more IDs from the same receipt) to retry a subset. Offline `pack`
receipts do not have trusted remote IDs and cannot authorize deletion.

Optional local archive cleanup, **after** remote pruning (preview then execute):

```sh
python scripts/proof_batch_artifacts.py clean-local --manifest batch-001/bundle.manifest.json
python scripts/proof_batch_artifacts.py clean-local --manifest batch-001/bundle.manifest.json --sent --execute
```

The manifest, summary and deletion ledger remain; the original manually
provided input ZIPs are never deleted. Keep a separate copy if you want to
verify the evidence in the future. Local collection never deletes anything automatically. The Actions collector
can remove individual shards only after verifying their published replacement;
final combined artifacts remain until explicitly pruned or expired.

## Local exploration

Use the existing pinned Lean executable and Mathlib checkout; commit the
manifest and code before planning. For example on Linux or WSL2:

```sh
python scripts/proof_batch.py plan --manifest research/proof-batches/round151-pilot.json --shards 1 --output /tmp/round151-plan.json
python scripts/proof_batch.py run --plan /tmp/round151-plan.json --shard 0 --mathlib /path/to/mathlib4 --memory-mib 3072 --budget-seconds 1800 --output /tmp/round151-run
```

Each `--output` must be new. For a multi-shard local collection, give each shard
a separate directory and the same explicit `--run-id`; otherwise local run
IDs are independently randomized. Use Python 3.11+.

The pilot is a small set of eight Option/guard/index reference lemmas and one
native source-integrity verification stage. It demonstrates candidate fallback
and dependent module imports; it does not prove complete rounded acceptance
or promote Round 151. Increase the manifest to larger batches after measuring
runner time, memory, success rates and the dependency graph.

## First large L4 wave

`l4-wave1.json` is a committed exploration batch of 120 fixed theorem targets
(46 native-policy candidates and 74 supporting specification obligations).
It does not modify any existing proof lock or promote any maturity entry.
`l4-roadmap.json` records all operation groups and outstanding native helper
caller obligations from the current registry, including scopes not addressed
by this batch. The deterministic generator is `scripts/generate_l4_wave1.py`.

Dispatch the batch manually after committing the changes:

```sh
gh workflow run proof-batch.yml --ref main -f manifest=research/proof-batches/l4-wave1.json
```

The native-policy connected component stays together on one runner, which
first rebuilds the pinned, locked rounded graph proof chain. The runner must
reproduce the existing graph lock before admitting any native candidate. This
setup is more expensive than the pure Lean pilot and can exhaust the time
budget; failure or timeout is recorded rather than bypassing verification.
The remaining reference proof groups are partitioned across independent
shards. An exploratory proof is accepted only after its local kernel audit.
A failed prerequisite blocks dependent proofs; unrelated problems continue.
Candidate statements remain fixed, only tactics may differ. The successful
source and dependency order are retained in the artifact. A subsequent
integration/certification pass must bind actual native code, close relevant
proof obligations, and reproduce official locks before changing L4 status.

The local collector, archive split, retry-list and checksum-verified
cleanup commands also accept the automatic combined artifacts. Collect all shards from the same run and
attempt, including failed ones. Large native rebuilds also retain textual
logs and audit reports (not compiled `.olean` files).

## Incremental retries and a cumulative exploration ledger

Keep the original full manifest as the editable source of truth. A retry is a
separate, generated manifest. After downloading an Actions combined ZIP (or
individual shard ZIPs), run from a clean, committed checkout:

```sh
python scripts/proof_batch_resume.py --manifest research/proof-batches/l4-wave1.json --evidence /path/to/combined.zip --state research/proof-batches/l4-wave1-progress-03.json --output research/proof-batches/l4-wave1-next-03.json --set-current
```

For artifacts created before verification-context fingerprints were added,
append `--allow-legacy` **once** at initial import. This requires byte-identical
archived manifest/template/candidate inputs and validates winning source,
Lean audit logs, theorem types and native support lock hashes. Legacy evidence
is explicitly marked as lacking the original full tree fingerprint. It is
exploration evidence only. Keep the original ZIPs as durable evidence.

Commit the new progress ledger, retry manifest and current pointer. The next
manual run using `current` explores only unresolved targets. Previously proved
independent targets are omitted; required proved predecessors retain only the
exact winning tactic and are rebuilt and audited in the new runner. No compiled
objects are imported from artifacts. Command-based checks are always rerun
when selected, since their environment and effects may differ. The report
labels new targets and replay prerequisites separately.

On subsequent iterations, pass the previous cumulative ledger in addition to
new evidence (repeat `--evidence` for multiple ZIPs, in chronological order):

```sh
python scripts/proof_batch_resume.py --manifest research/proof-batches/l4-wave1.json --previous research/proof-batches/l4-wave1-progress-03.json --evidence /path/to/next-combined.zip --state research/proof-batches/l4-wave1-progress-04.json --output research/proof-batches/l4-wave1-next-04.json --set-current
```

If only editing unresolved candidates, commit the changes to the original
manifest and regenerate using `--previous` with no new evidence; no new
`--allow-legacy` is required. The script invalidates a carried proof if its
statement, source, winning tactic, dependency keys, or non-batch committed
verification context changes. A failed replay also invalidates that proof and
its dependents. Changes outside the batch directory conservatively invalidate
all carried evidence. If the committed non-batch context changes, planning
first validates the saved ledger and original batch inputs, then automatically
runs the original manifest afresh (or the explicit `only` selection and its
closure). No old successes are counted or skipped in that recovery run. The
plan and combined summary record `context_recovery` with both context hashes.
The plan also carries a per-file Git object inventory for diagnosing checkout
differences. Changed original batch inputs or damaged ledger data still fail
closed; regenerate the retry rather than editing it directly. After a recovery
run, import its new evidence against the matching checkout to establish the
new ledger. An unchanged context continues to use the reduced retry normally.

When every Lean target is recorded as solved, the script writes the final
ledger and reports `retry_created: false`; it does not dispatch an empty job
or change the current pointer. A separate fresh integration and certification
audit is still mandatory before any official L4 promotion.

### Bank 04: interface and optimization foundations

The default `l4-bank-next-05.json` combines the unresolved work from the
298-target bank with 56 new targets in `l4-bank-04.json`. It uses the
269-proof cumulative ledger, not the older 218-proof retry plan. The new
contracts address eager failure preservation during optimization, operand
remapping, JVP/VJP/HVP algebra, certified absolute/relative error, memory
addressing and budgets, feasible provider selection, and softmax/logsumexp.
`l4-bank-04-index.json` maps these targets to reviewed source areas and master
backlog work items. The two Aeneas Result/Option composition lemmas support
native policy proof repairs without claiming new native certification.

All new statements and designed tactics were checked in combined Lean
modules. These are exploratory proofs, not new official L4 locks. Native
policy repair candidates require replay with their actual extracted program
and all required support modules. Bank 03 remains independent; its results
have not been imported. The expanded master inventory includes 354 targets
in `l4-bank.json` and 116 distinct targets in Bank 03 when present.

### AxA master campaign

`l4-bank.json` is the canonical combined campaign, including the formerly
independent Bank 03. `current.txt` selects an audited dependency-aware retry.
The original Bank 03 manifest remains usable as an identical subset for
historical provenance. Prefer the master retry for new work.

The `l4-campaign/` generators emit independent real reference and structural
candidates. Their statements deliberately restrict domains and expose any
primitive derivative premises. Neither the generated local jets nor the
planning integrity command proves native provider correctness or grants L4.
In particular, local directional differentiation of a reference formula is
not a whole-operator VJP/HVP correspondence theorem, and a tail prefactor or
integrand is not a verified CDF algorithm. Full native and numerical closure
remains a separate obligation in the master inventory.

Generate the full contract mapping (all entries remain scope-closure open):

```sh
python research/proof-batches/l4-campaign/plan.py --output l4-master-campaign.json
```

Run the current incremental campaign using the workflow defaults (up to 16
shards, with at most eight running concurrently):

```sh
gh workflow run proof-batch.yml --ref main
```

The workflow imports only audited matching-context Lean results; the two
executable coverage commands rerun. Failures, timeouts, missing implementations
and native correspondence gaps are not treated as proofs. Use the attempt
history and native repair notes to prioritize repeated failures, then rederive
the retry from `l4-bank.json` with the newly collected evidence. No changes to
production Rust, theorem locks or maturity claims are made by this campaign.
