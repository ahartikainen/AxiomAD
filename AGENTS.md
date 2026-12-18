# AxiomAD — development agent instructions

## Mission

Build a **structure-first mathematical compiler and automatic differentiation
library**, not another scalar tape. The end product is a reusable precompiled
Rust runtime with a typed, portable program representation, structure-aware
optimization, matrix-free derivatives, an independent Lean specification and
explicit numerical guarantees. See [product specification](docs/product-spec.md)
and [roadmap](ROADMAP.md). The immediate research objective is **whole-library
L4 for the declared supported scope**; L5 optimization and L6 integrated
benchmarking follow. The existing scoped L4 paths are not whole-library L4.

## Start here (every new session)

1. Read this file, [CONTRIBUTING.md](CONTRIBUTING.md),
   [docs/product-spec.md](docs/product-spec.md), and
   [research/agents/README.md](research/agents/README.md).
2. Inspect `git status --short`, branch and HEAD. Never discard changes
   belonging to someone else. Work on one assigned task in a separate
   development branch/worktree. Do not edit main or force push.
3. Run `python scripts/agent_tasks.py list` and
   `python scripts/agent_tasks.py show TASK_ID`. If no task is assigned, use
   `next` with the coordinator's reviewed/reserved task IDs, or ask for an
   assignment. Inspect only the listed files and their actual dependencies
   first; do not load the entire historical ledger into the model context.
4. Read the actual independent contract, theorem signatures, Rust caller and
   existing verification runner before changing anything. Use the checked-in
   source, not a guessed API or a previous chat. Check recent verified evidence
   and the explicit manifest for your task. Do not assume `current.txt` is the
   newest candidate.
5. Produce one useful reviewable increment, run the applicable checks, record
   failures and evidence, and hand off. Continue only on another assigned or
   unreserved task.

## Non-negotiable verification rules

- Lean first: independent specification and reference semantics, then proof,
  executable reference, actual native correspondence and numerical contract.
  Reuse verified dependencies rather than cloning or restating them.
- No `sorry`, `admit`, `native_decide` in library proofs, custom axioms,
  opaque proof substitutes, dummy tests, skipped assertions, self-referential
  specifications or invented evidence. Keep warnings as errors and audit
  the kernel's theorem types, hypotheses and transitive axiom dependencies.
- Do not weaken existing theorems, widen premises, narrow admitted inputs,
  change rejection semantics, alter resource limits, change rounding policy,
  or change extraction/toolchain pins to make a proof pass. If a contract is
  actually wrong, document the counterexample and propose a reviewed change.
- Do not modify a reviewed lock, historical manifest, registration, baseline,
  maturity level or evidence receipt to bypass failure. Version new candidates
  and retry manifests; migration/promotion requires explicit review.
- A mathematical identity, passing test, kernel-checked lemma, native helper
  refinement and verified production API are different evidence types. A
  native L4 claim requires exact scoped actual source/caller refinement,
  numerical error/bitwise contract, fresh locked replay, mutation checks and
  independent regression evidence. A task marked reviewed by the coordinator
  does not close an obligation.
- Preserve exact AD semantics, active versus inactive coordinates, repeated
  operands, chronological accumulation, exceptional values, observable eager
  rejection and declared precision policy. Exact-real rewrites are not
  automatically legal floating-point rewrites.
- Keep default ordered behavior and stable public interfaces. Do not add a
  second AD engine, mandatory model-specific native compiler, or external
  runtime dependency as a workaround. Mark experimental paths and unsupported
  cases explicitly.

## Working and validation

- Small, independent changes. Use existing namespaces, pinned toolchains and
  harnesses. Prefer proofs of actual missing contracts over theorem counts.
- Run the commands in the task card and the relevant existing runner. For
  ordinary Lean core changes: `python scripts/check.py`. For the Rust facade:
  `cargo test --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml`.
  Native extraction requires the repository's pinned Mathlib/Aeneas/Charon/Rust
  setup, not arbitrary prebuilt .olean files. See the agent guide for exact
  proof-batch planning and local/hosted execution.
- If tools are unavailable, write candidate source and accurately mark it
  unverified. Do not count unexecuted checks as passes. Preserve all logs and
  distinguish infrastructure failures from mathematical or semantic failures.
- Use a fresh output directory for each run. Keep artifacts outside the
  source tree; use the existing combined `zip-` proof-batch artifact in CI.
- Record the actual commit, changed paths, task and canonical obligation IDs,
  commands, exit codes, theorem names, premises/axioms, proof locks and
  remaining gaps in a handoff based on
  [handoff-template.md](research/agents/handoff-template.md).
- Commit small changes with the repository owner's configured Git identity on
  the assigned development branch only. No main commits, force pushes or
  merging without owner approval. Do not create claims from private chat
  context, credentials or other repositories. Dispatch Actions only if the
  owner has authorized it and use the exact branch/manifest.

## Sources of truth

The actual L4 closure graph and registries are authoritative, not the prioritized
task overlay. See `research/l4-campaign/historical-obligations.json`,
`research/l4-campaign/plan_campaign.py`, `research/proof-batches/l4-campaign/review.py`,
`research/verification/maturity.json`, `research/verification/native-registry.json`,
`research/verification/implementation-coverage.json`, and
`research/progress/campaign-evidence.json`. Validate the inventory rather than
copying or deleting its IDs. `research/agents/tasks.json` contains small starter
tasks mapped to those IDs. New work may be added after a source review.

The coordinator, not an individual worker, reviews completion, resolves
overlap and decides the next integration. If blocked or uncertain, checkpoint
the problem with precise evidence and stop or move to another assigned task.
