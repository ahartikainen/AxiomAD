# Verification atlas maintenance

The top-level README embeds a generated, script-free SVG. The linked standalone
[HTML dashboard](../../docs/verification-progress.html) works offline, with search,
levels, evidence filters, item details, dependencies and an accessible list view.

## Update after a proof round

```sh
python scripts/update_verification_progress.py
```

This reads the actual maturity and implementation registries, native helper
registry, Mathlib case inventory, public Rust facade registry, and historical
whole-library scope ledger. It reconciles the obligation IDs with the current
reviewed operation, helper/caller, maturity, implementation and conditional
inventories. It also reads the active proof-batch manifest; unreviewed new targets
appear as pending, not passed. The outputs are deterministic; `--check` detects
stale or edited generated outputs without writing anything.

After a successful full proof-batch GitHub Actions run (with the audited commit
available locally and `gh` authenticated):

```sh
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

The recorder reads the successful combine-job JSON summary, verifies run identity,
complete shard collection, exact success counts for the full manifest, and the
manifest bytes at the audited commit. It appends a receipt and regenerates the
views. It never writes to GitHub. Retain immutable audited manifests. Old
receipts are historical evidence, not proof replay against a later context.
Repeated identical target definitions appear only once; changed definitions are
separate evidence items. A partial/failed run is not accepted by the recorder.

If the reviewed scope inventory changes, first update the canonical scope
reviews and then run:

```sh
python scripts/update_verification_progress.py --refresh-scope
```

This calls the repository's existing `l4-campaign/review.py`. Its live report is
persisted in `research/progress/live-scope.json`; the generator will not silently
drop historical obligations. Current certification code does not yet support
whole-group promotion; a reviewed migration of that policy is required before
such promotion can be displayed. A changed/removed implementation-gap obligation
also requires a reviewed inventory migration, rather than disappearing from the
chart. Do not edit the generated README section, SVG, or HTML by hand. Commit
updated evidence, inputs and generated outputs together.

## What the dots mean

- Maturity group: registered L0–L3 reference level, for its stated scope.
- Registered native path: green L4 for precisely the registered bounded path.
  A path is not a proof of all overloads, callers, or the whole group.
- Closure obligation: grey (unassessed) unless a future reviewed closure ledger
  establishes an item-level maturity. An outline shows historical supporting
  proof links, not a closed obligation. All reviewed open IDs are included.
- Operation, helper, Mathlib case and facade inventories: availability, linked
  evidence and scope without inferred Lx levels. These inventories overlap.
- Campaign target: outline for a reviewed full-batch pass, not L4. Current
  manifest targets lacking a matching receipt are shown as pending.

L5 and L6 are reserved for the registry's future verified optimization and
integrated benchmark tiers. The dashboard is not a certifier, theorem counter
or percentage of completion. It does not claim coverage of unregistered APIs,
revalidate the proof locks, or replace the existing audits. The initial data
is the reviewed registry at commit `5f6f58bd9c98aba4474eb3ffc5f30088b9b83e4c`
and successful Closure 01–05 combine summaries, with the historical closure
inventory bound to the registration baseline. All source SHA-256 values are
embedded in the generated dashboard.
