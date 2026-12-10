# Whole-library L4 coverage gate

Run from the repository root:

```sh
python research/proof-batches/l4-coverage/check.py --output /tmp/axiomad-coverage
python -m unittest discover -s research/proof-batches/l4-coverage -p 'test_*.py'
python research/proof-batches/l4-coverage/check.py --output /tmp/axiomad-strict --require-complete
```

Use a new output directory each time. The first command checks the reviewed
inventory and the integrity of existing certification evidence. It writes
`coverage.json` and `operations.csv`. A successful integrity check is NOT
whole-library L4 certification. Strict mode currently returns status 1 because
whole-group contracts remain open; malformed or stale evidence returns status 2.
The strict gate fails closed until reviewed group-specific certification rules
are implemented. Do not remove the strict gate or edit maturity flags merely
to make it pass.

`required.json` enumerates obligations for maturity groups, implementation
categories and native helpers, including reviewed caller associations. A new
operation, group, caller or conditional obligation requires inventory review.
These inventories overlap; counts are not additive. This census does not
assert coverage of unregistered overloads, and it does not prove that the
underlying inventory discovers every possible native call. A fresh extraction
and kernel replay, complete domain/shape and numerical contracts, and the
appropriate caller-correspondence proofs are required before promotion.

The `l4-all-group-coverage` proof-batch command runs the integrity census and
its regression tests. The new Lean candidates are exploratory, not official
locks. Existing certified paths and the official maturity registry are
unchanged. The next-bank manifest carries forward source-bound proof evidence
only when its verification context matches; otherwise the existing recovery
planner performs a full recheck.
