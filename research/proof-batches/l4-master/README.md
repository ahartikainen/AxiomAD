# Complete registered-scope L4 problem inventory

Run from the repository root, using a fresh output filename:

```sh
python research/proof-batches/l4-master/build.py --output /tmp/axiomad-master-l4.json
python -m unittest discover -s research/proof-batches/l4-master -p 'test_*.py'
```

This expands the existing reviewed coverage census into 1,341 explicit closure
work items: six contracts for each of 169 operations, 25 implementation gaps,
112 helper closures, 103 registered helper/caller-file associations, four
conditional native obligations, 31 implementation category gates, 39 maturity
group gates, 12 shared contracts, and a final library gate. These are counts of
tracked requirements, **not counts of newly necessary Lean theorems**. The
existing proof bank overlaps this inventory. One shared verified lemma may
discharge multiple requirements; one requirement may need many lemmas and
implementation changes. Each operation has an individual reference target and
boundary cases in `operation-focus.json`. They are specification proposals to
be checked against the actual public API, not claims about its current behavior.

The builder requires the existing coverage checker to pass. It checks that
all currently registered scopes appear, sources exist, dependencies are acyclic,
and every item is reachable from the final gate. A new operation needs explicit
review. Lexical call-line hints help navigate existing caller files; they are
not a proved call graph. The shared public-surface census must discover any
unregistered overloads, callers, external providers and machine boundaries.

Dependencies describe **certification closure**, not the scheduling order of
exploratory Lean candidates. Prove independent supporting lemmas in parallel.
Before generating a runnable proof problem, review its independent specification,
actual source/extraction target, domain and boundary policy, and required evidence.
Map existing proofs by their statements and scope, not by counts or name matches.
No automatic certification or changes to official locks or maturity flags.

`l4-bank-progress-04.json` retains the 269 successful exploratory Lean proofs
from Actions run 48695496857; the separately generated `l4-bank-next-04.json`
contains the remaining 28 Lean targets, 44 previously proved prerequisites and
one executable coverage check. It is not made the current manifest because the
repeatedly failed candidates need targeted mathematical repair first. The
ledger is bound to the exact Actions context; changing the context requires
fresh verification under the existing planner rules. Bank 03 remains independent.

Bank 04 adds 56 exploratory targets mapped to existing shared closure work
items (`../l4-bank-04-index.json`), without changing the registered-scope
1,341-item closure count. The current retry uses `l4-bank-progress-05.json`
and `l4-bank-next-05.json`. Run 48700896859 reproduced the 269 prior
successes; the later ledger keeps those results and schedules the new targets.
