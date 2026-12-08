#!/usr/bin/env python3
"""Join the manually reviewed native coverage groups to registered proof scopes.

This is a census of associations, not an audit of theorem validity or native
refinement. A newly registered label must be reviewed before generating it.
"""

import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STATUSES = {"available", "composed", "bounded", "building_blocks", "missing_dedicated"}


def inventory(root=ROOT):
    registry = json.loads((root / "research/mathlib/cases.json").read_text())
    coverage = json.loads((root / "research/verification/implementation-coverage.json").read_text())
    cases = defaultdict(list)
    for case in registry["cases"]:
        for operation in case.get("operations", []):
            cases[operation].append(case)
    groups = {}
    for group in coverage["groups"]:
        if group["before"] not in STATUSES or group["after"] not in STATUSES:
            raise ValueError(f"unknown status in {group['group']}")
        if group["priority"] not in (1, 2, 3):
            raise ValueError(f"invalid priority in {group['group']}")
        if not group["reviewed_sources"] or not all((root / s).is_file() for s in group["reviewed_sources"]):
            raise ValueError(f"missing reviewed source in {group['group']}")
        for operation in group["operations"]:
            if operation in groups:
                raise ValueError(f"duplicate coverage: {operation}")
            groups[operation] = group
    if set(cases) != set(groups):
        raise ValueError(f"unreviewed labels: {sorted(set(cases)-set(groups))}; stale labels: {sorted(set(groups)-set(cases))}")
    rows = []
    for operation in sorted(cases):
        group = groups[operation]
        linked = cases[operation]
        rows.append({
            "operation": operation,
            "group": group["group"],
            "before": group["before"],
            "after": group["after"],
            "priority": group["priority"],
            "proof_case_count": len(linked),
            "proof_cases": "; ".join(c["id"] for c in linked),
            "registered_proof_scopes": " | ".join(f"{c['id']}: {c.get('scope', 'not specified')}" for c in linked),
            "native_scope": group["scope"],
            "remaining": group["remaining"],
            "reviewed_sources": "; ".join(group["reviewed_sources"]),
        })
    summary = {
        "policy": coverage["policy"],
        "proof_cases": len(registry["cases"]),
        "operation_labels": len(rows),
        "before": dict(sorted(Counter(r["before"] for r in rows).items())),
        "after": dict(sorted(Counter(r["after"] for r in rows).items())),
        "changed_labels": [r["operation"] for r in rows if r["before"] != r["after"]],
        "missing_dedicated": [r["operation"] for r in rows if r["after"] == "missing_dedicated"],
        "priority_one_missing": [r["operation"] for r in rows if r["after"] == "missing_dedicated" and r["priority"] == 1],
    }
    return rows, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rows, summary = inventory()
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "implementation-inventory.csv").open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (args.output / "implementation-summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
