#!/usr/bin/env python3
"""Read-only development task selector; never a verifier or certifier."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CAMPAIGN = ROOT / "research/l4-campaign"
sys.path.insert(0, str(CAMPAIGN))
import plan_campaign  # noqa: E402

CATALOG = ROOT / "research/agents/tasks.json"
TASK_ID = re.compile(r"[a-z0-9][a-z0-9-]*\Z")
WORKSTREAMS = tuple(sorted(set(plan_campaign.READINESS.values())))


def read_json(path: Path):
    """Read one UTF-8 JSON document."""
    return json.loads(path.read_text(encoding="utf-8"))


def load_plan(live: Path | None = None) -> dict:
    """Reuse the canonical planner and independently check baseline bytes."""
    raw = (CAMPAIGN / "historical-obligations.json").read_bytes()
    baseline = read_json(CAMPAIGN / "registration-baseline.json")
    if hashlib.sha256(raw).hexdigest() != baseline["historical_obligations_sha256"]:
        raise ValueError("historical obligation checksum mismatch")
    rows = None
    if live is not None:
        report = read_json(live)
        if (
            report["integrity_status"] != "passed"
            or report["certification"] != "planning_only"
            or report["whole_library_l4"] is not False
        ):
            raise ValueError("live input is not an unpromoted inventory review")
        rows = report["scope_items"]
    return plan_campaign.build(json.loads(raw), rows)


def strings(values, field: str, *, empty: bool = False) -> list[str]:
    """Require a list of distinct nonempty strings."""
    if (
        not isinstance(values, list)
        or (not values and not empty)
        or any(not isinstance(value, str) or not value.strip() for value in values)
        or len(set(values)) != len(values)
    ):
        raise ValueError(f"invalid {field}")
    return values


def relative_path(value: str, *, glob: bool = False) -> None:
    """Reject absolute paths, traversal, and unintended wildcards."""
    path = PurePosixPath(value)
    if (
        path.is_absolute()
        or not path.parts
        or ".." in path.parts
        or "\\" in value
        or ":" in value
        or (not glob and any(ch in value for ch in "*?[]"))
    ):
        raise ValueError(f"invalid repository-relative path: {value}")


def validate_catalog(catalog: dict, plan: dict) -> dict:
    """Check tactical tasks against the real, unmodified closure inventory."""
    if catalog["schema_version"] != 1 or not isinstance(catalog["tasks"], list):
        raise ValueError("unknown agent task catalog schema")
    obligations = {row["id"] for row in plan["items"]}
    tasks = {}
    for task in catalog["tasks"]:
        ident = task["id"]
        if not isinstance(ident, str) or not TASK_ID.fullmatch(ident) or ident in tasks:
            raise ValueError(f"invalid or duplicate task ID: {ident}")
        if type(task["priority"]) is not int or task["priority"] < 0:
            raise ValueError(f"invalid priority: {ident}")
        if not isinstance(task["title"], str) or not task["title"].strip():
            raise ValueError(f"empty title: {ident}")
        strings(task["depends_on"], f"{ident} dependencies", empty=True)
        for key in ("obligation_ids", "source_paths", "write_scope", "steps", "acceptance"):
            strings(task[key], f"{ident} {key}")
        missing = set(task["obligation_ids"]) - obligations
        if missing:
            raise ValueError(f"{ident} references unknown obligations: {sorted(missing)}")
        for path in task["source_paths"]:
            relative_path(path)
        for path in task["write_scope"]:
            relative_path(path, glob=True)
        validation = task["validation"]
        mode, manifest = validation["mode"], validation["manifest"]
        if mode not in ("review", "existing_native_manifest", "new_versioned_manifest"):
            raise ValueError(f"unknown validation mode: {ident}")
        strings(validation["required"], f"{ident} required checks")
        if mode == "existing_native_manifest":
            if not isinstance(manifest, str) or manifest not in task["source_paths"]:
                raise ValueError(f"missing existing manifest source: {ident}")
            relative_path(manifest)
            if not manifest.startswith("research/proof-batches/") or not manifest.endswith(".json"):
                raise ValueError(f"invalid manifest path: {ident}")
        elif manifest is not None:
            raise ValueError(f"unexpected manifest: {ident}")
        tasks[ident] = task
    if not tasks:
        raise ValueError("empty task catalog")
    remaining = set(tasks)
    done: set[str] = set()
    for ident, task in tasks.items():
        missing = set(task["depends_on"]) - tasks.keys()
        if missing:
            raise ValueError(f"{ident} references unknown tasks: {sorted(missing)}")
    while remaining:
        ready = {ident for ident in remaining if set(tasks[ident]["depends_on"]) <= done}
        if not ready:
            raise ValueError(f"cyclic tactical dependencies: {sorted(remaining)}")
        done.update(ready)
        remaining.difference_update(ready)
    return tasks


def task_queue(tasks: dict, reviewed: list[str], reserved: list[str]) -> list[dict]:
    """Build a deterministic candidate queue from coordinator-supplied state.

    Reviewed means the tactical work product was reviewed, not that any
    canonical obligation is closed. This function never writes state.
    """
    done, busy = set(reviewed), set(reserved)
    if len(done) != len(reviewed) or len(busy) != len(reserved):
        raise ValueError("duplicate task state")
    unknown = (done | busy) - tasks.keys()
    if unknown or done & busy:
        raise ValueError(f"invalid reviewed/reserved task state: {sorted(unknown or done & busy)}")
    if any(not set(tasks[ident]["depends_on"]) <= done for ident in done):
        raise ValueError("reviewed task has an unreviewed tactical dependency")
    rows = []
    # Python's stable sort retains reviewed catalog order within each priority.
    for task in sorted(tasks.values(), key=lambda row: row["priority"]):
        ident = task["id"]
        waiting = sorted(set(task["depends_on"]) - done)
        status = (
            "reviewed" if ident in done else
            "reserved" if ident in busy else
            "waiting" if waiting else
            "candidate"
        )
        rows.append({
            "id": ident,
            "priority": task["priority"],
            "title": task["title"],
            "status": status,
            "waiting_for": waiting,
        })
    return rows


def task_detail(task: dict, items: dict) -> dict:
    """Return bounded task context, including exact mapped closure contracts."""
    return {
        **task,
        "mapped_obligations": [
            {
                key: items[ident][key]
                for key in ("id", "status", "contract", "depends_on", "wave", "workstream")
            }
            for ident in task["obligation_ids"]
        ],
        "policy": "Tactical candidate only. No canonical obligation is closed.",
    }


def inventory(plan: dict, match: str, workstream: str | None,
              wave: int | None, limit: int, offset: int) -> dict:
    """Page the canonical open obligations without inventing readiness."""
    if not 1 <= limit <= 100 or offset < 0 or (wave is not None and wave < 1):
        raise ValueError("limit must be 1..100, offset nonnegative, wave positive")
    rows = [
        row for row in plan["items"]
        if match.lower() in row["id"].lower()
        and (workstream is None or row["workstream"] == workstream)
        and (wave is None or row["wave"] == wave)
    ]
    page = [
        {key: row[key] for key in ("id", "workstream", "wave", "status", "depends_on")}
        for row in rows[offset:offset+limit]
    ]
    return {"matching": len(rows), "offset": offset, "limit": limit, "items": page}


def summarize(plan: dict) -> dict:
    """Return concise source-of-truth metadata with drift explicitly visible."""
    return {
        "certification": "planning_only",
        "whole_library_l4": False,
        "native_obligations_closed": 0,
        "live_inventory_checked": plan["live_inventory_checked"],
        "historical_obligations": plan["historical_obligations"],
        "open_obligations": plan["open_obligations"],
        "operation_labels": plan["operation_labels"],
        "waves": len(plan["waves"]),
        "changed_contracts": plan["changed_contracts"],
        "new_obligations": plan["new_obligations"],
        "outside_whole_library_dependency_root": plan["outside_whole_library_dependency_root"],
        "current_manifest": (ROOT / "research/proof-batches/current.txt").read_text(
            encoding="utf-8"
        ).strip(),
    }


def print_result(result: dict, machine: bool) -> None:
    """Print JSON or a bounded human-readable queue."""
    if machine or "queue" not in result:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        summary = result["inventory"]
        print(
            f"{summary['open_obligations']} open obligations; "
            f"{summary['waves']} dependency waves; planning only"
        )
        print(f"Manifest pointer: {summary['current_manifest']}")
        if not summary["live_inventory_checked"]:
            print("Historical inventory only; run a fresh live review before integration.")
        if any(summary[k] for k in (
            "changed_contracts", "new_obligations", "outside_whole_library_dependency_root"
        )):
            print("Inventory drift detected: coordinator review required.")
        for row in result["queue"]:
            waiting = ", ".join(row["waiting_for"])
            suffix = f" (after {waiting})" if waiting else ""
            print(
                f"P{row['priority']}  {row['status']:9}  {row['id']}: "
                f"{row['title']}{suffix}"
            )


def main() -> None:
    """Select and inspect tasks; do not mutate sources or evidence."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", type=Path, help="output of a fresh existing review.py")
    parser.add_argument("--json", action="store_true", help="machine-readable output")
    subs = parser.add_subparsers(dest="command", required=True)
    for command in ("list", "next"):
        sub = subs.add_parser(command)
        sub.add_argument("--done", action="append", default=[], metavar="TASK_ID",
                         help="coordinator-reviewed tactical task (repeatable)")
        sub.add_argument("--reserved", action="append", default=[], metavar="TASK_ID",
                         help="task assigned to another worker (repeatable)")
    show = subs.add_parser("show")
    show.add_argument("id", help="tactical task ID or exact canonical obligation ID")
    inv = subs.add_parser("inventory")
    inv.add_argument("--match", default="")
    inv.add_argument("--workstream", choices=WORKSTREAMS)
    inv.add_argument("--wave", type=int)
    inv.add_argument("--limit", type=int, default=12)
    inv.add_argument("--offset", type=int, default=0)
    check = subs.add_parser("check")
    check.add_argument("--paths", action="store_true", help="also check source paths in this checkout")
    args = parser.parse_args()
    try:
        plan = load_plan(args.live)
        tasks = validate_catalog(read_json(CATALOG), plan)
        summary = summarize(plan)
        items = {row["id"]: row for row in plan["items"]}
        result = {"inventory": summary}
        if args.command in ("list", "next"):
            queue = task_queue(tasks, args.done, args.reserved)
            if args.command == "list":
                result["queue"] = queue
            else:
                drift = any(summary[key] for key in (
                    "changed_contracts", "new_obligations",
                    "outside_whole_library_dependency_root"
                ))
                if drift:
                    raise ValueError("inventory drift: review before selecting a candidate")
                next_id = next((row["id"] for row in queue if row["status"] == "candidate"), None)
                result["task"] = task_detail(tasks[next_id], items) if next_id else None
        elif args.command == "show":
            if args.id in tasks:
                result["task"] = task_detail(tasks[args.id], items)
            elif args.id in items:
                result["obligation"] = items[args.id]
                result["policy"] = (
                    "Canonical obligation is open. Dependency wave is an ordering, not "
                    "proof of prerequisite closure. Agree a bounded subtask with the coordinator."
                )
            else:
                raise ValueError(f"unknown task or obligation: {args.id}")
        elif args.command == "inventory":
            result["page"] = inventory(plan, args.match, args.workstream, args.wave,
                                       args.limit, args.offset)
        else:
            if args.paths:
                missing = sorted({
                    path for task in tasks.values() for path in task["source_paths"]
                    if not (ROOT / path).is_file()
                })
                if missing:
                    raise ValueError(f"task source paths missing: {missing}")
            result.update(status="passed", tactical_tasks=len(tasks),
                          source_paths_checked=args.paths)
        print_result(result, args.json)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
