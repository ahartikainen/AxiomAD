#!/usr/bin/env python3
"""Fail-closed contract and caller-scope inventory for native refinement.

Contract hashes describe kernel types and their local specification closure,
not proof scripts. Source scope hashes flag changes for review; they are NOT
proofs of control flow or coverage. External definitions remain pinned TCB.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "research/verification"
REGISTRY = VERIFY / "native-registry.json"
CONTRACTS = VERIFY / "native-contracts.lock.json"
SCOPE = VERIFY / "native-scope.lock.json"
RUST = "research/runtime/rust/"


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def sha(value):
    return hashlib.sha256(value).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def git(*args, root=ROOT):
    return subprocess.check_output(["git", "-C", str(root), *args])


def load_registry(path=REGISTRY):
    registry = read(path)
    if registry.get("schema_version") != 1:
        raise ValueError("unsupported native registry")
    modules = registry["modules"]
    files = [m["file"] for m in modules]
    if len(set(files)) != len(files) or any(Path(f).name != f or not f.endswith(".lean") for f in files):
        raise ValueError("duplicate or invalid native module names")
    if [m["file"] for m in modules if m["kind"] == "generated"] != ["NativeGuards.lean"]:
        raise ValueError("unsupported extraction module set")
    names = [m["namespace"] + "." + t for m in modules if m["kind"] == "native" for t in m["theorems"]]
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or duplicate native theorem registrations")
    algorithms = registry["algorithms"]
    for key in ("id", "generated_symbol", "theorem", "rust_symbol"):
        if len({a[key] for a in algorithms}) != len(algorithms):
            raise ValueError(f"duplicate algorithm {key}")
    for a in algorithms:
        if (a["theorem"] not in names or a["source"] != RUST + "src/native_guards.rs"
                or a["generated_symbol"] != "native_guards." + a["rust_symbol"]
                or a["caller_status"] != "unproved"):
            raise ValueError(f"invalid or unsupported native algorithm: {a['id']}")
    return registry


def source_scope(root=ROOT):
    """Inventory every tracked or unignored crate input, not just known callers."""
    paths = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", root=root)
    candidates = set(paths.decode().split("\0"))
    extra = {"Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml"}
    for directory in ("", "research/", "research/runtime/"):
        extra.update(directory + p for p in (".cargo/config", ".cargo/config.toml", "rust-toolchain", "rust-toolchain.toml"))
    selected = sorted(p for p in candidates if p.startswith(RUST) or p in extra)
    if not selected:
        raise ValueError("empty Rust scope")
    result = {}
    for name in selected:
        path = root / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or nonregular scoped input: {name}")
        result[name] = sha(path.read_bytes())
    return result


def check_caller_inventory(registry, root=ROOT):
    """Lexical call-site inventory (not a control-flow proof)."""
    sources = {p.relative_to(root).as_posix(): p.read_text(encoding="utf-8")
               for p in (root / RUST / "src").rglob("*.rs") if p.name != "native_guards.rs"}
    for a in registry["algorithms"]:
        pattern = re.compile(r"\b" + re.escape(a["rust_symbol"]) + r"\s*\(")
        callers = sorted(p for p, text in sources.items() if pattern.search(text))
        if sorted(a["callers"]) != callers:
            raise ValueError(f"caller inventory changed for {a['id']}: {callers}")


def check_scope(expected, actual):
    if expected != actual:
        changed = sorted(k for k in expected.keys() | actual.keys() if expected.get(k) != actual.get(k))
        raise ValueError("Rust scope requires review and refresh: " + ", ".join(changed))


def parse_declarations(results, output):
    rows = {}
    for case in results:
        if case["status"] != "passed":
            raise ValueError(f"cannot fingerprint unsuccessful module {case['file']}")
        records = [json.loads(line.removeprefix("NATIVE DECL: ")) for line in
                   (output / case["log"]).read_text(encoding="utf-8").splitlines()
                   if line.startswith("NATIVE DECL: ")]
        if len(records) != case["local_audit"]["declarations"]:
            raise ValueError(f"incomplete kernel declaration inventory in {case['file']}")
        for row in records:
            if row["name"] in rows:
                raise ValueError(f"duplicate kernel declaration {row['name']}")
            rows[row["name"]] = dict(row, module=case["file"])
    return rows


def fingerprints(rows, registry, *, full):
    """Hash the rooted graph, including local type and definition dependencies.

    For a registered extracted implementation symbol, hash its signature, not
    its executable body. Fresh extraction + kernel proof checks the body.
    Other local definitions (including unregistered generated constants) are
    locked. External constants are recorded by name and trusted via tool pins.
    """
    modules = [m for m in registry["modules"] if m["kind"] == "native" and (full or not m.get("full_only"))]
    roots = {m["namespace"] + "." + t for m in modules for t in m["theorems"]}
    generated = {a["generated_symbol"]: a for a in registry["algorithms"]}
    for symbol, a in generated.items():
        if (symbol not in rows or rows[symbol]["module"] != "NativeGuards.lean"
                or rows[symbol]["kind"] != "definition"):
            raise ValueError(f"registered extracted definition missing: {symbol}")
        theorem = rows.get(a["theorem"], {})
        if theorem.get("kind") != "theorem" or symbol not in theorem["type_references"]:
            raise ValueError(f"contract does not directly reference extracted symbol: {symbol}")
    result = {}
    for root in sorted(roots):
        if rows.get(root, {}).get("kind") != "theorem":
            raise ValueError(f"missing registered kernel theorem: {root}")
        pending, seen, local, external = [root], set(), {}, set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name not in rows:
                external.add(name)
                continue
            row = rows[name]
            entry = {k: row[k] for k in ("module", "kind", "levels", "type", "body", "unsafe", "partial")}
            if name in generated:
                entry["body"] = None
                refs = row["type_references"]
            else:
                refs = row["references"]
            # Deduplicate and include dependency names in the digest.
            entry["references"] = sorted(set(refs))
            local[name] = sha(canonical(entry))
            pending.extend(refs)
        result[root] = {"sha256": sha(canonical({"local": local, "external": sorted(external)})),
                        "local_dependencies": local, "external_dependencies": sorted(external)}
    return result


def proof_dependencies(rows, roots):
    """Informational proof-term dependency graph; never lock proof bodies."""
    report = {}
    for root in sorted(roots):
        local, external, pending = {}, set(), [root]
        while pending:
            name = pending.pop()
            if name in local or name in external:
                continue
            if name not in rows:
                external.add(name)
                continue
            row = rows[name]
            deps = sorted(set(row["references"] + row.get("proof_references", [])))
            local[name] = deps
            pending.extend(deps)
        report[root] = {"local": local, "external": sorted(external)}
    return report


def compare_append_only(old, new, *, exact=False):
    missing = old.keys() - new.keys()
    modified = {key for key in old.keys() & new.keys() if old[key] != new[key]}
    added = new.keys() - old.keys() if exact else set()
    if missing or modified or added:
        raise ValueError(f"contract integrity mismatch: missing={sorted(missing)}, modified={sorted(modified)}, unexpected={sorted(added)}")


def algorithm_bindings(registry):
    return {a["id"]: {k: a[k] for k in ("source", "rust_symbol", "generated_symbol", "theorem", "caller_status")}
            for a in registry["algorithms"]}


def check_base(base):
    """Protect established statements even if a PR regenerates its own lock."""
    try:
        old = json.loads(git("show", f"{base}:{CONTRACTS.relative_to(ROOT)}"))
    except subprocess.CalledProcessError as exc:
        # Bootstrap is an explicit governance event: only if the base truly
        # does not have a lock, and the base commit is available.
        git("cat-file", "-e", f"{base}^{{commit}}")
        if git("ls-tree", "--name-only", base, "--", str(CONTRACTS.relative_to(ROOT))).strip():
            raise ValueError("could not read existing protected contract lock") from exc
        print("BOOTSTRAP: base predates native contract lock; owner review required")
        return
    new = read(CONTRACTS)
    if old["schema_version"] != new["schema_version"] or old["tool_pins"] != new["tool_pins"]:
        raise ValueError("protected fingerprint schema or tool pins changed")
    compare_append_only(old["contracts"], new["contracts"])
    compare_append_only(old["algorithms"], new["algorithms"])
    if set(old["full_only_contracts"]) != (set(new["full_only_contracts"]) & old["contracts"].keys()):
        raise ValueError("existing contract audit scope changed")


def verify_or_update_lock(contracts, registry, tool_pins, *, full, update):
    full_only = sorted(m["namespace"] + "." + t for m in registry["modules"]
                       if m["kind"] == "native" and m.get("full_only") for t in m["theorems"])
    observed = {"schema_version": 1, "tool_pins": tool_pins,
                "contracts": contracts, "algorithms": algorithm_bindings(registry),
                "full_only_contracts": full_only}
    if update and not full:
        raise ValueError("a partial run cannot update the contract lock")
    if CONTRACTS.is_file():
        locked = read(CONTRACTS)
        for key in ("schema_version", "tool_pins"):
            if locked[key] != observed[key]:
                raise ValueError(f"contract lock {key} mismatch")
        previous = locked["contracts"] if full else {k: v for k, v in locked["contracts"].items()
                                                       if k not in locked["full_only_contracts"]}
        compare_append_only(previous, contracts, exact=not update)
        compare_append_only(locked["algorithms"], observed["algorithms"], exact=not update)
        if set(locked["full_only_contracts"]) != (set(full_only) & locked["contracts"].keys()):
            raise ValueError("existing contract audit scope changed")
    elif not update:
        raise ValueError("missing reviewed contract lock")
    if update:
        write(CONTRACTS, observed)
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check-scope", "refresh-scope", "compare-base"))
    parser.add_argument("--base")
    args = parser.parse_args()
    registry = load_registry()
    if args.action != "compare-base":
        check_caller_inventory(registry)
    if args.action == "compare-base":
        if not args.base:
            parser.error("--base is required")
        check_base(args.base)
    elif args.action == "refresh-scope":
        write(SCOPE, {"schema_version": 1, "files": source_scope()})
        print("Scope snapshot refreshed; review changes before merging (not a proof)")
    else:
        lock = read(SCOPE)
        if lock.get("schema_version") != 1:
            raise ValueError("unsupported Rust scope lock")
        check_scope(lock["files"], source_scope())
        print("Rust scope snapshot matches")


if __name__ == "__main__":
    main()
