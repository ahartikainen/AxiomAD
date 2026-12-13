#!/usr/bin/env python3
"""Challenge the real Rust-to-Lean connection in disposable Git checkouts.

A negative mutation counts only if fresh extraction succeeds and the expected
contract module reports a proof error. Timeout or setup failure is not a kill.
The scope lock is deliberately refreshed inside the isolated mutant so it
cannot be the reason an implementation mutation is detected.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from native_integrity import ROOT, RUST, git, write, load_registry

GUARDS = RUST + "src/native_guards.rs"
# (name, original, replacement, expected theorem, should pass)
MUTANTS = [
    ("style-only", "/// Absolute SSA references", "// Style-only mutation.\n/// Absolute SSA references", None, True),
    ("ssa-off-by-one", "    reference < count\n", "    reference <= count\n", "prior_reference_spec", False),
    ("same-event-reuse", "    last < first\n", "    last <= first\n", "reusable_spec", False),
    ("signed-add-substitution", "pub(crate) fn signed_add(a: i64, b: i64) -> Option<i64> {\n    a.checked_add(b)\n}", "pub(crate) fn signed_add(a: i64, b: i64) -> Option<i64> {\n    a.checked_sub(b)\n}", "signed_add_spec", False),
    ("span-expiration-store", "Some(expiration) => cells[i] = Some(expiration),",
     "Some(_expiration) => cells[i] = Some(first),", "span_loop_spec", False),
    ("arena-overlap-polarity", "if !advance_span(cells, a.offset, end, a.first, a.last) {",
     "if advance_span(cells, a.offset, end, a.first, a.last) {", "validator_loop_spec", False),
    ("slot-width-substitution", "slots[a.register] = Some(Span {\n            start: a.offset,\n            len: a.len,\n        });",
     "slots[a.register] = Some(Span {\n            start: a.offset,\n            len: a.offset,\n        });", "bind_loop_spec", False),
    ("requirement-last-substitution", "a.register == register && a.first == q.first && a.last == q.last && a.len == q.len",
     "a.register == register && a.first == q.first && a.last == q.first && a.len == q.len", "requirement_matches_spec", False),
    ("inverse-index-substitution", "Some(i) => i == index,\n        None => false,",
     "Some(i) => i != index,\n        None => false,", "inverse_matches_spec", False),
    ("skip-inverse-check", "check_required_rows(required, xs, inverse) && check_inverse_rows(xs, inverse)",
     "check_required_rows(required, xs, inverse)", "check_layout_requirements_spec", False),
    ("activity-inverted-store", "active[register] = value;", "active[register] = !value;", "activity_step_spec", False),
    ("forward-second-operand", "retain_optional(last, row.a, register) && retain_optional(last, row.b, register)",
     "retain_optional(last, row.a, register) && retain_optional(last, row.a, register)", "forward_step_spec", False),
    ("reverse-arrival-skip-second", "&& mark_arrival(first, active, row.b, event)",
     "&& mark_arrival(first, active, row.a, event)", "reverse_arrival_step_spec", False),
    ("reverse-end-zero-reached", "Some(_) => reverse_event(count, register),",
     "Some(_) => Some(0),", "adjoint_end_at_spec", False),
    ("reverse-read-cross-flags", "a: if active_b { row.a } else { None },",
     "a: if active_a { row.a } else { None },", "reverse_primal_reads_spec", False),
    ("requirement-width-substitution", "                len: width,", "                len: last,", "requirement_row_spec", False),
    ('reverse-retain-skip-second', 'retain_optional(last, selected.a, event) && retain_optional(last, selected.b, event)', 'retain_optional(last, selected.a, event) && retain_optional(last, selected.a, event)', 'retain_pair_spec', False),
    ('init-projection-last', 'event: entry.first,\n        span: Span { start: entry.offset, len: entry.len },', 'event: entry.last,\n        span: Span { start: entry.offset, len: entry.len },', 'init_event_from_entry_spec', False),
    ('init-due-strict', '        if entry.event > event {\n            break;\n        }', '        if entry.event >= event {\n            break;\n        }', 'init_loop_spec', False),
    ('relative-source-wrong-end', '        (false, src.start - dst_end, end - dst_end)', '        (false, src.start - dst_end, src.start - dst_end)', 'source_range_spec', False),
    ("broadcast-swap-addends", "dst[i] = dst[i].add_contribution(contribution);",
     "dst[i] = contribution.add_contribution(dst[i]);", "broadcast_loop_spec", False),
    ("weighted-swap-multiplicands", "dst[i] = dst[i].add_weighted(weight, src[i]);",
     "dst[i] = dst[i].add_weighted(src[i], weight);", "weighted_loop_spec", False),
    ("copy-repeat-first-lane", "dst[to.start + i] = src[from.start + i];",
     "dst[to.start + i] = src[from.start];", "copy_loop_spec", False),
    ("export-inverted-activity", "    if !input.active {\n        return Some(cursor);\n    }",
     "    if input.active {\n        return Some(cursor);\n    }", "export_input_spec", False),
    ("export-accept-trailing-cells", "    cursor == dst.len()\n}",
     "    cursor <= dst.len()\n}", "export_loop_spec", False),
    ("scalar-lane-sub-add", "LANE_SUB => Some(x.minus(y)),",
     "LANE_SUB => Some(x.plus(y)),", "lane_value_spec", False),
    ("jet-mul-wrong-cross", "a.1.times(b.0).plus(a.0.times(b.1))",
     "a.1.times(b.0).plus(a.1.times(b.1))", "jet_mul_spec", False),
    ("reciprocal-curvature", "two.times(y).times(y).times(y)",
     "two.times(y).times(y)", "reciprocal_parts_spec", False),
    ("negation-no-flip", "word - 9_223_372_036_854_775_808",
     "word", "negate_word_spec", False),
    ("sqrt-curvature-sign", "slope.quotient(x).opposite().quotient(two)",
     "slope.quotient(x).quotient(two)", "sqrt_parts_spec", False),
    ("fma-unfused", "a.fused(b, c)",
     "a.times(b).plus(c)", "fma_value_spec", False),
    ("binary64-odd-ties", "(lower, center + 2, coefficient % 2 == 0)",
     "(lower, center + 2, coefficient % 2 != 0)", "rounding_cell_spec", False),
    ("binary64-root-midpoint-scale", "check_scaled_interval(n, p, lo * lo, hi * hi, 2 * power, even)",
     "check_scaled_interval(n, p, lo * lo, hi * hi, power, even)", "check_root_cell_spec", False),
    ("binary64-fma-addend-scale", "power: c.power + 1074", "power: c.power + 1073", "certify_fused_spec", False),
    ("certified-candidate-bypass", "if certify_scalar_word(op,a,b,c,out) { Some(out) } else { None }",
     "if !certify_scalar_word(op,a,b,c,out) { Some(out) } else { None }", "certified_step_spec", False),
    ("scalar-local-mixed-curvature", "5 => (a.times(b),(b,a,zero),(zero,one,zero,zero,zero,zero)),",
     "5 => (a.times(b),(b,a,zero),(zero,zero,zero,zero,zero,zero)),", "scalar_local_parts_spec", False),
    ("scalar-local-direction-cross", "scalar_dot2(zero,hab,hbb,d0,d1),zero))),",
     "scalar_dot2(zero,haa,hbb,d0,d1),zero))),", "scalar_local_direction_spec", False),
    ("trace-wrong-third-operand", "certify_scalar_word(row.op, words[row.a], words[row.b], words[row.c], words[output])",
     "certify_scalar_word(row.op, words[row.a], words[row.b], words[row.b], words[output])", "certify_trace_row_spec", False),
    ("trace-ignore-nonfinite-input", "if !finite_word(words[i]) { return false; }",
     "if finite_word(words[i]) { return false; }", "inputs_loop_spec", False),
    ("trace-check-earlier-result", "if !certify_trace_row(words, inputs + j, rows[j]) { return false; }",
     "if !certify_trace_row(words, inputs, rows[j]) { return false; }", "rows_loop_spec", False),
    ("trace-invert-input-binding", "if words[i] != expected[i] { return false; }",
     "if words[i] == expected[i] { return false; }", "prefix_loop_spec", False),
    ("trace-invert-output-binding", "if j >= words.len() || words[j] != outputs[i] { return false; }",
     "if j >= words.len() || words[j] == outputs[i] { return false; }", "outputs_loop_spec", False),
    ("trace-skip-output-binding", "if !trace_outputs_match(words, indices, outputs) { return false; }",
     "let _ = outputs;", "verify_bound_arithmetic_trace_spec", False),
]
THEOREM_MODULES = {
    "prefix_loop_spec": "NativeTraceBinding.lean",
    "outputs_loop_spec": "NativeTraceBinding.lean",
    "verify_bound_arithmetic_trace_spec": "NativeTraceBinding.lean",
    "certify_trace_row_spec": "NativeArithmeticTrace.lean",
    "inputs_loop_spec": "NativeArithmeticTrace.lean",
    "rows_loop_spec": "NativeArithmeticTrace.lean",
    "certified_step_spec": "NativeCertifiedWord.lean",
    "scalar_local_parts_spec": "NativeScalarLocal.lean",
    "scalar_local_direction_spec": "NativeScalarLocal.lean",
    "rounding_cell_spec": "NativeBinary64Cells.lean",
    "check_root_cell_spec": "NativeBinary64Cells.lean",
    "certify_fused_spec": "NativeBinary64Arithmetic.lean",
    "lane_value_spec": "NativeV4ScalarFormula.lean",
    "jet_mul_spec": "NativeV4ScalarFormula.lean",
    "reciprocal_parts_spec": "NativeV4ScalarFormula.lean",
    "sqrt_parts_spec": "NativeV4ScalarFormula.lean",
    "fma_value_spec": "NativeV4ScalarFormula.lean",
    "negate_word_spec": "NativeNegateWord.lean",
    "broadcast_loop_spec": "NativeV4Accumulation.lean",
    "weighted_loop_spec": "NativeV4WeightedAccumulation.lean",
    "copy_loop_spec": "NativeV4GradientCopy.lean",
    "export_input_spec": "NativeV4GradientExport.lean",
    "export_loop_spec": "NativeV4GradientExport.lean",
    "retain_pair_spec": "NativeV4ReverseLifetimes.lean",
    "init_event_from_entry_spec": "NativeV4InitPlan.lean",
    "init_loop_spec": "NativeV4Initialization.lean",
    "source_range_spec": "NativeV4ExecutionSchedule.lean",
    "reverse_arrival_step_spec": "NativeV4ReverseArrivals.lean",
    "adjoint_end_at_spec": "NativeV4AdjointEnds.lean",
    "reverse_primal_reads_spec": "NativeV4ReverseReads.lean",
    "activity_step_spec": "NativeV4GraphActivity.lean",
    "forward_step_spec": "NativeV4ForwardLifetimes.lean",
    "requirement_row_spec": "NativeV4BuildRequirements.lean",
    "span_loop_spec": "NativeV4SpanLoop.lean",
    "validator_loop_spec": "NativeV4ArenaLoop.lean",
    "bind_loop_spec": "NativeV4SlotBinding.lean",
    "requirement_matches_spec": "NativeV4Requirements.lean",
    "inverse_matches_spec": "NativeV4Requirements.lean",
    "check_layout_requirements_spec": "NativeV4Requirements.lean",
}


def copy_checkout(destination):
    paths = sorted(set(git("ls-files", "-z", "--cached", "--others", "--exclude-standard").decode().split("\0")) - {""})
    for name in paths:
        src, dst = ROOT / name, destination / name
        if not src.is_file() or src.is_symlink():
            raise ValueError(f"unsupported or absent fixture input {name}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    subprocess.run(["git", "init", "-q", str(destination)], check=True)
    subprocess.run(["git", "-C", str(destination), "add", "."], check=True)
    subprocess.run(["git", "-C", str(destination), "-c", "user.name=Verification fixture", "-c",
                    "user.email=fixture@example.invalid", "commit", "-qm", "Isolated mutation fixture"], check=True)


def requires_full_audit(theorem, should_pass, registry):
    # A positive control must reproduce the complete contract lock. A focused
    # negative challenge only needs the expected theorem and its dependencies.
    if should_pass:
        return True
    target_module = THEOREM_MODULES.get(theorem, "NativeV4Admission.lean")
    return any(m["file"] == target_module and m.get("full_only")
               for m in registry["modules"])


def classify(run, output, theorem, should_pass):
    report_file = output / "results.json"
    if should_pass:
        if run.returncode != 0 or not report_file.is_file():
            return False
        report = json.loads(report_file.read_text())
        return (report.get("v4_only") is False
                and report.get("contract_integrity") == "passed")
    if run.returncode == 0 or not report_file.is_file():
        return False
    report = json.loads(report_file.read_text())
    cases = {c["file"]: c for c in report["cases"]}
    module = THEOREM_MODULES.get(theorem, "NativeV4Admission.lean")
    target = cases.get(module, {})
    if cases.get("NativeGuards.lean", {}).get("status") != "passed" or target.get("status") != "proof_failed":
        return False
    # Require a proof error in the actual expected theorem, rather than a
    # generic compile error elsewhere. The runner prepends two imports.
    source = (output / "sources" / module).read_text().splitlines()
    header = re.compile(r"^(?:private )?theorem (\w+)\b")
    start = next(i for i, line in enumerate(source, 1)
                 if (match := header.match(line)) and match.group(1) == theorem)
    stop = next((i for i, line in enumerate(source, 1) if i > start and header.match(line)), len(source) + 1)
    log = (output / target["log"]).read_text()
    errors = [int(n) for n in re.findall(re.escape(module) + r":(\d+):\d+: error:", log)]
    return any(start + 2 <= n < stop + 2 for n in errors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("mathlib", "aeneas", "nightly", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=240)
    parser.add_argument("--mutation", action="append", choices=[m[0] for m in MUTANTS],
                        help="Run only the named challenge(s); default: run all")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    results = []
    for name, old, new, theorem, should_pass in MUTANTS:
        if args.mutation and name not in args.mutation:
            continue
        out = output / name
        out.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="axiomad-mutant-") as tmp:
            checkout = Path(tmp)
            copy_checkout(checkout)
            path = checkout / GUARDS
            text = path.read_text()
            if text.count(old) != 1:
                raise ValueError(f"mutation anchor changed: {name}; review the challenge")
            path.write_text(text.replace(old, new), encoding="utf-8")
            subprocess.run([sys.executable, "scripts/native_integrity.py", "refresh-scope"], cwd=checkout, check=True)
            command = [sys.executable, "scripts/run_native_refinement.py", "--timeout", str(args.timeout)]
            if not requires_full_audit(theorem, should_pass, load_registry()):
                command.append("--v4-only")
            for key in ("mathlib", "aeneas", "nightly"):
                command += ["--" + key, str(getattr(args, key).resolve())]
            command += ["--output", str(out)]
            with (out / "run.log").open("w") as log:
                run = subprocess.run(command, cwd=checkout, stdout=log, stderr=subprocess.STDOUT)
            passed = classify(run, out, theorem, should_pass)
        results.append({"mutation": name, "expected_theorem": theorem, "expected_acceptance": should_pass,
                        "returncode": run.returncode, "challenge_passed": passed})
        write(output / "mutation-results.json", results)
        print(f"[{ 'passed' if passed else 'FAILED' }] {name}", flush=True)
    return 0 if all(r["challenge_passed"] for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
