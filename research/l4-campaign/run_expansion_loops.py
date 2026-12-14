"""Replay the independent count, seed and reduction loop contracts and inspect their axioms."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NS = 'AxiomAD.L4Campaign.ExpansionLoops.'
NAMES = ['halve_invariant', 'halve_stop', 'count_exponent_bound', 'count_loop_terminates', 'scaled_normalized', 'scaled_exact', 'fraction_exact', 'count_word_fields', 'count_word_exact', 'mask_inputs_policy', 'mask_inputs_rejection', 'mask_inputs_length', 'mask_inputs_pointwise', 'export_mask_length', 'export_mask_suffix', 'export_mask_pointwise', 'prefix_step_prior', 'prefix_final', 'mean_layout', 'sd_mean_layout', 'sd_center_operands', 'sd_first_square', 'sd_later_accumulation', 'sd_variance_operands', 'sd_exact_tape_size', 'chronological_append', 'prefix_code_length', 'prefix_code_chronological', 'sd_squares_length', 'sd_squares_next', 'sd_squares_chronological', 'mean_code_contract', 'sd_code_contract']
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}


def run():
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.36.0,'):
        raise ValueError(f'Unexpected Lean version: {version}')
    src = (HERE / 'ExpansionLoops.lean').read_text(encoding='utf-8')
    if set(re.findall(r'(?m)^theorem (\w+)', src)) != set(NAMES):
        raise ValueError('Unexpected theorem inventory')
    names = {NS + n for n in NAMES}
    with tempfile.TemporaryDirectory(prefix='axiomad-expansion-loops-') as tmp:
        source = Path(tmp) / 'ExpansionLoopsAudit.lean'
        source.write_text(src + '\n' + '\n'.join('#print axioms ' + n for n in sorted(names)) + '\n', encoding='utf-8')
        result = subprocess.run(['lean', '-j1', '-DwarningAsError=true', str(source)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180)
        print(result.stdout, end='')
        result.check_returncode()
    found = {}
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        no = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if match or no:
            name = (match or no).group(1)
            if name in found:
                raise ValueError(f'Duplicate axiom record: {name}')
            found[name] = sorted(a.strip() for a in match.group(2).split(',') if a.strip()) if match else []
    if set(found) != names or any(not set(a) <= ALLOWED for a in found.values()):
        raise ValueError('Unexpected or missing theorem axioms')
    return {'status': 'passed', 'certification': 'reference_only', 'native_refinement': False,
            'theorems': len(found), 'whole_library_l4': False, 'axioms': found, 'lean_version': version,
            'source_sha256': hashlib.sha256((HERE / 'ExpansionLoops.lean').read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
