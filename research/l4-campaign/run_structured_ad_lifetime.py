"""Replay the weighted matrix identities and mathematical lifetime contracts and inspect their axioms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NS = 'AxiomAD.L4Campaign.StructuredADLifetime.'
NAMES = ['matmul_shift', 'left_shift', 'right_shift', 'left_pairing', 'right_pairing', 'mask_linear', 'mask_pairing', 'reverse_order', 'saved_operand_live', 'adjoint_contribution_live', 'reverse_event_unique', 'lifetime_reuse_safe', 'arena_disjoint']
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}


def run(mathlib):
    from run_layout_policy import revision, PINS
    mathlib = mathlib.resolve()
    if revision(mathlib) != PINS['mathlib']:
        raise ValueError('wrong Mathlib revision')
    manifest = json.loads((mathlib/'lake-manifest.json').read_text())
    libs = [mathlib/'.lake/build/lib/lean']
    for pkg in manifest['packages']:
        path = mathlib/manifest['packagesDir']/pkg['name']
        if revision(path) != pkg['rev']:
            raise ValueError(f'wrong dependency revision: {pkg["name"]}')
        lib = path/'.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if not version.startswith('Lean (version 4.36.0,'):
        raise ValueError(f'Unexpected Lean version: {version}')
    src = (HERE / 'StructuredADLifetime.lean').read_text(encoding='utf-8')
    if set(re.findall(r'(?m)^theorem (\w+)', src)) != set(NAMES):
        raise ValueError('Unexpected theorem inventory')
    names = {NS + n for n in NAMES}
    with tempfile.TemporaryDirectory(prefix='axiomad-expansion-loops-') as tmp:
        source = Path(tmp) / 'StructuredADLifetimeAudit.lean'
        source.write_text(src + '\n' + '\n'.join('#print axioms ' + n for n in sorted(names)) + '\n', encoding='utf-8')
        result = subprocess.run(['lean', '-j1', '-DwarningAsError=true', str(source)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180, env=env)
        print(result.stdout, end='')
        result.check_returncode()
    found = {}
    for line in re.sub(r"\[([^\]]*)\]", lambda m: "[" + " ".join(m.group(1).split()) + "]", result.stdout).splitlines():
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
            'source_sha256': hashlib.sha256((HERE / 'StructuredADLifetime.lean').read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = run(args.mathlib)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
