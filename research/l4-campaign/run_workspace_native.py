"""Fresh extraction and strict audit of the actual staged workspace loops."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NS = 'AxiomAD.L4Campaign.NativeWorkspace.'
TARGETS = [NS + n for n in ('count_word_spec', 'count_word_decoded', 'finite_spec',
                           'mask_direction_spec', 'mask_inputs_spec', 'project_inactive_spec',
                           'reduction_prefix_spec')]
PINS = {
    'lean': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',
    'mathlib': 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842',
    'charon': 'e24d723784bbaf54f33165d3b50ef1fe056de168',
    'aeneas': 'nightly-2026.12.07-7d2dc39',
    'rustc': 'rustc 1.102.0-nightly (739adecd4 2026-11-24)',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
ALLOWED_GENERATED_UNSAFE = {'workspace_native.seed_policy.Reduction.ctorIdx._impl',
                            'workspace_native.Instruction.ctorIdx._impl'}
LOCK = HERE / 'workspace-policy.lock.json'

# Extract exact declaration bodies, changing only visibility for the audit.
# The production baseline and the staged file are locked separately.
def declaration(text: str, marker: str) -> str:
    if text.count(marker) != 1:
        raise ValueError(f'nonunique native source declaration: {marker}')
    start = text.index(marker)
    end = text.index('\n}', start) + 2
    return text[start:end]


def native_source() -> tuple[str, list[Path]]:
    baseline = json.loads((HERE / 'source-baseline.json').read_text())
    native = ROOT / 'research/runtime/rust/src'
    for name, sha in baseline['files'].items():
        if digest((native/name).read_bytes()) != sha:
            raise ValueError(f'changed native baseline: {name}')
    matvec = (native/'exact_matvec.rs').read_text()
    rounded = (native/'rounded_ssa.rs').read_text()
    extended = (native/'exact_ssa_extended.rs').read_text()
    staged = (HERE/'seeded.rs').read_text()
    constants = [line for line in (native/'exact_ssa.rs').read_text().splitlines() if line.startswith('pub const MAX_NODES:')]
    if len(constants) != 1:
        raise ValueError('missing or duplicate MAX_NODES')
    chunks = [declaration(staged, 'fn '+name) for name in
              ('mask_inputs', 'project_inactive', 'count_word', 'reduction_prefix')]
    source = ('mod seed_policy;\n'+constants[0]+'\n'+
              declaration(matvec, '#[derive(Clone, Copy)]\npub struct ActiveWord')+'\n'+
              declaration(rounded, 'macro_rules! take')+'\n'+
              declaration(extended, '#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum Instruction')+'\n'+
              '\n\n'.join('pub '+x for x in chunks)+'\n')
    paths = [HERE/name for name in ('seeded.rs', 'seed_policy.rs', 'source-baseline.json',
                                   'WorkspaceNativeProof.lean', 'ExpansionLoops.lean', 'run_workspace_native.py')]
    paths += [native/name for name in sorted(baseline['files'])]
    paths += [ROOT/'scripts/ResearchAudit.lean', ROOT/'scripts/NativeIntegrity.lean']
    return source, paths


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def object_hash(value) -> str:
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def revision(path: Path) -> str:
    return subprocess.check_output(['git', '-c', f'safe.directory={path}', '-C', str(path),
                                    'rev-parse', 'HEAD'], text=True).strip()


def parse_audit(text: str, targets: list[str], allowed_unsafe: set[str], allowed_partial: frozenset[str] = frozenset()) -> dict:
    marks = re.findall(r'RESEARCH AUDIT: (\d+) declarations, (\d+) theorems, (\d+) unsafe declarations', text)
    if len(marks) != 1:
        raise ValueError('missing or duplicate kernel audit')
    count, thms, unsafe = map(int, marks[0])
    rows = [json.loads(line.split('NATIVE DECL: ', 1)[1]) for line in text.splitlines() if 'NATIVE DECL: ' in line]
    by_name = {r['name']: r for r in rows}
    if len(rows) != count or len(by_name) != count or count == 0:
        raise ValueError('incomplete or duplicate declarations')
    actual_thms = {r['name'] for r in rows if r['kind'] == 'theorem'}
    if len(actual_thms) != thms or not set(targets) <= actual_thms:
        raise ValueError('incomplete theorem inventory')
    found_unsafe = {r['name'] for r in rows if r['unsafe']}
    if found_unsafe != allowed_unsafe or len(found_unsafe) != unsafe:
        raise ValueError('unexpected unsafe declarations')
    for name in found_unsafe:
        parent = by_name.get(name.removesuffix('.ctorIdx._impl'))
        if not parent or parent['kind'] != 'inductive' or parent['unsafe'] or parent['partial']:
            raise ValueError('unsafe helper has no safe inductive parent')
    if {r['name'] for r in rows if r['partial']} != set(allowed_partial) or any(r['kind'] == 'axiom' for r in rows):
        raise ValueError('unexpected partial or axiomatic declaration')
    for name in allowed_partial:
        parent = by_name.get(name.removesuffix('._unsafe_rec'))
        if not parent or parent['kind'] != 'definition' or parent['unsafe'] or parent['partial']:
            raise ValueError('partial codegen helper has no safe logical definition')
    if 'depends on unexpected axioms' in text:
        raise ValueError('unexpected axiom in local declaration closure')
    axioms = {}
    for name in targets:
        pat = r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]"
        hits = re.findall(pat, text)
        no_axioms = text.count(f"'{name}' does not depend on any axioms")
        if len(hits) + no_axioms != 1:
            raise ValueError(f'missing or duplicate axiom inspection: {name}')
        axs = {x.strip() for x in hits[0].split(',') if x.strip()} if hits else set()
        if not axs <= ALLOWED_AXIOMS:
            raise ValueError(f'unexpected theorem axioms: {name}: {axs}')
        axioms[name] = sorted(axs)
    premises = [json.loads(line.split('PREMISES: ', 1)[1]) for line in text.splitlines() if 'PREMISES: ' in line]
    target_premises = {r['theorem']: r['premises'] for r in premises if r['registered']}
    if set(target_premises) != set(targets) or any(target_premises.values()):
        raise ValueError('registered native helper theorem has additional premises')
    return {'rows': rows, 'declarations': count, 'theorems': thms, 'axioms': axioms,
            'generated_unsafe': sorted(found_unsafe), 'public_extra_premises': 0}


def check_closure(audits: dict) -> int:
    rows = {}
    for audit in audits.values():
        for row in audit['rows']:
            if row['name'] in rows:
                raise ValueError('duplicate declaration across modules')
            rows[row['name']] = row
    visited = set()
    pending = list(TARGETS)
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        row = rows.get(name)
        if row:
            if row['unsafe'] or row['partial'] or row['kind'] == 'axiom':
                raise ValueError(f'native theorem depends on forbidden declaration: {name}')
            pending.extend(row['references'] + row['proof_references'])
    return len(visited)


def fingerprints(audits: dict) -> dict:
    # Exclude proof body references, but never a specification's body or theorem's kernel type.
    return {module: {row['name']: object_hash({k: row[k] for k in
                ('name', 'kind', 'levels', 'type', 'body', 'unsafe', 'partial')})
            for row in audit['rows']} for module, audit in audits.items()}


def main(args) -> None:
    out, mathlib, aeneas, nightly = [getattr(args, key).resolve() for key in ('output', 'mathlib', 'aeneas', 'nightly')]
    if args.bootstrap_lock and LOCK.exists():
        raise ValueError('refusing to overwrite an existing lock')
    if not args.bootstrap_lock and not LOCK.is_file():
        raise ValueError('missing reviewed native helper lock')
    if revision(mathlib) != PINS['mathlib']:
        raise ValueError('unexpected Mathlib revision')
    libraries = [aeneas / 'backends/lean/.lake/build/lib/lean', mathlib / '.lake/build/lib/lean']
    m = json.loads((mathlib / 'lake-manifest.json').read_text())
    for pkg in m['packages']:
        path = mathlib / m['packagesDir'] / pkg['name']
        if revision(path) != pkg['rev']:
            raise ValueError(f'unexpected Mathlib package revision: {pkg["name"]}')
        lib = path / '.lake/build/lib/lean'
        if lib.is_dir():
            libraries.append(lib)
    if not all(p.is_dir() for p in libraries[:2]):
        raise ValueError('missing compiled Mathlib or Aeneas library')
    out.mkdir(parents=True, exist_ok=False)
    work = out / 'build'
    work.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libraries])), CARGO_NET_OFFLINE='true')
    renv = dict(env, PATH=str(nightly / 'bin') + os.pathsep + env['PATH'],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None, [str(nightly / 'lib'), env.get('LD_LIBRARY_PATH')])),
                CHARON_TOOLCHAIN_IS_IN_PATH='1')
    report = {'status': 'incomplete', 'certification': 'native_workspace_components_only',
              'whole_library_l4': False, 'native_ad_wrapper_refinement': False,
              'graph_builder_refinement': False, 'versions': {}, 'mutations': {}}

    def run(command, label, cwd=work, run_env=env, reject=False):
        print(label, flush=True)
        p = out / (label + '.log')
        with p.open('w', encoding='utf-8') as f:
            r = subprocess.run(list(map(str, command)), cwd=cwd, env=run_env,
                               stdout=f, stderr=subprocess.STDOUT, timeout=args.timeout)
        text = p.read_text(encoding='utf-8', errors='replace')
        if reject:
            if r.returncode != 1 or not re.search(r'error: (unsolved goals|Type mismatch|type mismatch|Tactic .* failed|scalar_tac failed|omega could not prove)', text):
                raise ValueError(f'expected semantic kernel proof failure, not a tool failure or lint warning: {label}')
        elif r.returncode != 0:
            raise ValueError(f'command failed: {label}: {p}')
        return text

    def compile_lean(name, label=None, cwd=work, run_env=env, reject=False):
        # Failed controls need no .olean output. Avoid the compiler's error-path
        # deadlock observed with the single-worker output mode.
        command = ['lean', f'-M{args.memory_mib}', '-DwarningAsError=true', f'--root={cwd}']
        if not reject:
            command += ['-j1', '-o', name + '.olean']
        return run(command + [name + '.lean'], label or name, cwd, run_env, reject)

    def extract(cwd, source, label, run_env):
        (cwd / 'workspace_native.rs').write_text(source, encoding='utf-8')
        shutil.copyfile(HERE/'seed_policy.rs', cwd/'seed_policy.rs')
        rust_env = dict(renv, LEAN_PATH=run_env['LEAN_PATH'])
        run([aeneas / 'charon', 'rustc', '--preset', 'aeneas', '--dest', cwd, '--error-on-warnings',
             '--', '--crate-type=lib', '--edition=2021', 'workspace_native.rs'], label+'-charon', cwd, rust_env)
        run([aeneas / 'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
             '-dest', cwd, cwd / 'workspace_native.llbc'], label+'-aeneas', cwd, run_env)
        return cwd / 'WorkspaceNative.lean'

    try:
        for name, command, e in (
            ('lean', ['lean', '--version'], env), ('charon', [aeneas / 'charon', 'version'], renv),
            ('aeneas', [aeneas / 'aeneas', '-version'], env), ('rustc', [nightly / 'bin/rustc', '--version'], renv),
        ):
            version = run(command, name+'-version', run_env=e).strip()
            if PINS[name] not in version:
                raise ValueError(f'wrong {name} version: {version}')
            report['versions'][name] = version
        report['versions']['mathlib'] = PINS['mathlib']
        for name in ('ResearchAudit', 'NativeIntegrity'):
            shutil.copyfile(ROOT / 'scripts' / (name + '.lean'), work / (name + '.lean'))
            compile_lean(name)
        src, paths = native_source()
        (out/'workspace_native.rs').write_text(src, encoding='utf-8')
        proof = (HERE/'WorkspaceNativeProof.lean').read_text(encoding='utf-8')
        if set(re.findall(r'(?m)^theorem (\w+)', proof)) != {n.removeprefix(NS) for n in TARGETS} | {'exponent_loop_spec'}:
            raise ValueError('unexpected native theorem inventory')
        extracted = extract(work, src, 'workspace-policy', env)
        raw = extracted.read_bytes()
        (out/'WorkspaceNative.generated.lean').write_bytes(raw)
        generated = raw.decode('utf-8')
        if generated.count('public import Aeneas\n') != 1:
            raise ValueError('unrecognized extraction header')
        extracted.write_text(generated.replace('public import Aeneas\n', 'public import Aeneas\npublic import ResearchAudit\npublic import NativeIntegrity\n', 1)
                             + '\n#auditResearch []\n#auditNativeContracts\n', encoding='utf-8')
        generated_audit = parse_audit(compile_lean('WorkspaceNative'), [], ALLOWED_GENERATED_UNSAFE)
        reference = (HERE/'ExpansionLoops.lean').read_text(encoding='utf-8')
        (work/'ExpansionLoops.lean').write_text('import ResearchAudit\nimport NativeIntegrity\n'+reference+
                    '\n#auditResearch []\n#auditNativeContracts\n', encoding='utf-8')
        # The unchanged expansion-04 reference module has compiler-generated
        # runtime helpers. Pin their exact inventory and reject any occurrence
        # in the native theorem dependency closure below.
        ref_ns = 'AxiomAD.L4Campaign.ExpansionLoops.'
        reference_audit = parse_audit(compile_lean('ExpansionLoops'), [],
            {ref_ns+'Op.ctorIdx._impl'}, frozenset(ref_ns+n+'._unsafe_rec' for n in
            ('halve', 'chronological', 'sdSquares', 'exportMask', 'maskInputs', 'prefixCode')))
        (work/'WorkspaceNativeProof.lean').write_text('import ResearchAudit\nimport NativeIntegrity\n'+proof+
                    '\n#auditResearch ['+', '.join(TARGETS)+']\n'+
                    '\n'.join('#print axioms '+n for n in TARGETS)+'\n#auditNativeContracts\n', encoding='utf-8')
        proof_audit = parse_audit(compile_lean('WorkspaceNativeProof'), TARGETS, set())
        audits = {'WorkspaceNative': generated_audit, 'ExpansionLoops': reference_audit,
                  'WorkspaceNativeProof': proof_audit}
        report['closure_constants'] = check_closure(audits)
        observed = {'schema_version': 1, 'pins': PINS, 'targets': TARGETS,
                    'source_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in paths},
                    'isolated_rust_sha256': digest(src.encode()),
                    'extracted_sha256': digest(raw), 'declarations': fingerprints(audits)}
        if not args.bootstrap_lock and json.loads(LOCK.read_text()) != observed:
            raise ValueError('workspace source, extracted definitions or kernel fingerprint lock mismatch')
        if args.bootstrap_lock:
            with LOCK.open('x') as f:
                json.dump(observed, f, indent=2, sort_keys=True); f.write('\n')
        report.update(status='passed', contract_lock_matches=True, target_theorems=len(TARGETS),
                      generated_declarations=generated_audit['declarations'],
                      reference_declarations=reference_audit['declarations'],
                      proof_declarations=proof_audit['declarations'], public_extra_premises=0,
                      axioms=proof_audit['axioms'], source_sha256=digest((HERE/'seeded.rs').read_bytes()),
                      proof_sha256=digest((HERE/'WorkspaceNativeProof.lean').read_bytes()),
                      lock_sha256=digest(LOCK.read_bytes()), extracted_sha256=digest(raw),
                      kernel_logs={name: digest((out/(name+'.log')).read_bytes()) for name in audits})
        print('PASS: native count, mask, projection and reduction-prefix components; no public AD wrapper claim', flush=True)
    except Exception as e:
        report['error'] = str(e)
        raise
    finally:
        (out/'report.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('mathlib', 'aeneas', 'nightly', 'output'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--timeout', type=int, default=180)
    p.add_argument('--memory-mib', type=int, default=8192)
    p.add_argument('--bootstrap-lock', action='store_true')
    args = p.parse_args()
    if args.timeout <= 0 or args.memory_mib <= 0:
        p.error('positive timeout and memory are required')
    main(args)
