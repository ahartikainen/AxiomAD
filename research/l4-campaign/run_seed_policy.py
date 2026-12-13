"""Fresh native proof of the staged scalar seed/layout primitives, not the AD wrapper."""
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
NS = 'AxiomAD.L4Campaign.NativeSeedPolicy.'
TARGETS = [NS + n for n in ('finite_spec', 'mask_direction_spec', 'tape_len_spec',
                           'bounded_mul_spec', 'bounded_add_spec', 'matmul_extent_spec',
                           'reduction_extent_spec')]
PINS = {
    'lean': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9',
    'mathlib': 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842',
    'charon': 'e24d723784bbaf54f33165d3b50ef1fe056de168',
    'aeneas': 'nightly-2026.12.07-7d2dc39',
    'rustc': 'rustc 1.102.0-nightly (739adecd4 2026-11-24)',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
ALLOWED_GENERATED_UNSAFE = {'seed_policy.Reduction.ctorIdx._impl'}
LOCK = HERE / 'seed-policy.lock.json'
MUTATIONS = {
    'wrong_seed_length': ('seeds != total', 'seeds == total'),
    'wrong_activity': ('if active { direction } else { 0 }', 'if active { 0 } else { direction }'),
    'wrong_nonfinite_classification': ('% 2048 != 2047', '% 2048 != 2046'),
    'wrong_matrix_extent': ('let per = inner + (inner - 1);', 'let per = inner + inner;'),
    'wrong_sd_extent': ('(2, 4 * n + 1)', '(2, 4 * n + 2)'),
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def object_hash(value) -> str:
    return digest(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def revision(path: Path) -> str:
    return subprocess.check_output(['git', '-c', f'safe.directory={path}', '-C', str(path),
                                    'rev-parse', 'HEAD'], text=True).strip()


def parse_audit(text: str, targets: list[str], allowed_unsafe: set[str]) -> dict:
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
    if any(r['partial'] or r['kind'] == 'axiom' for r in rows):
        raise ValueError('partial or axiomatic declaration')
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
    report = {'status': 'incomplete', 'certification': 'native_helpers_only',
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
        (cwd / 'seed_policy.rs').write_text(source, encoding='utf-8')
        rust_env = dict(renv, LEAN_PATH=run_env['LEAN_PATH'])
        run([aeneas / 'charon', 'rustc', '--preset', 'aeneas', '--dest', cwd, '--error-on-warnings',
             '--', '--crate-type=lib', '--edition=2021', 'seed_policy.rs'], label+'-charon', cwd, rust_env)
        run([aeneas / 'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
             '-dest', cwd, cwd / 'seed_policy.llbc'], label+'-aeneas', cwd, run_env)
        return cwd / 'SeedPolicy.lean'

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
        src = (HERE / 'seed_policy.rs').read_text(encoding='utf-8')
        proof = (HERE / 'SeedPolicyProof.lean').read_text(encoding='utf-8')
        if set(re.findall(r'(?m)^theorem (\w+)', proof)) != {n.removeprefix(NS) for n in TARGETS}:
            raise ValueError('unexpected native theorem inventory')
        extracted = extract(work, src, 'seed-policy', env)
        raw = extracted.read_bytes()
        (out / 'SeedPolicy.generated.lean').write_bytes(raw)
        generated = raw.decode('utf-8')
        if generated.count('public import Aeneas\n') != 1:
            raise ValueError('unrecognized extraction header')
        extracted.write_text(generated.replace('public import Aeneas\n', 'public import Aeneas\npublic import ResearchAudit\npublic import NativeIntegrity\n', 1)
                             + '\n#auditResearch []\n#auditNativeContracts\n', encoding='utf-8')
        generated_audit = parse_audit(compile_lean('SeedPolicy'), [], ALLOWED_GENERATED_UNSAFE)
        (work / 'SeedPolicyProof.lean').write_text('import ResearchAudit\nimport NativeIntegrity\n' + proof +
                    '\n#auditResearch [' + ', '.join(TARGETS) + ']\n' +
                    '\n'.join('#print axioms ' + n for n in TARGETS) + '\n#auditNativeContracts\n', encoding='utf-8')
        proof_audit = parse_audit(compile_lean('SeedPolicyProof'), TARGETS, set())
        audits = {'SeedPolicy': generated_audit, 'SeedPolicyProof': proof_audit}
        report['closure_constants'] = check_closure(audits)
        observed = {'schema_version': 1, 'pins': PINS, 'targets': TARGETS,
                    'source_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in
                    (HERE/'seed_policy.rs', HERE/'SeedPolicyProof.lean', HERE/'run_seed_policy.py',
                     HERE/'SeedPolicyControls.lean', ROOT/'scripts/ResearchAudit.lean', ROOT/'scripts/NativeIntegrity.lean')},
                    'extracted_sha256': digest(raw), 'declarations': fingerprints(audits)}
        if not args.bootstrap_lock and json.loads(LOCK.read_text()) != observed:
            raise ValueError('native helper source, extracted definitions or kernel fingerprint lock mismatch')
        controls = (HERE / 'SeedPolicyControls.lean').read_text(encoding='utf-8')
        parts = re.split(r'(?m)^-- control: (\w+)\n', controls)
        cases = dict(zip(parts[1::2], parts[2::2]))
        if set(cases) != set(MUTATIONS) or len(parts) != 1 + 2*len(MUTATIONS):
            raise ValueError('incomplete mutation control inventory')
        (work / 'SeedPolicyControls.lean').write_text(controls, encoding='utf-8')
        compile_lean('SeedPolicyControls')
        for name, (old, new) in MUTATIONS.items():
            if src.count(old) != 1:
                raise ValueError(f'changed mutation anchor: {name}')
            directory = out / ('mutation-' + name)
            directory.mkdir()
            # Never resolve the original generated module from this directory.
            menv = dict(env, LEAN_PATH=os.pathsep.join(map(str, [directory, *libraries])))
            extract(directory, src.replace(old, new), name, menv)
            compile_lean('SeedPolicy', name+'-extraction', directory, menv)
            # Recheck the corresponding small, independent concrete WP contract
            # against the changed extraction, not a stale compiled proof.
            (directory / 'SeedPolicyControls.lean').write_text(parts[0]+cases[name], encoding='utf-8')
            compile_lean('SeedPolicyControls', name+'-proof', directory, menv, reject=True)
            report['mutations'][name] = 'concrete WP kernel proof rejected'
        if args.bootstrap_lock:
            # Only produce a candidate lock after the full successful audit; never replace it.
            with LOCK.open('x') as f:
                json.dump(observed, f, indent=2, sort_keys=True); f.write('\n')
        report.update(status='passed', contract_lock_matches=True, target_theorems=len(TARGETS),
                      generated_declarations=generated_audit['declarations'],
                      proof_declarations=proof_audit['declarations'], public_extra_premises=0,
                      axioms=proof_audit['axioms'], policy_sha256=digest((HERE/'seed_policy.rs').read_bytes()),
                      proof_sha256=digest((HERE/'SeedPolicyProof.lean').read_bytes()),
                      lock_sha256=digest(LOCK.read_bytes()), extracted_sha256=digest(raw),
                      kernel_logs={name: digest((out/(name+'.log')).read_bytes()) for name in audits})
        print('PASS: seven native seed/layout helper contracts; five fresh negative controls; no public AD wrapper claim', flush=True)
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
