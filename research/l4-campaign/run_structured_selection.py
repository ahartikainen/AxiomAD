"""Fresh native audit of unique extremum selection and dot-product instruction blocks."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from run_workspace_native import PINS, digest, fingerprints, parse_audit, revision

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = HERE / 'structured-selection.lock.json'
NS = 'AxiomAD.L4Campaign.StructuredSelection.'
TARGETS = [NS + n for n in ('unique_min_key_spec', 'dot_block_spec', 'dot_block_schedule_spec')]
SOURCE_PATHS = [HERE / p for p in ('structured_selection.rs', 'StructuredSelectionProof.lean',
                                  'run_structured_selection.py', 'run_workspace_native.py',
                                  'structured-workspace.lock.json', 'layout-policy.lock.json')]
SOURCE_PATHS += [ROOT / 'scripts' / p for p in ('ResearchAudit.lean', 'NativeIntegrity.lean')]


def closure(audits: dict) -> int:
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


def run(args):
    out, mathlib, aeneas, nightly = [getattr(args, key).resolve() for key in ('output', 'mathlib', 'aeneas', 'nightly')]
    if args.bootstrap_lock == LOCK.exists():
        raise ValueError('bootstrap must create a new lock; normal audit requires an existing lock')
    if revision(mathlib) != PINS['mathlib']:
        raise ValueError('unexpected Mathlib revision')
    libs = [aeneas / 'backends/lean/.lake/build/lib/lean', mathlib / '.lake/build/lib/lean']
    m = json.loads((mathlib / 'lake-manifest.json').read_text())
    for pkg in m['packages']:
        path = mathlib / m['packagesDir'] / pkg['name']
        if revision(path) != pkg['rev']:
            raise ValueError(f'unexpected dependency revision: {pkg["name"]}')
        lib = path / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    if not all(p.is_dir() for p in libs[:2]):
        raise ValueError('missing compiled Mathlib or Aeneas library')
    out.mkdir(parents=True, exist_ok=False)
    work = out / 'build'
    work.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *libs])), CARGO_NET_OFFLINE='true')
    renv = dict(env, PATH=str(nightly/'bin')+os.pathsep+env['PATH'],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None, [str(nightly/'lib'), env.get('LD_LIBRARY_PATH')])),
                CHARON_TOOLCHAIN_IS_IN_PATH='1')
    report = {'status': 'incomplete', 'certification': 'native_key_selection_and_dot_block_only',
              'whole_library_l4': False, 'native_ad_wrapper_refinement': False,
              'production_allocator_refinement': False, 'matrix_builder_refinement': False,
              'extrema_word_adapter_refinement': False, 'versions': {}}

    def command(cmd, label, run_env=env):
        print(label, flush=True)
        log = out / (label+'.log')
        with log.open('w', encoding='utf-8') as f:
            subprocess.run(list(map(str, cmd)), cwd=work, env=run_env, stdout=f,
                           stderr=subprocess.STDOUT, timeout=args.timeout, check=True)
        return log.read_text(encoding='utf-8')

    def compile_lean(name):
        return command(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
                        f'--root={work}', '-o', name+'.olean', name+'.lean'], name)

    try:
        for name, cmd, e in (('lean', ['lean', '--version'], env),
                            ('charon', [aeneas/'charon', 'version'], renv),
                            ('aeneas', [aeneas/'aeneas', '-version'], env),
                            ('rustc', [nightly/'bin/rustc', '--version'], renv)):
            text = command(cmd, name+'-version', e).strip()
            if PINS[name] not in text:
                raise ValueError(f'wrong {name} version: {text}')
            report['versions'][name] = text
        report['versions']['mathlib'] = PINS['mathlib']
        for name in ('ResearchAudit', 'NativeIntegrity'):
            shutil.copyfile(ROOT/'scripts'/(name+'.lean'), work/(name+'.lean'))
            compile_lean(name)
        source = (HERE/'structured_selection.rs').read_bytes()
        (work/'structured_selection.rs').write_bytes(source)
        (out/'structured_selection.rs').write_bytes(source)
        command([aeneas/'charon', 'rustc', '--preset', 'aeneas', '--dest', work,
                 '--error-on-warnings', '--', '--crate-type=lib', '--edition=2021',
                 'structured_selection.rs'], 'structured-charon', renv)
        command([aeneas/'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
                 '-dest', work, work/'structured_selection.llbc'], 'structured-aeneas')
        extracted = work/'StructuredSelection.lean'
        raw = extracted.read_bytes()
        (out/'StructuredSelection.generated.lean').write_bytes(raw)
        header = 'public import Aeneas\n'
        text = raw.decode('utf-8')
        if text.count(header) != 1:
            raise ValueError('unrecognized extraction header')
        extracted.write_text(text.replace(header, header+'public import ResearchAudit\npublic import NativeIntegrity\n',1)
                             +'\n#auditResearch []\n#auditNativeContracts\n', encoding='utf-8')
        generated = parse_audit(compile_lean('StructuredSelection'), [], {'structured_selection.DotOp.ctorIdx._impl'})
        proof = (HERE/'StructuredSelectionProof.lean').read_text(encoding='utf-8')
        if set(re.findall(r'(?m)^theorem (\w+)', proof)) != {n.removeprefix(NS) for n in TARGETS}:
            raise ValueError('unexpected registered theorem inventory')
        (work/'StructuredSelectionProof.lean').write_text('import ResearchAudit\nimport NativeIntegrity\n'+proof+
            '\n#auditResearch ['+', '.join(TARGETS)+']\n'+
            '\n'.join('#print axioms '+n for n in TARGETS)+'\n#auditNativeContracts\n', encoding='utf-8')
        proofs = parse_audit(compile_lean('StructuredSelectionProof'), TARGETS, set())
        audits = {'StructuredSelection': generated, 'StructuredSelectionProof': proofs}
        report['closure_constants'] = closure(audits)
        observed = {'schema_version': 1, 'pins': PINS, 'targets': TARGETS,
                    'source_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in SOURCE_PATHS},
                    'extracted_sha256': digest(raw), 'declarations': fingerprints(audits)}
        if args.bootstrap_lock:
            with LOCK.open('x') as f:
                json.dump(observed, f, indent=2, sort_keys=True)
                f.write('\n')
        elif json.loads(LOCK.read_text()) != observed:
            raise ValueError('structured selection mathematical or source lock mismatch')
        report.update(status='passed', contract_lock_matches=True, target_theorems=len(TARGETS),
                      public_extra_premises=0, axioms=proofs['axioms'],
                      generated_declarations=generated['declarations'],
                      proof_declarations=proofs['declarations'], source_sha256=digest(source),
                      proof_sha256=digest((HERE/'StructuredSelectionProof.lean').read_bytes()),
                      lock_sha256=digest(LOCK.read_bytes()), extracted_sha256=digest(raw),
                      kernel_logs={name: digest((out/(name+'.log')).read_bytes()) for name in audits})
    except Exception as e:
        report['error'] = str(e)
        raise
    finally:
        (out/'report.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('mathlib','aeneas','nightly','output'):
        parser.add_argument('--'+key,type=Path,required=True)
    parser.add_argument('--timeout',type=int,default=180)
    parser.add_argument('--memory-mib',type=int,default=8192)
    parser.add_argument('--bootstrap-lock',action='store_true')
    args = parser.parse_args()
    if args.timeout <= 0 or args.memory_mib <= 0:
        parser.error('positive timeout and memory are required')
    run(args)
