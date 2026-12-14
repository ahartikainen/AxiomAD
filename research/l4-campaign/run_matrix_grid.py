"""Fresh native matrix-grid/key-array audit; reuse the locked dot-block proof."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from run_workspace_native import PINS, digest, fingerprints, parse_audit, revision
from run_structured_selection import LOCK as SELECTION_LOCK, TARGETS as OLD_TARGETS, SOURCE_PATHS as OLD_PATHS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = HERE / 'matrix-grid.lock.json'
REFERENCE = ROOT / 'research/proof-batches/l4-expansion-05-07-closure-04/FiniteKeyReference.lean.in'
NS = 'AxiomAD.L4Campaign.MatrixGrid.'
GRID_TARGETS = [NS + n for n in ('finite_key_spec', 'finite_pair_key_spec', 'finite_keys_spec',
                                  'matrix_grid_spec', 'grid_success_bounds')]
COMPOSITION_TARGETS = ['AxiomAD.L4Campaign.MatrixBlockComposition.emit_blocks_exact']
REF_TARGETS = ['AxiomAD.L4Campaign.FiniteKeyReference.signed_zero_policy']
SOURCE_PATHS = [HERE / p for p in ('structured_matrix_grid.rs', 'StructuredMatrixGridProof.lean',
                                  'MatrixBlockComposition.lean', 'run_matrix_grid.py',
                                  'run_workspace_native.py', 'run_structured_selection.py',
                                  'structured-selection.lock.json')]
SOURCE_PATHS += [REFERENCE, ROOT / 'scripts/ResearchAudit.lean', ROOT / 'scripts/NativeIntegrity.lean']


def check_closure(audits: dict) -> int:
    rows = {}
    for audit in audits.values():
        for row in audit['rows']:
            if row['name'] in rows:
                raise ValueError('duplicate local declaration')
            rows[row['name']] = row
    visited = set()
    pending = GRID_TARGETS + COMPOSITION_TARGETS + REF_TARGETS
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        row = rows.get(name)
        if row:
            if row['unsafe'] or row['partial'] or row['kind'] == 'axiom':
                raise ValueError(f'forbidden dependency: {name}')
            pending.extend(row['references'] + row['proof_references'])
    return len(visited)


def run(args):
    out, mathlib, aeneas, nightly = [getattr(args, key).resolve() for key in ('output', 'mathlib', 'aeneas', 'nightly')]
    if args.bootstrap_lock == LOCK.exists():
        raise ValueError('bootstrap must create a new lock; normal replay requires the reviewed lock')
    if revision(mathlib) != PINS['mathlib']:
        raise ValueError('unexpected Mathlib revision')
    libs = [aeneas / 'backends/lean/.lake/build/lib/lean', mathlib / '.lake/build/lib/lean']
    for pkg in json.loads((mathlib / 'lake-manifest.json').read_text())['packages']:
        path = mathlib / '.lake/packages' / pkg['name']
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
    report = {'status': 'incomplete', 'certification': 'native_grid_and_key_array_components_only',
              'whole_library_l4': False, 'native_ad_wrapper_refinement': False,
              'production_allocator_refinement': False, 'matrix_outer_adapter_refinement': False,
              'extrema_ad_adapter_refinement': False, 'versions': {}}

    def command(cmd, label, run_env=env, timeout=None):
        print(label, flush=True)
        log = out / (label+'.log')
        with log.open('w', encoding='utf-8') as f:
            subprocess.run(list(map(str, cmd)), cwd=work, env=run_env, stdout=f,
                           stderr=subprocess.STDOUT, timeout=timeout or args.timeout, check=True)
        return log.read_text(encoding='utf-8')

    def compile_lean(name):
        return command(['lean', f'-M{args.memory_mib}', '-DwarningAsError=true',
                        f'--root={work}', '-o', name+'.olean', name+'.lean'], name)

    def audit_module(name, source, targets, generated=False, allowed_unsafe=frozenset()):
        imports = 'import ResearchAudit\nimport NativeIntegrity\n'
        if generated:
            marker = 'public import Aeneas\n'
            if source.count(marker) != 1:
                raise ValueError('unrecognized extraction header')
            source = source.replace(marker, marker+'public import ResearchAudit\npublic import NativeIntegrity\n',1)
        else:
            source = imports + source
        source += '\n#auditResearch ['+', '.join(targets)+']\n'
        source += '\n'.join('#print axioms '+n for n in targets)+'\n#auditNativeContracts\n'
        (work/(name+'.lean')).write_text(source, encoding='utf-8')
        return parse_audit(compile_lean(name), targets, set(allowed_unsafe))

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
        # Reuse the exact existing selection source and proof, including its
        # entire original fingerprint inventory. Never bootstrap that lock.
        old_raw = (HERE/'structured_selection.rs').read_bytes()
        (work/'structured_selection.rs').write_bytes(old_raw)
        command([aeneas/'charon', 'rustc', '--preset', 'aeneas', '--dest', work,
                 '--error-on-warnings', '--', '--crate-type=lib', '--edition=2021',
                 'structured_selection.rs'], 'selection-charon', renv)
        command([aeneas/'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
                 '-dest', work, work/'structured_selection.llbc'], 'selection-aeneas')
        old_extraction = (work/'StructuredSelection.lean').read_bytes()
        old_generated = audit_module('StructuredSelection', old_extraction.decode(), [], True,
                                     {'structured_selection.DotOp.ctorIdx._impl'})
        old_proofs = audit_module('StructuredSelectionProof',
            (HERE/'StructuredSelectionProof.lean').read_text(), OLD_TARGETS)
        old_audits = {'StructuredSelection': old_generated, 'StructuredSelectionProof': old_proofs}
        old_lock = {'schema_version': 1, 'pins': PINS, 'targets': OLD_TARGETS,
                    'source_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in OLD_PATHS},
                    'extracted_sha256': digest(old_extraction), 'declarations': fingerprints(old_audits)}
        if json.loads(SELECTION_LOCK.read_text()) != old_lock:
            raise ValueError('locked dot proof replay mismatch')
        source = (HERE/'structured_matrix_grid.rs').read_bytes()
        (work/'structured_matrix_grid.rs').write_bytes(source)
        (out/'structured_matrix_grid.rs').write_bytes(source)
        command([aeneas/'charon', 'rustc', '--preset', 'aeneas', '--dest', work,
                 '--error-on-warnings', '--', '--crate-type=lib', '--edition=2021',
                 'structured_matrix_grid.rs'], 'grid-charon', renv)
        command([aeneas/'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
                 '-dest', work, work/'structured_matrix_grid.llbc'], 'grid-aeneas')
        raw = (work/'StructuredMatrixGrid.lean').read_bytes()
        (out/'StructuredMatrixGrid.generated.lean').write_bytes(raw)
        template = REFERENCE.read_text(encoding='utf-8')
        if template.count('{{PROOF}}') != 1:
            raise ValueError('invalid shared key reference template')
        ref = template.replace('{{PROOF}}', 'cases maximum <;> decide')
        audits = {'StructuredMatrixGrid': audit_module('StructuredMatrixGrid', raw.decode(), [], True),
                  'FiniteKeyReference': audit_module('FiniteKeyReference', ref, REF_TARGETS),
                  'StructuredMatrixGridProof': audit_module('StructuredMatrixGridProof',
                      (HERE/'StructuredMatrixGridProof.lean').read_text(), GRID_TARGETS),
                  'MatrixBlockComposition': audit_module('MatrixBlockComposition',
                      (HERE/'MatrixBlockComposition.lean').read_text(), COMPOSITION_TARGETS)}
        # Also traverse the already-audited old declarations when checking
        # the new composition's dependencies.
        report['closure_constants'] = check_closure({**audits, **old_audits})
        observed = {'schema_version': 1, 'pins': PINS, 'targets': GRID_TARGETS+COMPOSITION_TARGETS+REF_TARGETS,
                    'source_sha256': {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in SOURCE_PATHS},
                    'extracted_sha256': digest(raw), 'declarations': fingerprints(audits)}
        if args.bootstrap_lock:
            with LOCK.open('x') as f:
                json.dump(observed, f, indent=2, sort_keys=True)
                f.write('\n')
        elif json.loads(LOCK.read_text()) != observed:
            raise ValueError('matrix grid mathematical or source lock mismatch')
        report.update(status='passed', contract_lock_matches=True, native_target_theorems=len(GRID_TARGETS),
                      composition_target_theorems=len(COMPOSITION_TARGETS), reference_target_theorems=len(REF_TARGETS),
                      prior_dot_theorems=len(OLD_TARGETS), public_extra_premises=0,
                      declarations=sum(a['declarations'] for a in audits.values()),
                      source_sha256=digest(source), proof_sha256=digest((HERE/'StructuredMatrixGridProof.lean').read_bytes()),
                      composition_sha256=digest((HERE/'MatrixBlockComposition.lean').read_bytes()),
                      key_reference_sha256=digest(REFERENCE.read_bytes()), lock_sha256=digest(LOCK.read_bytes()),
                      selection_lock_sha256=digest(SELECTION_LOCK.read_bytes()), extracted_sha256=digest(raw),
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
