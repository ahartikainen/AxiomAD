"""Incremental native extraction, kernel audit and regression for closure 05."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from run_workspace_native import PINS, digest, fingerprints, parse_audit, revision

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = HERE / 'matrix-assembly.lock.json'
OLD_PINS = {
    'structured_selection.rs': 'b9f2986a1976dbb565325a95be09bacc96e3a6603494b0de74e5d0cc4f750025',
    'structured_matrix_grid.rs': 'd2ecbcb0a75e4ad55e5f47b3c4d5c7d0b54024e3329cb187cb03c6b0f6da2dfe',
    'structured-selection.lock.json': 'faefc43ca50859efbf7033a7d2c2838f4c7ced5995d2e943fc1ed90ed2dc0e8e',
    'matrix-grid.lock.json': '635286911c08006514434727317d18219cdfe6e204fde4c80c226817e9081d79',
    'run_workspace_native.py': 'c756a31e63e0944ac9c426f27ec83a7ea9eaffea4757f95f79510a1bbb913310',
}
NATIVE = ['AxiomAD.L4Campaign.NativeMatrixAssembly.' + n for n in
          ('append_block_spec','finish_spec','append_exact','finish_exact','compose_exact')]
REFS = {
    'ActivityComposition': ['AxiomAD.L4Campaign.ActivityComposition.' + n for n in
        ('mask_loop_exact','project_length','project_suffix','project_index','project_idempotent',
         'adapter_exact','adapter_success','adapter_rejection','adapter_frame')],
    'MatrixAssemblyReference': ['AxiomAD.L4Campaign.MatrixAssembly.' + n for n in
        ('valid_cons','assemble_success','assemble_rejection','assemble_extent',
         'assemble_output_index','matrix_assemble_exact','matrix_output_in_bounds')],
}
NEW = ('matrix_assembly.rs','matrix_assembly_adapter.rs','matrix_assembly_tests.rs',
       'NativeMatrixAssemblyProof.lean','ActivityComposition.lean','MatrixAssemblyReference.lean','run_closure05.py')
TESTS = {'exact_matrix_plan','exact_capacity_and_rejection','append_prefix_and_order','append_guards','finish_guards'}
MUTATIONS = {
    'wrong_output_register': ('output != end - 1', 'output != end', 'append_guards'),
    'reverse_block_order': ('code.push(block[i]);', 'code.push(block[block.len()-1-i]);', 'append_prefix_and_order'),
    'reject_exact_capacity': ('if end > total ||', 'if end >= total ||', 'exact_capacity_and_rejection'),
    'wrong_final_count': ('plan.outputs.len() != cells', 'plan.outputs.len() == cells', 'finish_guards'),
}


def pins():
    for name, sha in OLD_PINS.items():
        if digest((HERE/name).read_bytes()) != sha:
            raise ValueError(f'previously audited source or lock changed: {name}')
    paths = [HERE/name for name in (*OLD_PINS,*NEW)]
    scripts = {'ResearchAudit.lean':'e40813f39fdcb9864b3d3dc0515a731bd1624eae74e395bcafb42680af926f44',
               'NativeIntegrity.lean':'4a556b813a196a470ecb3e9ba60b7c28cfe154f864779031e2d9a1e58d72a849'}
    for name, sha in scripts.items():
        path = ROOT/'scripts'/name
        if digest(path.read_bytes()) != sha:
            raise ValueError(f'audit source changed: {name}')
        paths.append(path)
    return {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in paths}


def closure(audits, targets):
    rows = {}
    for a in audits.values():
        for row in a['rows']:
            if row['name'] in rows:
                raise ValueError('duplicate local declaration')
            rows[row['name']] = row
    visited = set()
    pending = list(targets)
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


def native(args):
    if args.bootstrap_lock == LOCK.exists():
        raise ValueError('bootstrap must create a new lock; replay requires the reviewed lock')
    source_pins = pins()
    mathlib, aeneas, nightly = [getattr(args,key).resolve() for key in ('mathlib','aeneas','nightly')]
    if revision(mathlib) != PINS['mathlib']:
        raise ValueError('unexpected Mathlib revision')
    libs = [aeneas/'backends/lean/.lake/build/lib/lean',mathlib/'.lake/build/lib/lean']
    for pkg in json.loads((mathlib/'lake-manifest.json').read_text())['packages']:
        path = mathlib/'.lake/packages'/pkg['name']
        if revision(path) != pkg['rev']:
            raise ValueError(f'unexpected dependency revision: {pkg["name"]}')
        lib = path/'.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    if not all(p.is_dir() for p in libs[:2]):
        raise ValueError('missing compiled Mathlib or Aeneas library')
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    work = out/'build'
    work.mkdir()
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*libs])),CARGO_NET_OFFLINE='true')
    renv = dict(env,PATH=str(nightly/'bin')+os.pathsep+env['PATH'],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None,[str(nightly/'lib'),env.get('LD_LIBRARY_PATH')])),
                CHARON_TOOLCHAIN_IS_IN_PATH='1')
    report = {'status':'incomplete','certification':'native_append_and_finish_components_only',
              'whole_library_l4':False,'native_ad_wrapper_refinement':False,'matrix_outer_adapter_refinement':False,
              'extrema_ad_adapter_refinement':False,'production_allocator_refinement':False,'versions':{}}

    def command(cmd,label,e=env,cwd=work,reject=False):
        log = out/(label+'.log')
        print(label,flush=True)
        with log.open('w',encoding='utf-8') as f:
            proc = subprocess.run(list(map(str,cmd)),cwd=cwd,env=e,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
        text = log.read_text(encoding='utf-8',errors='replace')
        if reject:
            if proc.returncode != 1 or not re.search(r'error: (unsolved goals|Type mismatch|type mismatch|Tactic .* failed|scalar_tac failed|omega could not prove)',text):
                raise ValueError(f'expected semantic kernel rejection: {label}')
        else:
            proc.check_returncode()
        return text

    def lean(name,label=None,cwd=work,e=env,reject=False):
        cmd = ['lean',f'-M{args.memory_mib}','-DwarningAsError=true',f'--root={cwd}']
        if not reject:
            cmd += ['-o',name+'.olean']
        return command(cmd+[name+'.lean'],label or name,e,cwd,reject)

    def extract(cwd,text,label,e=renv):
        (cwd/'matrix_assembly.rs').write_text(text,encoding='utf-8')
        command([aeneas/'charon','rustc','--preset','aeneas','--dest',cwd,'--error-on-warnings',
                 '--','--crate-type=lib','--edition=2021','matrix_assembly.rs'],label+'-charon',e,cwd)
        command([aeneas/'aeneas','-backend','lean','-abort-on-error','-warnings-as-errors','-dest',cwd,
                 cwd/'matrix_assembly.llbc'],label+'-aeneas',env,cwd)
        return (cwd/'MatrixAssembly.lean').read_bytes()

    def audit(name,source,targets,generated=False,reference=False):
        if generated:
            marker = 'public import Aeneas\n'
            if source.count(marker) != 1:
                raise ValueError('unrecognized extraction header')
            source = source.replace(marker,marker+'public import ResearchAudit\npublic import NativeIntegrity\n',1)
        else:
            source = 'import ResearchAudit\nimport NativeIntegrity\n'+source
        # Reference theorems have explicit mathematical premises. Record them;
        # do not register them as unconditional native WP contracts.
        registered = [] if reference else targets
        source += '\n#auditResearch ['+', '.join(registered)+']\n'
        source += ''.join('#print axioms '+n+'\n' for n in targets)+'#auditNativeContracts\n'
        (work/(name+'.lean')).write_text(source,encoding='utf-8')
        text = lean(name)
        allowed_partial = frozenset()
        if name == "NativeMatrixAssemblyProof":
            allowed_partial = frozenset({"AxiomAD.L4Campaign.NativeMatrixAssembly.composeRef._unsafe_rec"})
        if reference:
            # Exact compiler-generated helpers only; their proof dependency
            # closure is checked below. They are also fingerprint-locked.
            allowed_partial = frozenset({
                'ActivityComposition': {'AxiomAD.L4Campaign.ActivityComposition.maskLoop._unsafe_rec',
                                        'AxiomAD.L4Campaign.ActivityComposition.project._unsafe_rec'},
                'MatrixAssemblyReference': {'AxiomAD.L4Campaign.MatrixAssembly.assemble._unsafe_rec'},
            }[name])
        result = parse_audit(text,registered,set(),allowed_partial)
        if reference:
            rows = {r['name']:r for r in result['rows']}
            for n in targets:
                if n not in rows or rows[n]['kind'] != 'theorem':
                    raise ValueError(f'missing reference theorem {n}')
                # auditResearch checked all local declarations for unexpected axioms.
            result['reference_premises'] = [json.loads(l.split('PREMISES: ',1)[1]) for l in text.splitlines()
                                          if 'PREMISES: ' in l and json.loads(l.split('PREMISES: ',1)[1])['theorem'] in targets]
        return result

    try:
        for name,cmd,e in (('lean',['lean','--version'],env),('charon',[aeneas/'charon','version'],renv),
                           ('aeneas',[aeneas/'aeneas','-version'],env),('rustc',[nightly/'bin/rustc','--version'],renv)):
            value = command(cmd,name+'-version',e).strip()
            if PINS[name] not in value:
                raise ValueError(f'wrong {name} version: {value}')
            report['versions'][name] = value
        report['versions']['mathlib'] = PINS['mathlib']
        for name in ('ResearchAudit','NativeIntegrity'):
            shutil.copyfile(ROOT/'scripts'/(name+'.lean'),work/(name+'.lean'))
            lean(name)
        src = (HERE/'matrix_assembly.rs').read_text(encoding='utf-8')
        raw = extract(work,src,'assembly')
        (out/'MatrixAssembly.generated.lean').write_bytes(raw)
        proof = (HERE/'NativeMatrixAssemblyProof.lean').read_text(encoding='utf-8')
        audits = {'MatrixAssembly':audit('MatrixAssembly',raw.decode(),[],generated=True),
                  'NativeMatrixAssemblyProof':audit('NativeMatrixAssemblyProof',proof,NATIVE)}
        for name,targets in REFS.items():
            audits[name] = audit(name,(HERE/(name+'.lean')).read_text(encoding='utf-8'),targets,reference=True)
        targets = NATIVE + [t for ts in REFS.values() for t in ts]
        report['closure_constants'] = closure(audits,targets)
        observed = {'schema_version':1,'pins':PINS,'targets':targets,'source_sha256':source_pins,
                    'extracted_sha256':digest(raw),'declarations':fingerprints(audits)}
        if args.bootstrap_lock:
            with LOCK.open('x') as f:
                json.dump(observed,f,indent=2,sort_keys=True); f.write('\n')
        elif json.loads(LOCK.read_text()) != observed:
            raise ValueError('assembly source, generated code or theorem fingerprint mismatch')
        # Fresh extraction semantic mutation; require the unchanged proof to fail.
        # Reuse compiled audit dependencies, but never the positive generated module.
        mutations = {}
        for name in ('reject_exact_capacity','wrong_final_count'):
            old,new,_ = MUTATIONS[name]
            if src.count(old) != 1:
                raise ValueError(f'nonunique mutation: {name}')
            cwd = out/name
            cwd.mkdir()
            e = dict(env,LEAN_PATH=os.pathsep.join(map(str,[cwd,*libs])))
            me = dict(renv,LEAN_PATH=e['LEAN_PATH'])
            extract(cwd,src.replace(old,new,1),name,me)
            lean('MatrixAssembly',name+'-generated',cwd,e)
            (cwd/'NativeMatrixAssemblyProof.lean').write_text(proof,encoding='utf-8')
            lean('NativeMatrixAssemblyProof',name+'-reject',cwd,e,reject=True)
            mutations[name] = 'fresh extraction and kernel proof rejected'
        report.update(status='passed',contract_lock_matches=True,native_targets=2,native_composition_targets=3,
                      reference_targets=sum(map(len,REFS.values())),public_native_extra_premises=0,
                      declarations=sum(a['declarations'] for a in audits.values()),
                      source_sha256=digest(src.encode()),extracted_sha256=digest(raw),lock_sha256=digest(LOCK.read_bytes()),
                      source_pins=source_pins,mutations=mutations,reference_premises={k:v['reference_premises']
                          for k,v in audits.items() if 'reference_premises' in v})
    except Exception as e:
        report['error'] = str(e)
        raise
    finally:
        (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')


def regression(args):
    source_pins = pins()
    if json.loads(LOCK.read_text())['source_sha256'] != source_pins:
        raise ValueError('source or proof lock mismatch')
    rustc = [args.rustc] + (['+'+args.toolchain] if args.toolchain else [])
    version = subprocess.check_output(rustc+['--version'],text=True).strip()
    if not version.startswith('rustc 1.100.1 '):
        raise ValueError(f'wrong Rust version: {version}')
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    src = (HERE/'matrix_assembly.rs').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory(prefix='axiomad-closure05-') as tmp:
        work = Path(tmp)
        for name in ('matrix_assembly.rs','matrix_assembly_adapter.rs','matrix_assembly_tests.rs',
                     'structured_selection.rs','structured_matrix_grid.rs'):
            shutil.copyfile(HERE/name,work/name)
        binary = work/'tests'
        def compile_variant(text):
            (work/'matrix_assembly.rs').write_text(text,encoding='utf-8')
            subprocess.run(rustc+['--edition=2021','--test','-A','dead_code',str(work/'matrix_assembly_adapter.rs'),
                                  '-o',str(binary)],check=True,timeout=args.timeout)
        def test(label,extra):
            p = subprocess.run([str(binary),*extra],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=args.timeout)
            (out/(label+'.log')).write_text(p.stdout,encoding='utf-8')
            return p
        compile_variant(src)
        p = test('positive',[])
        p.check_returncode()
        found = set(re.findall(r'^test tests::(\w+) \.\.\. ok$',p.stdout,re.M))
        if found != TESTS or '5 passed; 0 failed; 0 ignored;' not in p.stdout:
            raise ValueError('unexpected regression inventory')
        mutations = {}
        for name,(old,new,target) in MUTATIONS.items():
            if src.count(old) != 1:
                raise ValueError(f'nonunique mutation: {name}')
            compile_variant(src.replace(old,new,1))
            p = test(name,['--exact','tests::'+target])
            if p.returncode != 101 or f'test tests::{target} ... FAILED' not in p.stdout or '0 passed; 1 failed;' not in p.stdout:
                raise ValueError(f'mutation not rejected by intended test: {name}')
            mutations[name] = 'compiled Rust regression rejected'
    report = {'status':'passed','certification':'candidate_only','whole_library_l4':False,
              'matrix_outer_adapter_refinement':False,'rustc':version,'tests':sorted(TESTS),'total_tests':len(TESTS),
              'mutations':mutations,'source_pins':source_pins,'lock_sha256':digest(LOCK.read_bytes())}
    (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('native','regression'))
    for name in ('mathlib','aeneas','nightly','output'):
        parser.add_argument('--'+name,type=Path,required=name=='output')
    parser.add_argument('--memory-mib',type=int,default=8192)
    parser.add_argument('--timeout',type=int,default=240)
    parser.add_argument('--rustc',default='rustc')
    parser.add_argument('--toolchain')
    parser.add_argument('--bootstrap-lock',action='store_true')
    args = parser.parse_args()
    if args.mode == 'native' and not all((args.mathlib,args.aeneas,args.nightly)):
        parser.error('native mode requires mathlib, aeneas and nightly')
    if args.mode == 'regression' and args.bootstrap_lock:
        parser.error('regression mode cannot create a lock')
    if args.timeout <= 0 or args.memory_mib <= 0:
        parser.error('positive timeout and memory are required')
    (native if args.mode == 'native' else regression)(args)
