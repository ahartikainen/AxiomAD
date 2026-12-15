"""Closure 06: fresh native extraction, scoped proof replay and regressions.

The preparation theorem is a native component contract, not certification of
public extrema AD, the outer word conversion, production allocation, or L4.
"""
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
from run_closure05 import closure

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = HERE / 'extrema-preparation.lock.json'
REFERENCE = ROOT / 'research/proof-batches/l4-expansion-05-07-closure-04/FiniteKeyReference.lean.in'
COMPONENTS = ('structured_matrix_grid.rs', 'structured_selection.rs', 'structured_workspace.rs')
LOCK_PINS = {
    'matrix-grid.lock.json': '635286911c08006514434727317d18219cdfe6e204fde4c80c226817e9081d79',
    'structured-selection.lock.json': 'faefc43ca50859efbf7033a7d2c2838f4c7ced5995d2e943fc1ed90ed2dc0e8e',
    'structured-workspace.lock.json': 'fbc68f4094d40104ce0926d2f65b778779ef0c2de1d6743370e2f707a40d5ad7',
}
REUSED = {
    'FiniteKeyReference': ['AxiomAD.L4Campaign.FiniteKeyReference.signed_zero_policy'],
    'StructuredMatrixGridProof': ['AxiomAD.L4Campaign.MatrixGrid.' + n for n in
                                  ('finite_key_spec','finite_pair_key_spec','finite_keys_spec')],
    'StructuredSelectionProof': ['AxiomAD.L4Campaign.StructuredSelection.unique_min_key_spec'],
    'StructuredWorkspaceProof': ['AxiomAD.L4Campaign.StructuredWorkspace.selected_seed_spec'],
}
NEW = ['AxiomAD.L4Campaign.NativeExtremaPreparation.prepare_extremum_spec']
SOURCE_FILES = ('extrema_preparation.rs','extrema_preparation_adapter.rs','extrema_preparation_tests.rs',
                'NativeExtremaPreparationProof.lean','run_closure06.py','run_closure05.py',
                'seeded.rs','seed_policy.rs','layout_policy.rs','source-baseline.json')
TESTS = {'exact_preparation_oracle','reject_shape_and_nonfinite','signed_zero_and_nonwinning_ties',
         'exact_capacity','staged_ad_equivalence','staged_ad_rejection'}
PREFIX = 'rounded_ssa::seeded::extrema_preparation_adapter::tests::'
MUTATIONS = {
    'invert_activity_shape': ('inputs.len() != active_len', 'inputs.len() == active_len', 'reject_shape_and_nonfinite'),
    'swap_seed_weight_and_zero': ('selected, weight, zero)', 'selected, zero, weight)', 'signed_zero_and_nonwinning_ties'),
    'reverse_extremum': ('finite_keys(inputs, maximum)', 'finite_keys(inputs, !maximum)', 'exact_preparation_oracle'),
}
NATIVE_MUTATIONS = ('invert_activity_shape','swap_seed_weight_and_zero')


def source_pins():
    paths = {HERE/n for n in SOURCE_FILES}
    # Bind exact earlier lock bytes, and replay the unchanged key/selection/seed
    # proof scripts against the combined extraction (namespace relocation only).
    for name,expected in LOCK_PINS.items():
        p = HERE/name
        if digest(p.read_bytes()) != expected:
            raise ValueError(f'previous lock changed: {name}')
        paths.add(p)
        lock = json.loads(p.read_bytes())
        if lock['pins'] != PINS:
            raise ValueError(f'previous tool pins changed: {name}')
        wanted = {HERE/n for n in COMPONENTS} | {HERE/(n+'.lean') for n in REUSED if n!='FiniteKeyReference'}
        wanted |= {REFERENCE, HERE/'run_workspace_native.py',ROOT/'scripts/NativeIntegrity.lean',ROOT/'scripts/ResearchAudit.lean'}
        for path,sha in lock['source_sha256'].items():
            q = ROOT/path
            if q in wanted:
                if digest(q.read_bytes()) != sha:
                    raise ValueError(f'previously audited source changed: {path}')
                paths.add(q)
    required = {HERE/n for n in COMPONENTS} | {HERE/(n+'.lean') for n in REUSED if n!='FiniteKeyReference'}
    required |= {REFERENCE,HERE/'run_workspace_native.py',ROOT/'scripts/NativeIntegrity.lean',ROOT/'scripts/ResearchAudit.lean'}
    if not required <= paths:
        raise ValueError('incomplete earlier source bindings')
    base = json.loads((HERE/'source-baseline.json').read_text())['files']
    for name,expected in base.items():
        p = ROOT/'research/runtime/rust/src'/name
        if digest(p.read_bytes()) != expected:
            raise ValueError(f'changed registered Rust baseline: {name}')
        paths.add(p)
    return {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sorted(paths)}


def before(text,marker):
    if text.count(marker) != 1:
        raise ValueError(f'unexpected proof-section boundary: {marker}')
    return text.split(marker,1)[0]


def support_sources():
    t = REFERENCE.read_text(encoding='utf-8')
    if t.count('{{PROOF}}') != 1:
        raise ValueError('unexpected key reference template')
    result = {'FiniteKeyReference':t.replace('{{PROOF}}','cases maximum <;> decide')}
    for name,old,ns in (
        ('StructuredMatrixGridProof','StructuredMatrixGrid','structured_matrix_grid'),
        ('StructuredSelectionProof','StructuredSelection','structured_selection'),
        ('StructuredWorkspaceProof','StructuredWorkspace','structured_workspace')):
        s = (HERE/(name+'.lean')).read_text(encoding='utf-8')
        for marker in ('import '+old+'\n','ControlFlow '+ns+'\n'):
            if s.count(marker) != 1:
                raise ValueError(f'unexpected proof import: {name}')
        s = s.replace('import '+old+'\n','import ExtremaPreparation\n').replace(
            'ControlFlow '+ns+'\n','ControlFlow extrema_preparation.'+ns+'\n')
        if ns=='structured_matrix_grid':
            # Keep only key conversion and key-array contracts; omit grid proof.
            start='abbrev RefOperand := Nat × Nat'
            end='def pairKeyRef '
            if s.count(start)!=1 or s.count(end)!=1:
                raise ValueError('unexpected key proof section boundaries')
            s = s[:s.index(start)] + s[s.index(end):]
        elif ns=='structured_selection':
            marker='end AxiomAD.L4Campaign.StructuredSelection\n'
            if s.count(marker)!=3:
                raise ValueError('unexpected selection proof sections')
            s = s.split(marker,1)[0] + marker
        else:
            s = before(s,'-- Independent mathematical prefix sum').replace('import ExpansionLoops\n','')
            s += '\nend AxiomAD.L4Campaign.StructuredWorkspace\n'
        result[name]=s
    return result


def variant(source,name):
    old,new,_ = MUTATIONS[name]
    if source.count(old)!=1:
        raise ValueError(f'nonunique mutation: {name}')
    return source.replace(old,new,1)


def native(args):
    if args.bootstrap_lock == LOCK.exists():
        raise ValueError('bootstrap must create a new lock; replay requires a reviewed lock')
    pins=source_pins()
    mathlib,aeneas,nightly=[getattr(args,n).resolve() for n in ('mathlib','aeneas','nightly')]
    if revision(mathlib)!=PINS['mathlib']:
        raise ValueError('unexpected Mathlib revision')
    libs=[aeneas/'backends/lean/.lake/build/lib/lean',mathlib/'.lake/build/lib/lean']
    for pkg in json.loads((mathlib/'lake-manifest.json').read_text())['packages']:
        path=mathlib/'.lake/packages'/pkg['name']
        if revision(path)!=pkg['rev']:
            raise ValueError(f'unexpected Mathlib package revision: {pkg["name"]}')
        lib=path/'.lake/build/lib/lean'
        if lib.is_dir(): libs.append(lib)
    if not all(p.is_dir() for p in libs[:2]):
        raise ValueError('missing compiled Mathlib or Aeneas library')
    out=args.output.resolve(); out.mkdir(parents=True,exist_ok=False)
    report={'status':'incomplete','certification':'native_extremum_preparation_component_only',
            'whole_library_l4':False,'extrema_ad_adapter_refinement':False,'native_ad_wrapper_refinement':False,
            'matrix_outer_adapter_refinement':False,'production_allocator_refinement':False,
            'source_pins':pins,'versions':{},'mutations':{}}
    source=(HERE/'extrema_preparation.rs').read_text(encoding='utf-8')
    proof=(HERE/'NativeExtremaPreparationProof.lean').read_text(encoding='utf-8')
    support=support_sources()

    def env(work):
        e=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*libs])),CARGO_NET_OFFLINE='true')
        return e,dict(e,PATH=str(nightly/'bin')+os.pathsep+e['PATH'],
                      LD_LIBRARY_PATH=os.pathsep.join(filter(None,[str(nightly/'lib'),e.get('LD_LIBRARY_PATH')])),
                      CHARON_TOOLCHAIN_IS_IN_PATH='1')

    def command(cmd,label,work,e,reject=False):
        log=out/(label+'.log'); print(label,flush=True)
        with log.open('w',encoding='utf-8') as f:
            p=subprocess.run(list(map(str,cmd)),cwd=work,env=e,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
        text=log.read_text(encoding='utf-8',errors='replace')
        if reject:
            errors=[line for line in text.splitlines() if ': error:' in line]
            if p.returncode!=1 or not errors or not all('NativeExtremaPreparationProof.lean:' in x for x in errors) or not re.search(
                r'error: (unsolved goals|Type mismatch|type mismatch|Application type mismatch|Tactic .* failed|scalar_tac failed|omega could not prove)',text):
                raise ValueError(f'expected semantic kernel rejection of wrapper: {label}')
        else: p.check_returncode()
        return text

    def lean(name,label,work,e,reject=False):
        cmd=['lean',f'-M{args.memory_mib}','-DwarningAsError=true',f'--root={work}']
        if not reject: cmd+=['-j1','-o',name+'.olean']
        return command(cmd+[name+'.lean'],label,work,e,reject)

    def extract(work,rust,label):
        e,renv=env(work)
        (work/'extrema_preparation.rs').write_text(rust,encoding='utf-8')
        for name in COMPONENTS: shutil.copyfile(HERE/name,work/name)
        command([aeneas/'charon','rustc','--preset','aeneas','--dest',work,'--error-on-warnings','--',
                 '--crate-type=lib','--edition=2021','extrema_preparation.rs'],label+'-charon',work,renv)
        command([aeneas/'aeneas','-backend','lean','-abort-on-error','-warnings-as-errors','-dest',work,
                 work/'extrema_preparation.llbc'],label+'-aeneas',work,e)
        return (work/'ExtremaPreparation.lean').read_bytes()

    def audit(name,text,targets,work,e,generated=False):
        if generated:
            marker='public import Aeneas\n'
            if text.count(marker)!=1: raise ValueError('unrecognized extraction header')
            text=text.replace(marker,marker+'public import ResearchAudit\npublic import NativeIntegrity\n',1)
        else: text='import ResearchAudit\nimport NativeIntegrity\n'+text
        text+='\n#auditResearch ['+', '.join(targets)+']\n'
        text+=''.join('#print axioms '+n+'\n' for n in targets)+'#auditNativeContracts\n'
        (work/(name+'.lean')).write_text(text,encoding='utf-8')
        log=lean(name,name,work,e)
        allowed={'extrema_preparation.structured_selection.DotOp.ctorIdx._impl',
                 'extrema_preparation.structured_workspace.SdOp.ctorIdx._impl'} if generated else set()
        return parse_audit(log,targets,allowed)

    try:
        work=out/'build';work.mkdir();e,renv=env(work)
        for name,cmd,venv in (('lean',['lean','--version'],e),('charon',[aeneas/'charon','version'],renv),
                            ('aeneas',[aeneas/'aeneas','-version'],e),('rustc',[nightly/'bin/rustc','--version'],renv)):
            value=command(cmd,name+'-version',work,venv).strip()
            if PINS[name] not in value: raise ValueError(f'wrong {name} version: {value}')
            report['versions'][name]=value
        report['versions']['mathlib']=PINS['mathlib']
        for name in ('ResearchAudit','NativeIntegrity'):
            shutil.copyfile(ROOT/'scripts'/(name+'.lean'),work/(name+'.lean'));lean(name,name,work,e)
        raw=extract(work,source,'preparation')
        (out/'ExtremaPreparation.generated.lean').write_bytes(raw)
        audits={'ExtremaPreparation':audit('ExtremaPreparation',raw.decode(),[],work,e,True)}
        for name,text in support.items(): audits[name]=audit(name,text,REUSED[name],work,e)
        audits['NativeExtremaPreparationProof']=audit('NativeExtremaPreparationProof',proof,NEW,work,e)
        targets=[n for ts in REUSED.values() for n in ts]+NEW
        visited=closure(audits,targets)
        observed={'schema_version':1,'pins':PINS,'targets':targets,'source_sha256':pins,
                  'extracted_sha256':digest(raw),'declarations':fingerprints(audits)}
        if args.bootstrap_lock:
            with LOCK.open('x') as f: json.dump(observed,f,indent=2,sort_keys=True);f.write('\n')
        if json.loads(LOCK.read_bytes())!=observed:
            raise ValueError('extremum preparation extraction or contract fingerprint mismatch')
        report.update(contract_lock_matches=True,lock_sha256=digest(LOCK.read_bytes()),
                      declarations=sum(a['declarations'] for a in audits.values()),
                      reused_targets=sum(len(v) for v in REUSED.values()),new_native_targets=len(NEW),
                      public_native_extra_premises=0,extracted_sha256=digest(raw),closure_constants=visited,
                      source_sha256=digest(source.encode()))
        # The wrapper-only negative controls use fresh native extraction. Reuse
        # the already-audited support modules only when *every other byte* of
        # the generated Lean file is identical. A positive rename control
        # checks that the transplant itself is semantics preserving.
        def split_wrapper(generated):
            text=generated.decode('utf-8')
            marker='def prepare_extremum\n'
            if text.count(marker)!=1: raise ValueError('unexpected generated wrapper')
            start=text.index(marker);end=text.index('\n/-- ',start)
            return text[:start]+text[end:],text[start:end]
        reference_support,original_wrapper=split_wrapper(raw)
        def probe(name,generated,reject):
            support_bytes,wrapper=split_wrapper(generated)
            if support_bytes!=reference_support:
                raise ValueError(f'negative-control support definitions changed: {name}')
            prefix='namespace extrema_preparation\nopen Aeneas Aeneas.Std Result ControlFlow Error\n'
            injected=prefix+wrapper.replace('def prepare_extremum\n','def mutant_prepare_extremum\n',1)+'\nend extrema_preparation\n\n'
            changed=re.sub(r'\bprepare_extremum\b','mutant_prepare_extremum',proof)
            marker='namespace AxiomAD.L4Campaign.NativeExtremaPreparation\n'
            if changed.count(marker)!=1: raise ValueError('unexpected wrapper proof namespace')
            changed=changed.replace(marker,injected+marker,1)
            w=out/('probe-'+name);w.mkdir()
            (w/'NativeExtremaPreparationProof.lean').write_text(changed,encoding='utf-8')
            pe=dict(e,LEAN_PATH=str(work)+os.pathsep+e['LEAN_PATH'])
            lean('NativeExtremaPreparationProof','probe-'+name,w,pe,reject)
        probe('positive',raw,False)
        for name in NATIVE_MUTATIONS:
            w=out/('mutation-'+name);w.mkdir()
            mutated=extract(w,variant(source,name),'mutation-'+name)
            (out/('mutation-'+name+'.generated.lean')).write_bytes(mutated)
            _,mutated_wrapper=split_wrapper(mutated)
            if mutated_wrapper==original_wrapper: raise ValueError(f'ineffective mutation: {name}')
            probe(name,mutated,True)
            report['mutations'][name]='fresh extraction and kernel proof rejected'
        report['status']='passed'
    finally:
        (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='source_pins'},sort_keys=True))


def regression(args):
    pins=source_pins(); rustc=[args.rustc]+(['+'+args.toolchain] if args.toolchain else [])
    version=subprocess.check_output([*rustc,'--version'],text=True).strip()
    if not version.startswith('rustc 1.100.1 '): raise ValueError(f'wrong Rust version: {version}')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    baseline=json.loads((HERE/'source-baseline.json').read_text())['files']
    source=(HERE/'extrema_preparation.rs').read_text(encoding='utf-8')
    staged=(*COMPONENTS,'seeded.rs','seed_policy.rs','layout_policy.rs','extrema_preparation.rs',
            'extrema_preparation_adapter.rs','extrema_preparation_tests.rs')
    with tempfile.TemporaryDirectory(prefix='axiomad-closure06-') as tmp:
        work=Path(tmp);mods=[]
        for name,expected in baseline.items():
            raw=(ROOT/'research/runtime/rust/src'/name).read_bytes()
            if digest(raw)!=expected: raise ValueError(f'changed native source: {name}')
            (work/name).write_bytes(raw);mods.append(f'mod {Path(name).stem};')
        for name in staged: shutil.copyfile(HERE/name,work/name)
        for name,child in [('rounded_ssa.rs','seeded'),('seeded.rs','extrema_preparation_adapter')]:
            with (work/name).open('a') as f:f.write(f'\n#[path = "{child}.rs"] pub mod {child};\n')
        (work/'main.rs').write_text('\n'.join(mods)+'\nfn negate_f64(x: f64) -> f64 { f64::from_bits(native_guards::negate_word(x.to_bits())) }\n')
        binary=work/'tests'
        def compile_variant(text):
            (work/'extrema_preparation.rs').write_text(text,encoding='utf-8')
            subprocess.run([*rustc,'--edition=2021','--test','-A','dead_code',str(work/'main.rs'),'-o',str(binary)],check=True,timeout=180)
        compile_variant(source)
        p=subprocess.run([str(binary)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        (out/'positive.log').write_text(p.stdout);p.check_returncode()
        found=set(re.findall(r'^test '+re.escape(PREFIX)+r'(\w+) \.\.\. ok$',p.stdout,re.M))
        m=re.search(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;',p.stdout)
        if found!=TESTS or not m or int(m.group(1))!=37+len(TESTS): raise ValueError('unexpected regression inventory')
        mutations={}
        for name,(_,_,test) in MUTATIONS.items():
            compile_variant(variant(source,name))
            p=subprocess.run([str(binary),'--exact',PREFIX+test],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
            (out/(name+'.log')).write_text(p.stdout)
            if p.returncode!=101 or f'test {PREFIX}{test} ... FAILED' not in p.stdout or '0 passed; 1 failed;' not in p.stdout or 'assertion' not in p.stdout:
                raise ValueError(f'mutation not rejected by intended assertion: {name}')
            mutations[name]='compiled Rust regression rejected'
    report={'status':'passed','certification':'candidate_only','whole_library_l4':False,
            'extrema_ad_adapter_refinement':False,'native_ad_wrapper_refinement':False,'rustc':version,
            'source_pins':pins,'lock_sha256':digest(LOCK.read_bytes()),'source_sha256':digest(source.encode()),
            'verified_baseline_files':len(baseline),'total_tests':37+len(TESTS),'new_tests':sorted(TESTS),'mutations':mutations}
    (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='source_pins'},sort_keys=True))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest='mode',required=True)
    n=sub.add_parser('native');n.add_argument('--mathlib',type=Path,required=True);n.add_argument('--aeneas',type=Path,required=True)
    n.add_argument('--nightly',type=Path,required=True);n.add_argument('--output',type=Path,required=True)
    n.add_argument('--memory-mib',type=int,default=4096);n.add_argument('--timeout',type=int,default=300)
    n.add_argument('--bootstrap-lock',action='store_true')
    r=sub.add_parser('regression');r.add_argument('--output',type=Path,required=True);r.add_argument('--rustc',default='rustc');r.add_argument('--toolchain')
    a=p.parse_args();(native if a.mode=='native' else regression)(a)
