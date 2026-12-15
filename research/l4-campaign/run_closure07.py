"""Fresh extraction of the actual staged seeded_ad wrapper and exact composition.

The theorem replaces the native shape/mask/projection loops by independent list
contracts around the same rounded core expression used by Closure 03. It is
not a replay of the entire classical/numerical chain or a public API promotion.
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

from run_workspace_native import PINS, declaration, digest, fingerprints, parse_audit, revision
from run_closure05 import closure

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = ROOT / 'research/verification'
LOCK = HERE / 'seeded-wrapper.lock.json'
CORE = ROOT / 'research/proof-batches/l4-expansion-05-07-closure-03/SeededCoreComposition.lean.in'
OLD = {
    HERE/'seed-policy.lock.json': '04f83438f54b175fe8d9ae04cc3f3295961da32ce75d1e79a7bb37381c2ad1d5',
    HERE/'workspace-policy.lock.json': 'ad79151abefade4580a891e704e0b71e561f8200e536e30e42b4272f16896477',
    HERE/'matrix-assembly.lock.json': '86312442908b0516bd72a335d0ba1ad8b050cb7c10be01d88d9a0a34f2fc20e1',
    VERIFY/'rounded-ssa-classical/contracts.lock.json': 'e13321840dc5af5a285c4a80fdae5aa7dc8ffed7e76b2f3fd9715b3bb7b27d45',
    CORE: '57c780d28b70bf440f75cc1e9a0d725128b239eb51c079b7fed50797d40bd6c8',
    CORE.parent.with_suffix('.json'): '44ca087f6eeaab023b2eea459f04e4ae6aaa0f9ad80ee91dfaa6375b6a94a38d',
}
SNAPSHOTS = (
    'exact-arithmetic/ExactArithmetic.lean', 'exact-extended-arithmetic/ExactExtendedArithmetic.lean',
    'exact-matvec/ExactMatvec.lean', 'exact-ssa/ExactSsa.lean', 'exact-ssa-extended/ExactSsaExtended.lean',
    'rounded-arithmetic/RoundedArithmetic.lean', 'wide-rounded-arithmetic/WideRoundedArithmetic.lean',
    'rounded-ssa/RoundedSsa.lean', 'rounded-ssa-endpoints/RoundedEndpointExtraction.lean',
)
NS = 'AxiomAD.L4Campaign.'
REUSED = {
    'SeededAdmission': [NS+'NativeSeedPolicy.'+n for n in ('finite_spec','mask_direction_spec','tape_len_spec')],
    'SeededActivitySupport': [NS+'NativeWorkspace.'+n for n in ('mask_inputs_spec','project_inactive_spec')],
    'ActivityComposition': [NS+'ActivityComposition.'+n for n in ('project_length','project_index')],
}
NEW = [NS+'NativeSeededWrapper.'+n for n in ('mask_exact','projection_exact','seeded_wrapper_exact')]
UNSAFE = {'native_guards.'+n+'.ctorIdx._impl' for n in (
    'ArenaValidation','PrimalReadKind','exact_ssa_extended.Instruction','rounded_ssa.seeded.seed_policy.Reduction')}
PARTIAL = frozenset(NS+'ActivityComposition.'+n+'._unsafe_rec' for n in ('maskLoop','project'))
TESTS = {'dense_weighted_oracle','masking_and_projection_frame','inactive_signed_zero_and_nonfinite',
         'rejection_and_unseeded_branch','repeated_operand_and_variable_seed','exact_shape_capacity'}
PREFIX = 'rounded_ssa::seeded::seeded_wrapper_tests::'
MUTATIONS = {
    'seed_from_inputs': ('let initial = take!(input_trace(seeds));','let initial = take!(input_trace(inputs));','dense_weighted_oracle'),
    'ignore_masked_direction': ('take!(forward(&masked, code))','take!(forward(inputs, code))','masking_and_projection_frame'),
    'export_nonzero_inactive': ('let zero = constant(0);','let zero = constant(ONE);','masking_and_projection_frame'),
}
NATIVE_MUTATIONS = ('seed_from_inputs','export_nonzero_inactive')


def source_pins():
    for path,sha in OLD.items():
        if digest(path.read_bytes())!=sha: raise ValueError(f'previous proof source/lock changed: {path}')
    paths = set(OLD)
    needed = {HERE/n for n in ('seeded.rs','seed_policy.rs','SeedPolicyProof.lean','WorkspaceNativeProof.lean',
              'ActivityComposition.lean','source-baseline.json','run_workspace_native.py','run_closure05.py')}
    needed |= {ROOT/'scripts/ResearchAudit.lean',ROOT/'scripts/NativeIntegrity.lean'}
    needed |= {VERIFY/n for n in SNAPSHOTS}
    for p in OLD:
        if not p.name.endswith('lock.json'): continue
        lock = json.loads(p.read_bytes())
        if 'pins' in lock and lock['pins']!=PINS: raise ValueError(f'previous tool pins changed: {p}')
        for name,sha in lock['source_sha256'].items():
            q = ROOT/name
            if q in needed:
                if digest(q.read_bytes())!=sha: raise ValueError(f'previously audited source changed: {name}')
                paths.add(q)
    if not needed <= paths: raise ValueError('incomplete earlier source bindings')
    baseline = json.loads((HERE/'source-baseline.json').read_bytes())['files']
    for name,sha in baseline.items():
        p = ROOT/'research/runtime/rust/src'/name
        if digest(p.read_bytes())!=sha: raise ValueError(f'changed registered Rust baseline: {name}')
        paths.add(p)
    paths |= {HERE/n for n in ('NativeSeededWrapperProof.lean','seeded_wrapper_tests.rs','run_closure07.py','layout_policy.rs')}
    # The core expression itself, not just its name, must match the earlier
    # reviewed dense-core composition. The prior theorem is not replayed here.
    old = CORE.read_text(encoding='utf-8'); new = (HERE/'NativeSeededWrapperProof.lean').read_text(encoding='utf-8')
    def core(s,end):
        marker='noncomputable def denseCore '
        if s.count(marker)!=1 or s.count(end)!=1: raise ValueError('unexpected core definition boundary')
        return s[s.index(marker):s.index(end)].strip()
    if core(old,'\ndef denseMatches') != core(new,'\ndef zeroWord'):
        raise ValueError('dense-core expression drift from Closure 03')
    return {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sorted(paths)}


def isolated_source():
    text=(HERE/'seeded.rs').read_text(encoding='utf-8')
    chunks=[declaration(text,n) for n in ('pub fn seeded_ad','fn mask_inputs','fn project_inactive')]
    return 'use super::*;\n#[path = "seed_policy.rs"] mod seed_policy;\n'+'\n\n'.join(chunks)+'\n'


def variant(source,name):
    old,new,_=MUTATIONS[name]
    body=declaration(source,'pub fn seeded_ad')
    if body.count(old)!=1 or source.count(body)!=1: raise ValueError(f'nonunique wrapper mutation: {name}')
    return source.replace(body,body.replace(old,new,1),1)


def source_tree(work,source):
    baseline=json.loads((HERE/'source-baseline.json').read_bytes())['files']
    for name,sha in baseline.items():
        raw=(ROOT/'research/runtime/rust/src'/name).read_bytes()
        if digest(raw)!=sha: raise ValueError(f'changed native source: {name}')
        (work/name).write_bytes(raw)
    with (work/'native_guards.rs').open('a',encoding='utf-8') as f:
        f.write('\nextern crate self as native_guards;\n'+''.join('pub mod '+Path(n).stem+';\n' for n in baseline if n!='native_guards.rs'))
    with (work/'rounded_ssa.rs').open('a',encoding='utf-8') as f:
        f.write('\n#[path = "seeded.rs"] pub mod seeded;\n')
    (work/'seeded.rs').write_text(source,encoding='utf-8')
    shutil.copyfile(HERE/'seed_policy.rs',work/'seed_policy.rs')


def snapshot_blocks(text):
    if text.count('\nend native_guards')!=1: raise ValueError('unexpected generated namespace')
    blocks=re.split(r'\n(?=/-- \[native_guards::)',text.split('\nend native_guards')[0])[1:]
    indexed={s.splitlines()[0]:s.strip() for s in blocks}
    if not indexed or len(indexed)!=len(blocks): raise ValueError('empty or duplicate generated block')
    return indexed


def check_snapshots(raw):
    generated=snapshot_blocks(raw.decode()); count=0
    for name in SNAPSHOTS:
        old=snapshot_blocks((VERIFY/name).read_text(encoding='utf-8'))
        if any(generated.get(k)!=v for k,v in old.items()):
            raise ValueError(f'previous reviewed extraction changed: {name}')
        count+=len(old)
    return count


def support_sources():
    s=(HERE/'SeedPolicyProof.lean').read_text(encoding='utf-8')
    marker='\ndef boundedPost'
    old='import SeedPolicy\nopen Aeneas Aeneas.Std Result seed_policy'
    if s.count(marker)!=1 or s.count(old)!=1: raise ValueError('unexpected seed proof boundaries')
    s=s.split(marker,1)[0].replace(old,'import NativeGuards\nopen Aeneas Aeneas.Std Result native_guards.rounded_ssa.seeded.seed_policy')
    s+='\nend AxiomAD.L4Campaign.NativeSeedPolicy\n'
    w=(HERE/'WorkspaceNativeProof.lean').read_text(encoding='utf-8')
    start='namespace AxiomAD.L4Campaign.NativeWorkspace\nset_option autoImplicit false\nabbrev InputVec'
    end='namespace AxiomAD.L4Campaign.NativeWorkspace\nset_option autoImplicit false\nset_option maxHeartbeats 1500000\nabbrev PrefixResult'
    if w.count(start)!=1 or w.count(end)!=1: raise ValueError('unexpected workspace proof boundaries')
    w=w[w.index(start):w.index(end)]
    w=w.replace('abbrev InputVec','private theorem limit_val : MAX_NODES.val = 1048576 := by simp [MAX_NODES]\n\nabbrev InputVec',1)
    w='import SeededAdmission\nopen Aeneas Aeneas.Std Result ControlFlow native_guards native_guards.exact_matvec native_guards.exact_ssa native_guards.rounded_ssa.seeded\nopen AxiomAD.L4Campaign.NativeSeedPolicy\nset_option maxHeartbeats 2000000\n'+w
    return {'SeededAdmission':s,'SeededActivitySupport':w,
            'ActivityComposition':(HERE/'ActivityComposition.lean').read_text(encoding='utf-8')}


def native(args):
    if args.bootstrap_lock==LOCK.exists(): raise ValueError('bootstrap must create a new lock; replay requires a reviewed lock')
    pins=source_pins(); mathlib,aeneas,nightly=[getattr(args,n).resolve() for n in ('mathlib','aeneas','nightly')]
    if revision(mathlib)!=PINS['mathlib']: raise ValueError('unexpected Mathlib revision')
    libs=[aeneas/'backends/lean/.lake/build/lib/lean',mathlib/'.lake/build/lib/lean']
    for pkg in json.loads((mathlib/'lake-manifest.json').read_text())['packages']:
        p=mathlib/'.lake/packages'/pkg['name']
        if revision(p)!=pkg['rev']: raise ValueError(f'unexpected dependency revision: {pkg["name"]}')
        lib=p/'.lake/build/lib/lean'
        if lib.is_dir(): libs.append(lib)
    if not all(p.is_dir() for p in libs[:2]): raise ValueError('missing compiled Mathlib or Aeneas library')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    source=isolated_source();proof=(HERE/'NativeSeededWrapperProof.lean').read_text(encoding='utf-8')
    report={'status':'incomplete','certification':'native_seeded_wrapper_exact_composition_only',
            'native_seeded_wrapper_exact_composition':False,'native_ad_wrapper_refinement':False,
            'dense_core_classical_replayed':False,'matrix_outer_adapter_refinement':False,
            'extrema_ad_adapter_refinement':False,'production_allocator_refinement':False,
            'whole_library_l4':False,'source_pins':pins,'versions':{},'mutations':{}}
    def env(work):
        e=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*libs])),CARGO_NET_OFFLINE='true')
        return e,dict(e,PATH=str(nightly/'bin')+os.pathsep+e['PATH'],
                      LD_LIBRARY_PATH=os.pathsep.join(filter(None,[str(nightly/'lib'),e.get('LD_LIBRARY_PATH')])),
                      CHARON_TOOLCHAIN_IS_IN_PATH='1')
    def command(cmd,label,work,e,reject=False):
        log=out/(label+'.log');print(label,flush=True)
        with log.open('w',encoding='utf-8') as f:
            p=subprocess.run(list(map(str,cmd)),cwd=work,env=e,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
        text=log.read_text(encoding='utf-8',errors='replace')
        if reject:
            errors=[line for line in text.splitlines() if ': error:' in line]
            if p.returncode!=1 or not errors or not all('NativeSeededWrapperProof.lean:' in x for x in errors) or not re.search(
                r'error: (unsolved goals|Type mismatch|type mismatch|Application type mismatch|Tactic .* failed|\x27change\x27 tactic failed|scalar_tac failed|omega could not prove)',text):
                raise ValueError(f'expected kernel proof rejection of mutated wrapper: {label}')
        else: p.check_returncode()
        return text
    def lean(name,label,work,e,reject=False):
        cmd=['lean',f'-M{args.memory_mib}','-DwarningAsError=true',f'--root={work}']
        if not reject: cmd+=['-j1','-o',name+'.olean']
        return command(cmd+[name+'.lean'],label,work,e,reject)
    def extract(work,rust,label):
        e,renv=env(work);source_tree(work,rust)
        command([aeneas/'charon','rustc','--preset','aeneas','--dest',work,'--error-on-warnings','--',
                 '--crate-type=lib','--edition=2021','native_guards.rs'],label+'-charon',work,renv)
        command([aeneas/'aeneas','-backend','lean','-abort-on-error','-warnings-as-errors','-dest',work,work/'native_guards.llbc'],label+'-aeneas',work,e)
        return (work/'NativeGuards.lean').read_bytes()
    def audit(name,text,targets,work,e,generated=False):
        if generated:
            marker='public import Aeneas\n'
            if text.count(marker)!=1: raise ValueError('unrecognized extraction header')
            text=text.replace(marker,marker+'public import ResearchAudit\npublic import NativeIntegrity\n',1)
        else: text='import ResearchAudit\nimport NativeIntegrity\n'+text
        text+='\n#auditResearch ['+', '.join(targets)+']\n'+''.join('#print axioms '+n+'\n' for n in targets)+'#auditNativeContracts\n'
        (work/(name+'.lean')).write_text(text,encoding='utf-8')
        return parse_audit(lean(name,name,work,e),targets,UNSAFE if generated else set(),PARTIAL if name=='ActivityComposition' else frozenset())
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
        raw=extract(work,source,'seeded-wrapper');(out/'NativeGuards.generated.lean').write_bytes(raw)
        count=check_snapshots(raw)
        audits={'NativeGuards':audit('NativeGuards',raw.decode(),[],work,e,True)}
        for name,text in support_sources().items(): audits[name]=audit(name,text,REUSED[name],work,e)
        audits['NativeSeededWrapperProof']=audit('NativeSeededWrapperProof',proof,NEW,work,e)
        targets=[n for ts in REUSED.values() for n in ts]+NEW;visited=closure(audits,targets)
        observed={'schema_version':1,'pins':PINS,'targets':targets,'source_sha256':pins,
                  'isolated_rust_sha256':digest(source.encode()),'extracted_sha256':digest(raw),'declarations':fingerprints(audits)}
        if args.bootstrap_lock:
            with LOCK.open('x') as f: json.dump(observed,f,indent=2,sort_keys=True);f.write('\n')
        if json.loads(LOCK.read_bytes())!=observed: raise ValueError('seeded wrapper extraction or contract fingerprint mismatch')
        report.update(contract_lock_matches=True,lock_sha256=digest(LOCK.read_bytes()),
                      declarations=sum(a['declarations'] for a in audits.values()),
                      reused_targets=sum(len(v) for v in REUSED.values()),new_native_targets=len(NEW),
                      public_native_extra_premises=0,extracted_sha256=digest(raw),closure_constants=visited,
                      source_sha256=digest(source.encode()),reviewed_snapshot_blocks=count,
                      dense_core_expression_matches=True)
        def split_wrapper(generated):
            text=generated.decode('utf-8');marker='def rounded_ssa.seeded.seeded_ad\n'
            if text.count(marker)!=1: raise ValueError('unexpected generated wrapper')
            start=text.index(marker);end=text.index('\nend native_guards',start)
            if '\n/-- ' in text[start:end]: raise ValueError('unexpected trailing declarations')
            return text[:start]+text[end:],text[start:end]
        reference_support,original_wrapper=split_wrapper(raw)
        def probe(name,generated,reject):
            support_bytes,wrapper=split_wrapper(generated)
            if support_bytes!=reference_support: raise ValueError(f'mutation changed supporting definitions: {name}')
            injected='namespace native_guards\nopen Aeneas Aeneas.Std Result ControlFlow Error\n'+wrapper.replace(
                'def rounded_ssa.seeded.seeded_ad\n','def rounded_ssa.seeded.mutant_seeded_ad\n',1)+'\nend native_guards\n\n'
            changed=proof.replace('rounded_ssa.seeded.seeded_ad','rounded_ssa.seeded.mutant_seeded_ad')
            marker='namespace AxiomAD.L4Campaign.NativeSeededWrapper\n'
            if changed.count(marker)!=1: raise ValueError('unexpected proof namespace')
            changed=changed.replace(marker,injected+marker,1)
            w=out/('probe-'+name);w.mkdir();(w/'NativeSeededWrapperProof.lean').write_text(changed,encoding='utf-8')
            pe=dict(e,LEAN_PATH=str(work)+os.pathsep+e['LEAN_PATH'])
            lean('NativeSeededWrapperProof','probe-'+name,w,pe,reject)
        probe('positive',raw,False)
        for name in NATIVE_MUTATIONS:
            w=out/('mutation-'+name);w.mkdir();mutated=extract(w,variant(source,name),'mutation-'+name)
            (out/('mutation-'+name+'.generated.lean')).write_bytes(mutated)
            if split_wrapper(mutated)[1]==original_wrapper: raise ValueError(f'ineffective mutation: {name}')
            probe(name,mutated,True);report['mutations'][name]='fresh extraction and kernel proof rejected'
        report.update(status='passed',native_seeded_wrapper_exact_composition=True)
    finally:
        (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='source_pins'},sort_keys=True))


def regression(args):
    pins=source_pins();rustc=[args.rustc]+(['+'+args.toolchain] if args.toolchain else [])
    version=subprocess.check_output([*rustc,'--version'],text=True).strip()
    if not version.startswith('rustc 1.100.1 '): raise ValueError(f'wrong Rust version: {version}')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    baseline=json.loads((HERE/'source-baseline.json').read_bytes())['files'];source=(HERE/'seeded.rs').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory(prefix='axiomad-closure07-') as tmp:
        work=Path(tmp);mods=[]
        for name,sha in baseline.items():
            raw=(ROOT/'research/runtime/rust/src'/name).read_bytes()
            if digest(raw)!=sha: raise ValueError(f'changed native source: {name}')
            (work/name).write_bytes(raw);mods.append(f'mod {Path(name).stem};')
        for n in ('seed_policy.rs','layout_policy.rs','seeded_wrapper_tests.rs'): shutil.copyfile(HERE/n,work/n)
        with (work/'rounded_ssa.rs').open('a',encoding='utf-8') as f:f.write('\n#[path = "seeded.rs"] pub mod seeded;\n')
        (work/'main.rs').write_text('\n'.join(mods)+'\nfn negate_f64(x: f64) -> f64 { f64::from_bits(native_guards::negate_word(x.to_bits())) }\n',encoding='utf-8')
        binary=work/'tests'
        def compile_variant(text):
            (work/'seeded.rs').write_text(text+'\n#[cfg(test)]\n#[path = "seeded_wrapper_tests.rs"] mod seeded_wrapper_tests;\n',encoding='utf-8')
            subprocess.run([*rustc,'--edition=2021','--test','-A','dead_code',str(work/'main.rs'),'-o',str(binary)],check=True,timeout=180)
        compile_variant(source)
        p=subprocess.run([str(binary)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        (out/'positive.log').write_text(p.stdout);p.check_returncode()
        found=set(re.findall(r'^test '+re.escape(PREFIX)+r'(\w+) \.\.\. ok$',p.stdout,re.M))
        m=re.search(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;',p.stdout)
        if found!=TESTS or not m or int(m.group(1))!=37+len(TESTS): raise ValueError('unexpected regression inventory')
        mutations={}
        for name,(_,_,test) in MUTATIONS.items():
            compile_variant(variant(source,name));p=subprocess.run([str(binary),'--exact',PREFIX+test],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
            (out/(name+'.log')).write_text(p.stdout)
            if p.returncode!=101 or f'test {PREFIX}{test} ... FAILED' not in p.stdout or '0 passed; 1 failed;' not in p.stdout or not ('assertion' in p.stdout or 'unwrap()' in p.stdout):
                raise ValueError(f'mutation not rejected by intended assertion: {name}')
            mutations[name]='compiled Rust regression rejected'
    report={'status':'passed','certification':'candidate_only','whole_library_l4':False,
            'native_ad_wrapper_refinement':False,'rustc':version,'source_pins':pins,
            'lock_sha256':digest(LOCK.read_bytes()),'source_sha256':digest(isolated_source().encode()),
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
