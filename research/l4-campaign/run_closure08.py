#!/usr/bin/env python3
"""Replay the exact wrapper and test the numerical/classical transport candidate.

This does not change any registered production lock or maturity. The first
successful hosted run is exploratory evidence, not a reviewed new L4 lock.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

import run_closure07 as previous
from run_workspace_native import digest, fingerprints, parse_audit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = ROOT / 'research/verification'
CLASSICAL_LOCK = VERIFY / 'rounded-ssa-classical/contracts.lock.json'
OLD_LOCKS = {
    previous.LOCK: '36ba62f07b649cb472887471b1ac07840b2c32520afaab98227bdea2d59a43df',
    CLASSICAL_LOCK: 'e13321840dc5af5a285c4a80fdae5aa7dc8ffed7e76b2f3fd9715b3bb7b27d45',
    previous.CORE: '57c780d28b70bf440f75cc1e9a0d725128b239eb51c079b7fed50797d40bd6c8',
}
# Generated import routing and a narrowly scoped bind-proof adaptation are
# needed when using the single fresh native_guards extraction in Closure 07.
# That audit matches all 202 reviewed generated snapshot blocks.
ALIASES = {'RoundedGraphExtraction', 'RoundedLocalExtraction',
           'RoundedFmaSqrtExtraction', 'RoundedDivExtraction', 'RoundedHullExtraction',
           'RoundedEndpointExtraction', 'RoundedArithmetic', 'WideRoundedArithmetic'}
CHAIN = (
    'research/verification/NativeBinary64Scale.lean',
    'research/verification/NativeBinary64Cells.lean',
    'research/verification/NativeBinary64Arithmetic.lean',
    'research/verification/NativeNegateWord.lean',
    'research/verification/NativeBinary64Dispatch.lean',
    'research/mathlib/cases/Binary64Certificate.lean',
    'research/verification/NativeBinary64Rounding.lean',
    'research/verification/rounded-arithmetic/NativeRoundedArithmeticProof.lean',
    'research/verification/wide-rounded-arithmetic/NativeWideRoundedProof.lean',
    'research/verification/rounded-ssa-endpoints/RoundedWordOrder.lean',
    'research/verification/rounded-ssa-endpoints/NativeRoundedEndpointProof.lean',
    'research/verification/rounded-ssa-bounds/NativeRoundedBoundsProof.lean',
    'research/verification/rounded-ssa-bounds/RoundedEndpointValues.lean',
    'research/verification/rounded-ssa-bounds/NativeRoundedNumericalBounds.lean',
    'research/verification/rounded-ssa-add-sub/NativeRoundedAddSub.lean',
    'research/verification/rounded-ssa-mul/NativeRoundedMul.lean',
    'research/verification/rounded-ssa-div/NativeRoundedDiv.lean',
    'research/verification/rounded-ssa-fma-sqrt/NativeRoundedFmaSqrt.lean',
    'research/verification/rounded-ssa-local/NativeRoundedLocal.lean',
    'research/verification/rounded-ssa-graph/NativeRoundedForward.lean',
    'research/verification/rounded-ssa-graph/NativeRoundedReverse.lean',
    'research/verification/rounded-ssa-classical/NativeRoundedClassicalLocal.lean',
    'research/verification/rounded-ssa-classical/NativeRoundedClassicalForward.lean',
    'research/verification/rounded-ssa-classical/NativeRoundedClassicalReverse.lean',
    'research/verification/rounded-ssa-classical/NativeRoundedClassical.lean',
)
NS = 'AxiomAD.L4Campaign.'
TRANSPORT = [NS+'NativeSeededTransport.'+n for n in ('project_get','wrapper_transport')]
CLASSICAL = [NS+'NativeSeededClassical.'+n for n in ('zero_certified','seeded_wrapper_classical')]
CORE_TARGET = NS+'SeededCoreComposition.dense_core_classical'

# The historical endpoint projection imports Aeneas.Std.Scalar. The full
# NativeGuards module imports Aeneas, where these binds elaborate as Std.bind.
# GitHub run 49625834125 reached the endpoint proof but bind_tc_ok did not
# match. Adapt only the exact affected tactic lines, AFTER the source lock
# checks. Do not edit the historical sources, statements, or locks.
BIND_REPLAY_FIXES = {
    'NativeRoundedEndpointProof': (
        ('  simp only [lift, bind_tc_ok]\n', '  simp only [lift, bind_ok]\n', 1),
        ('    simp only [sign_result,lift,bind_tc_ok]\n',
         '    simp only [sign_result,lift,bind_ok]\n', 2),
    ),
    'NativeRoundedBoundsProof': (
        ('    simp only [bind_tc_ok]\n', '    simp only [bind_ok]\n', 1),
    ),
}


def replay_bind_proofs(module, text):
    for before, after, count in BIND_REPLAY_FIXES.get(module, ()):
        if text.count(before) != count:
            raise ValueError(f'bind replay tactic inventory changed: {module}')
        text = text.replace(before, after)
    return text


def sources():
    for path, expected in OLD_LOCKS.items():
        if digest(path.read_bytes()) != expected:
            raise ValueError(f'previous reviewed contract changed: {path}')
    # Verify all dependencies of the old exact wrapper, rather than only its
    # name or the saved .olean. The actual native replay checks these again.
    old = previous.source_pins()
    if old != json.loads(previous.LOCK.read_bytes())['source_sha256']:
        raise ValueError('Closure 07 source pins no longer match its lock')
    locked = json.loads(CLASSICAL_LOCK.read_bytes())['source_sha256']
    result = {}
    available = {'NativeGuards'}
    used_aliases = set()
    for name in CHAIN:
        p = ROOT/name
        raw = p.read_bytes()
        if digest(raw) != locked.get(name):
            raise ValueError(f'classical dependency changed: {name}')
        module = p.stem
        if module in available:
            raise ValueError(f'duplicate classical module: {module}')
        def imports(m):
            prefix, dep = m.groups()
            if dep in ALIASES:
                used_aliases.add(dep)
                return prefix+'NativeGuards'
            if dep not in available and not dep.startswith(('Mathlib.', 'Aeneas', 'Init.', 'Std', 'Lean.')):
                raise ValueError(f'unreviewed or out-of-order import: {name}: {dep}')
            return m[0]
        text = re.sub(r'(?m)^((?:public )?import )([A-Za-z0-9_.]+)$', imports, raw.decode())
        result[module] = replay_bind_proofs(module, text)
        available.add(module)
    if used_aliases != ALIASES:
        raise ValueError('generated import routing inventory changed')
    # The numerical and classical theorems precede the exact-policy proof
    # section. Retain their full original bodies; only omit imports used by
    # the later exact-policy proofs and that entire unrelated suffix.
    core = previous.CORE.read_text(encoding='utf-8')
    boundary = '-- Exact policy uses the existing independently specified input, forward,'
    if core.count(boundary) != 1:
        raise ValueError('unrecognized dense-core proof boundary')
    core = core.split(boundary,1)[0]
    for line in ('import IntegrationGuardedForwardPolicy\n', 'import IntegrationReversePolicy\n',
                 'open AxiomADBatch.ScalarIntegration03 AxiomADBatch.ScalarIntegration04\n'):
        if core.count(line) != 1:
            raise ValueError('unrecognized dense-core dependency')
        core = core.replace(line,'',1)
    if '{{PROOF}}' in core or 'theorem dense_core_classical ' not in core:
        raise ValueError('incomplete dense-core proof source')
    result['SeededCoreComposition'] = core+'\nend AxiomAD.L4Campaign.SeededCoreComposition\n'
    return result


def main(args):
    chain = sources()
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    report = {'status':'incomplete','certification':'exploratory_classical_bridge',
              'whole_library_l4':False,'production_allocator_refinement':False,
              'extrema_ad_adapter_refinement':False,'matrix_outer_adapter_refinement':False,
              'native_ad_wrapper_refinement':False,'transport_replayed':False,
              'classical_bridge_replayed':False,'fresh_wrapper_replayed':False,
              'classical_dependencies':len(CHAIN),'module_source_sha256':{},
              'new_theorem_fingerprints':{},
              'bind_replay_fixes':{m:sum(n for _,_,n in rows) for m,rows in BIND_REPLAY_FIXES.items()}}
    try:
        # The same audit and mutations as Closure 07, in a fresh directory.
        previous.native(SimpleNamespace(mathlib=args.mathlib,aeneas=args.aeneas,
            nightly=args.nightly,output=out/'wrapper',memory_mib=args.memory_mib,
            timeout=args.timeout,bootstrap_lock=False))
        earlier=json.loads((out/'wrapper/report.json').read_bytes())
        if (earlier['status'] != 'passed' or earlier['contract_lock_matches'] is not True
                or earlier['native_seeded_wrapper_exact_composition'] is not True
                or earlier['reviewed_snapshot_blocks'] != 202
                or earlier['lock_sha256'] != OLD_LOCKS[previous.LOCK]):
            raise ValueError('fresh exact wrapper replay did not reproduce Closure 07')
        report['fresh_wrapper_replayed']=True
        work=out/'wrapper/build'
        mathlib=args.mathlib.resolve()
        libs=[work,args.aeneas.resolve()/'backends/lean/.lake/build/lib/lean',mathlib/'.lake/build/lib/lean']
        for pkg in json.loads((mathlib/'lake-manifest.json').read_bytes())['packages']:
            p=mathlib/'.lake/packages'/pkg['name']/'.lake/build/lib/lean'
            if p.is_dir(): libs.append(p)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),CARGO_NET_OFFLINE='true')

        def compile_module(name,text,targets=(),inspect=()):
            if (work/(name+'.olean')).exists(): raise ValueError(f'preexisting module: {name}')
            report['module_source_sha256'][name]=digest(text.encode())
            src='import ResearchAudit\nimport NativeIntegrity\n'+text
            src+='\n#auditResearch ['+', '.join(targets)+']\n'
            src+=''.join('#print axioms '+n+'\n' for n in [*targets,*inspect])
            if targets or inspect: src+='#auditNativeContracts\n'
            (work/(name+'.lean')).write_text(src,encoding='utf-8')
            print('Replay '+name,flush=True)
            log=out/(name+'.log')
            with log.open('w',encoding='utf-8') as f:
                subprocess.run(['lean','-j1',f'-M{args.memory_mib}','-DwarningAsError=true',
                    f'--root={work}','-o',name+'.olean',name+'.lean'],cwd=work,env=env,
                    stdout=f,stderr=subprocess.STDOUT,check=True,timeout=args.timeout)
            if targets or inspect:
                body=log.read_text(encoding='utf-8')
                audit=parse_audit(body,list(targets),set())
                for n in inspect:
                    if not any(r['name']==n and r['kind']=='theorem' for r in audit['rows']):
                        raise ValueError(f'missing inspected theorem: {n}')
                    hits=re.findall(r"'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",body)
                    empty=body.count(f"'{n}' does not depend on any axioms")
                    if len(hits)+empty!=1 or any(set(x.strip() for x in h.split(',') if x.strip())-{'propext','Classical.choice','Quot.sound'} for h in hits):
                        raise ValueError(f'unexpected or missing axiom inspection: {n}')
                report['new_theorem_fingerprints'].update(fingerprints({name:audit}))

        compile_module('NativeSeededTransport',(HERE/'NativeSeededTransport.lean').read_text(encoding='utf-8'),inspect=TRANSPORT)
        report['transport_replayed']=True
        # All input proof modules are hash-bound and kernel checked. The
        # remapped imports and guarded bind simplifications never introduce
        # axioms, new premises, weakened statements or stub bodies.
        for name,text in chain.items():
            compile_module(name,text,targets=[CORE_TARGET] if name=='SeededCoreComposition' else [])
        compile_module('NativeSeededClassicalProof',(HERE/'NativeSeededClassicalProof.lean').read_text(encoding='utf-8'),targets=CLASSICAL)
        report.update(status='passed',classical_bridge_replayed=True,
                      dense_core_classical_replayed=True,new_classical_targets=len(CLASSICAL),
                      public_classical_extra_premises=0)
        # A reviewed lock migration and full public integration are separate.
    finally:
        (out/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('mathlib','aeneas','nightly','output'): p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--memory-mib',type=int,default=4096)
    p.add_argument('--timeout',type=int,default=600)
    main(p.parse_args())
