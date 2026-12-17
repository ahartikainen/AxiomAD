"""Exploratory Closure 09: replay the locked preparation and audit 100 lemmas."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

import run_closure06 as previous
from run_workspace_native import digest, fingerprints, parse_audit

HERE = Path(__file__).resolve().parent
NS = 'AxiomAD.L4Campaign.Closure09.'
MODULES = {
    'Closure09Winner': (),
    'Closure09Keys': (),
    'Closure09Seeds': (),
    'Closure09KeyLists': ('Closure09Keys',),
    'Closure09Preparation': ('Closure09Winner', 'Closure09Seeds', 'Closure09KeyLists'),
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def main(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = {
        'status': 'incomplete',
        'certification': 'exploratory_preparation_lemmas',
        'whole_library_l4': False,
        'extrema_ad_adapter_refinement': False,
        'native_ad_wrapper_refinement': False,
        'matrix_outer_adapter_refinement': False,
        'production_allocator_refinement': False,
        'fresh_preparation_replayed': False,
        'candidate_theorems': 100,
        'verified_theorems': 0,
        'modules': {},
    }
    try:
        previous.native(SimpleNamespace(
            mathlib=args.mathlib, aeneas=args.aeneas, nightly=args.nightly,
            output=out/'preparation', memory_mib=args.memory_mib,
            timeout=args.timeout, bootstrap_lock=False))
        earlier = json.loads((out/'preparation/report.json').read_bytes())
        if earlier['status'] != 'passed' or earlier['contract_lock_matches'] is not True:
            raise ValueError('reviewed preparation replay failed')
        report['fresh_preparation_replayed'] = True
        work = out/'preparation/build'
        mathlib = args.mathlib.resolve()
        libs = [work, args.aeneas.resolve()/'backends/lean/.lake/build/lib/lean',
                mathlib/'.lake/build/lib/lean']
        for pkg in json.loads((mathlib/'lake-manifest.json').read_bytes())['packages']:
            p = mathlib/'.lake/packages'/pkg['name']/'.lake/build/lib/lean'
            if p.is_dir():
                libs.append(p)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
                   CARGO_NET_OFFLINE='true')
        inventory = set()
        for module, dependencies in MODULES.items():
            src = (HERE/(module+'.lean')).read_text(encoding='utf-8')
            targets = [NS+n for n in re.findall(r'^theorem (\w+)\b', src, re.M)]
            if len(targets) != 20 or len(set(targets)) != 20 or inventory.intersection(targets):
                raise ValueError(f'wrong theorem inventory: {module}')
            inventory.update(targets)
            row = {'status': 'incomplete', 'source_sha256': digest(src.encode()),
                   'targets': targets}
            report['modules'][module] = row
            if any(report['modules'][d]['status'] != 'passed' for d in dependencies):
                row['status'] = 'blocked'
                continue
            if (work/(module+'.olean')).exists():
                raise ValueError(f'preexisting module: {module}')
            # Conditional lemmas have explicit mathematical hypotheses.
            # Do not register these as unconditional native contracts.
            text = 'import ResearchAudit\nimport NativeIntegrity\n'+src
            text += '\n#auditResearch []\n'
            text += ''.join('#print axioms '+n+'\n' for n in targets)
            text += '#auditNativeContracts\n'
            (work/(module+'.lean')).write_text(text, encoding='utf-8')
            print('Replay '+module, flush=True)
            log = out/(module+'.log')
            try:
                with log.open('w', encoding='utf-8') as f:
                    subprocess.run(
                        ['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
                         f'--root={work}', '-o', module+'.olean', module+'.lean'],
                        cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT,
                        check=True, timeout=args.timeout)
                body = log.read_text(encoding='utf-8')
                audit = parse_audit(body, [], set())
                actual = {r['name'] for r in audit['rows'] if r['kind'] == 'theorem'}
                if actual != set(targets):
                    raise ValueError('kernel theorem inventory mismatch')
                axioms = {}
                for n in targets:
                    hits = re.findall(r"'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]", body)
                    empty = body.count(f"'{n}' does not depend on any axioms")
                    if len(hits)+empty != 1:
                        raise ValueError(f'missing axiom inspection: {n}')
                    axs = {x.strip() for x in hits[0].split(',') if x.strip()} if hits else set()
                    if not axs <= ALLOWED_AXIOMS:
                        raise ValueError(f'unexpected axioms: {n}: {axs}')
                    axioms[n] = sorted(axs)
                premises = [json.loads(line.split('PREMISES: ', 1)[1])
                            for line in body.splitlines() if 'PREMISES: ' in line]
                if len(premises) != 20 or {r['theorem'] for r in premises} != actual:
                    raise ValueError('missing hypothesis inventory')
                row.update(status='passed', axioms=axioms, premises=premises,
                           fingerprints=fingerprints({module:audit})[module])
                report['verified_theorems'] += len(actual)
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired, ValueError) as exc:
                row.update(status='failed', error=str(exc))
        if len(inventory) != 100 or report['verified_theorems'] != 100:
            raise ValueError('not all 100 candidates passed kernel and axiom audits')
        report['status'] = 'passed'
    finally:
        (out/'report.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n',
                                       encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('mathlib', 'aeneas', 'nightly', 'output'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--memory-mib', type=int, default=4096)
    parser.add_argument('--timeout', type=int, default=600)
    main(parser.parse_args())
