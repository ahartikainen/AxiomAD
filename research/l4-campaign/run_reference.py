"""Fresh Lean reference replay and strict axiom inspection (not native L4)."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def run():
    version = subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip()
    if not version.startswith('Lean (version 4.36.0,'):
        raise ValueError(f'Wrong Lean toolchain: {version}')
    subprocess.run(['lake','build','AxiomAD.HigherOrder'],cwd=ROOT,check=True)
    source = (HERE / 'Contracts.lean').read_text(encoding='utf-8')
    names = json.loads((HERE / 'reference-targets.json').read_text())
    if len(names) != 27 or len(set(names)) != 27:
        raise ValueError('Missing or duplicate reference theorem targets')
    with tempfile.TemporaryDirectory(prefix='axiomad-reference-') as tmp:
        path = Path(tmp) / 'ContractsAudit.lean'
        path.write_text(source + '\n' + '\n'.join('#print axioms '+n for n in names)+'\n',encoding='utf-8')
        proc = subprocess.run(['lake','env','lean','-DwarningAsError=true',str(path)],
                              cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(proc.stdout,end='')
        proc.check_returncode()
    found = {}
    for line in proc.stdout.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        no = re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if m or no:
            name = (m or no).group(1)
            if name in found:
                raise ValueError(f'Duplicate axiom report: {name}')
            found[name] = sorted(a.strip() for a in m.group(2).split(',') if a.strip()) if m else []
    if set(found) != set(names):
        raise ValueError('Missing or unexpected reference theorem audit')
    for name, axioms in found.items():
        if not set(axioms) <= ALLOWED_AXIOMS:
            raise ValueError(f'Unexpected axioms: {name}: {axioms}')
    return {'status':'passed','certification':'reference_only','native_refinement':False,
            'lean_version':version,'theorems':len(found),'axioms':found,
            'source_sha256':hashlib.sha256((HERE/'Contracts.lean').read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    result=run()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as f:
        json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
