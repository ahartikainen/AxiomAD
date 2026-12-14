"""Regression and compiled mutation checks for staged matrix-grid and key-array adapters."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from run_workspace_native import digest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = 'rounded_ssa::seeded::structured_closure04::tests::'
TESTS = {'finite_key_exact','key_array_rejection_and_order','matrix_grid_plan_equivalence',
         'extrema_grid_ad_equivalence','matrix_grid_seeded_ad_equivalence'}
MUTATIONS = {
    'negative_zero_not_normalized': ('word == SIGN', 'word == 0', 'finite_key_exact'),
    'accept_nonfinite_direction': ('x.direction / 4_503_599_627_370_496 % 2048 == 2047',
                                   'x.direction / 4_503_599_627_370_496 % 2048 == 2046', 'key_array_rejection_and_order'),
    'wrong_contraction_operand': ('right: left + k * cols + col', 'right: left + col * cols + k', 'matrix_grid_plan_equivalence'),
}
FILES = ('seeded.rs','seed_policy.rs','layout_policy.rs','structured_next.rs',
         'structured_workspace.rs','structured_next_tests.rs','structured_selection.rs',
         'structured_closure02.rs','structured_closure02_tests.rs',
         'structured_matrix_grid.rs','structured_closure04.rs','structured_closure04_tests.rs')



def run(rustc):
    version = subprocess.check_output([*rustc,'--version'],text=True).strip()
    if not version.startswith('rustc 1.100.1 '):
        raise ValueError(f'wrong Rust version: {version}')
    baseline = json.loads((HERE/'source-baseline.json').read_text())['files']
    data = {n: (HERE/n).read_bytes() for n in FILES}
    source = data['structured_matrix_grid.rs'].decode('utf-8')
    with tempfile.TemporaryDirectory(prefix='axiomad-structured-next-') as tmp:
        work = Path(tmp)
        modules = []
        for name,expected in baseline.items():
            raw = (ROOT/'research/runtime/rust/src'/name).read_bytes()
            if digest(raw) != expected:
                raise ValueError(f'changed native source: {name}')
            (work/name).write_bytes(raw)
            modules.append(f'mod {Path(name).stem};')
        for name,raw in data.items():
            (work/name).write_bytes(raw)
        for file,child in [('rounded_ssa.rs','seeded'),('seeded.rs','structured_next'),('seeded.rs','structured_closure02'),('seeded.rs','structured_closure04')]:
            with (work/file).open('a') as f:
                f.write(f'\n#[path = "{child}.rs"] pub mod {child};\n')
        (work/'main.rs').write_text('\n'.join(modules)+'\nfn negate_f64(x: f64) -> f64 { f64::from_bits(native_guards::negate_word(x.to_bits())) }\n')
        binary = work/'tests'

        def compile_variant(text):
            (work/'structured_matrix_grid.rs').write_text(text,encoding='utf-8')
            subprocess.run([*rustc,'--edition=2021','--test','-A','dead_code',str(work/'main.rs'),
                            '-o',str(binary)],check=True,timeout=180)

        compile_variant(source)
        r = subprocess.run([str(binary)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        print(r.stdout,end='')
        r.check_returncode()
        found = set(re.findall(r'^test '+re.escape(PREFIX)+r'(\w+) \.\.\. ok$',r.stdout,re.M))
        m = re.search(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;',r.stdout)
        if found != TESTS or not m or int(m.group(1)) != 49+len(TESTS):
            raise ValueError('unexpected regression inventory')
        mutations = {}
        for name,(old,new,test) in MUTATIONS.items():
            if source.count(old) != 1:
                raise ValueError(f'nonunique mutation: {name}')
            compile_variant(source.replace(old,new,1))
            r = subprocess.run([str(binary),'--exact',PREFIX+test],text=True,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,timeout=180)
            print(name,r.stdout,sep='\n',end='')
            if r.returncode != 101 or f'test {PREFIX}{test} ... FAILED' not in r.stdout or \
                    '0 passed; 1 failed;' not in r.stdout or 'assertion' not in r.stdout:
                raise ValueError(f'mutation not rejected by intended assertion: {name}')
            mutations[name] = 'compiled Rust regression rejected'
    return {'status':'passed','certification':'candidate_only','native_refinement':False,
            'whole_library_l4':False,'rustc':version,'verified_baseline_files':len(baseline),
            'total_tests':49+len(TESTS),'new_tests':sorted(TESTS),'mutations':mutations,
            'source_sha256':digest(data['structured_matrix_grid.rs']),
            'adapter_sha256':digest(data['structured_closure04.rs']),
            'test_sha256':digest(data['structured_closure04_tests.rs']),
            'seeded_sha256':digest(data['seeded.rs']),
            'policy_sha256':digest(data['seed_policy.rs']),
            'layout_sha256':digest(data['layout_policy.rs'])}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rustc',default='rustc')
    p.add_argument('--toolchain')
    p.add_argument('--output',type=Path,required=True)
    args = p.parse_args()
    result = run([args.rustc]+(['+'+args.toolchain] if args.toolchain else []))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result,out,indent=2,sort_keys=True)
        out.write('\n')
