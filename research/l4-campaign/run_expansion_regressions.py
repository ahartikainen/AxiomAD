"""Run independent exact-word and structural tests against the staged Rust child."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = 'rounded_ssa::seeded::expansion04_tests::'
TESTS = {'count_decode_exact', 'reduction_exact_program', 'reduction_exact_extent_boundary',
         'input_mask_signed_zero_and_dense_seeds', 'input_and_seed_nonfinite_rejection'}
MUTATIONS = {
    'wrong_count_shift': ('52 - exponent', '51 - exponent', 'count_decode_exact'),
    'wrong_variance_denominator': ('Instruction::Div(ss,n+1)', 'Instruction::Div(ss,n)', 'reduction_exact_program'),
    'wrong_export_mask': ('if !active[i] {', 'if active[i] {', 'input_mask_signed_zero_and_dense_seeds'),
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run(rustc: list[str]) -> dict:
    version = subprocess.check_output([*rustc, '--version'], text=True).strip()
    if not version.startswith('rustc 1.100.1 '):
        raise ValueError(f'Unexpected Rust version: {version}')
    baseline = json.loads((HERE / 'source-baseline.json').read_text())
    src = (HERE / 'seeded.rs').read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory(prefix='axiomad-expansion-regressions-') as tmp:
        work = Path(tmp)
        modules = []
        for name, expected in baseline['files'].items():
            data = (ROOT / 'research/runtime/rust/src' / name).read_bytes()
            if digest(data) != expected:
                raise ValueError(f'Native baseline mismatch: {name}')
            (work / name).write_bytes(data)
            modules.append(f'mod {Path(name).stem};')
        for name in ('seed_policy.rs', 'layout_policy.rs', 'expansion04_tests.rs'):
            (work / name).write_bytes((HERE / name).read_bytes())
        with (work / 'rounded_ssa.rs').open('a') as f:
            f.write('\n#[path = "seeded.rs"] pub mod seeded;\n')
        main = work / 'main.rs'
        main.write_text('\n'.join(modules) + '\n' +
            'fn negate_f64(x: f64) -> f64 { f64::from_bits(native_guards::negate_word(x.to_bits())) }\n')

        def compile_variant(text: str):
            (work / 'seeded.rs').write_text(text + '\n#[cfg(test)]\n#[path = "expansion04_tests.rs"]\nmod expansion04_tests;\n')
            binary = work / 'tests'
            subprocess.run([*rustc, '--edition=2021', '--test', '-A', 'dead_code',
                            str(main), '-o', str(binary)], check=True, timeout=180)
            return binary

        binary = compile_variant(src)
        r = subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=180)
        print(r.stdout, end='')
        r.check_returncode()
        found = set(re.findall(r'^test ' + re.escape(PREFIX) + r'(\w+) \.\.\. ok$', r.stdout, re.M))
        m = re.search(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;', r.stdout)
        if found != TESTS or not m or int(m.group(1)) != 37 + len(TESTS):
            raise ValueError('Missing expected native regression results')
        mutations = {}
        for name, (old, new, test) in MUTATIONS.items():
            if src.count(old) != 1:
                raise ValueError(f'Mutation not uniquely anchored: {name}')
            binary = compile_variant(src.replace(old, new, 1))
            r = subprocess.run([str(binary), '--exact', PREFIX + test], text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
            print(name, r.stdout, sep='\n', end='')
            if r.returncode != 101 or f'test {PREFIX}{test} ... FAILED' not in r.stdout or \
                    '0 passed; 1 failed;' not in r.stdout or 'assertion' not in r.stdout:
                raise ValueError(f'Mutation did not trigger the intended assertion: {name}')
            mutations[name] = 'compiled Rust regression rejected'
    return {'status': 'passed', 'certification': 'candidate_only', 'native_refinement': False,
            'whole_library_l4': False, 'rustc': version, 'verified_baseline_files': len(baseline['files']),
            'total_tests': 37 + len(TESTS), 'new_tests': sorted(TESTS), 'mutations': mutations,
            'source_sha256': digest((HERE / 'seeded.rs').read_bytes()),
            'policy_sha256': digest((HERE / 'seed_policy.rs').read_bytes()),
            'layout_sha256': digest((HERE / 'layout_policy.rs').read_bytes()),
            'test_sha256': digest((HERE / 'expansion04_tests.rs').read_bytes())}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rustc', default='rustc')
    p.add_argument('--toolchain')
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    result = run([args.rustc] + (['+' + args.toolchain] if args.toolchain else []))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
