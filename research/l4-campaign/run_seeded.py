"""Compile the staged child using byte-verified, unmodified native dependencies."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(rustc: list[str]) -> dict:
    version = subprocess.check_output([*rustc, "--version"], text=True).strip()
    if not version.startswith("rustc 1.100.1 "):
        raise ValueError(f"Expected pinned Rust 1.100.1, got {version}")
    baseline = json.loads((HERE / 'source-baseline.json').read_text())
    with tempfile.TemporaryDirectory(prefix='axiomad-seeded-') as tmp:
        work = Path(tmp)
        modules = []
        for name, digest in baseline['files'].items():
            source = ROOT / 'research/runtime/rust/src' / name
            data = source.read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f'Native baseline mismatch: {source}')
            # Original source stays intact on disk; only the temporary test
            # translation unit gets a child with private access to its helpers.
            (work / name).write_bytes(data)
            modules.append(f'mod {Path(name).stem};')
        for name in ('seeded.rs', 'seed_policy.rs', 'layout_policy.rs'):
            shutil.copyfile(HERE / name, work / name)
        with (work / 'rounded_ssa.rs').open('a') as f:
            f.write('\n#[path = "seeded.rs"] pub mod seeded;\n')
        (work / 'main.rs').write_text('\n'.join(modules) + '\n' +
            'fn negate_f64(x: f64) -> f64 { f64::from_bits(native_guards::negate_word(x.to_bits())) }\n')
        binary = work / 'tests'
        subprocess.run([*rustc, '--edition=2021', '--test', '-A', 'dead_code',
                        str(work / 'main.rs'), '-o', str(binary)], check=True)
        results = subprocess.check_output([str(binary)], text=True)
        print(results, end='')
        expected = {'seed_compatibility','seed_multiple_and_directional','seed_inactive_and_direct_input',
                    'seed_rejections','seed_matvec_weighted_gradient_hvp','seed_matvec_layout',
                    'reduction_product_and_cumsum','reduction_mean_sd','reduction_counts_and_layout',
                    'policy_boundaries','matmul_layout','matmul_variable_weighted_gradient_hvp','dot_and_sum','checked_layout_boundaries','checked_matmul_exact_plan'}
        staged = set(re.findall(r'^test rounded_ssa::seeded::tests::(\w+) \.\.\. ok$', results, re.M))
        m = re.search(r'test result: ok\. (\d+) passed; 0 failed; 0 ignored;', results)
        if not m or staged != expected or int(m.group(1)) < len(staged):
            raise ValueError('Missing expected staged native regression results')
        return {'status':'passed','certification':'candidate_only','native_refinement':False,
                'rustc':version,'verified_baseline_files':len(baseline['files']),
                'source_commit':baseline['commit'],'staged_tests':len(staged),
                'total_tests':int(m.group(1)),'tests':sorted(staged),
                'source_sha256':hashlib.sha256((HERE/'seeded.rs').read_bytes()).hexdigest(),
                'policy_sha256':hashlib.sha256((HERE/'seed_policy.rs').read_bytes()).hexdigest(),
                'layout_sha256':hashlib.sha256((HERE/'layout_policy.rs').read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--toolchain', default=None, help='Rustup toolchain selector')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run([args.rustc] + (['+' + args.toolchain] if args.toolchain else []))
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        with args.output.open('x') as f:
            json.dump(result,f,indent=2,sort_keys=True); f.write('\n')
