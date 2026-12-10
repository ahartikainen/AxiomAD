#!/usr/bin/env python3
"""Fresh native extraction + combined-layout rounded interval add/sub audit.

The existing endpoint audit uses a deliberately small Aeneas import. To compose
it with the full wide kernel we keep every extracted declaration body unchanged,
reuse the full NativeGuards definitions, and normalize typeclass/direct bind
forms in the endpoint proof scripts. Existing locks and sources are immutable.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from run_exact_matvec_composition import RUST, VERIFY, split_blocks, stage_contracts
from run_exact_matvec_pullback import audit_targets, check_lock
from run_exact_ssa_extended import MODULES
from run_research_audit import MATHLIB_REV, revision
from run_rounded_ssa import INTERVAL, MATRIX, WIDE_LOCK, merge_sources, snapshots
from run_rounded_ssa_bounds import DECODER, LOCK as BOUNDS_LOCK, SOURCE as BOUNDS_SOURCE
from run_rounded_ssa_endpoints import SOURCE as ENDPOINT_SOURCE, project, STAGE as ENDPOINT_STAGE
from run_wire_refinement import ROOT, LEAN_PIN, AENEAS_PIN, CHARON_PIN, NIGHTLY_PIN, audit_log, digest

SOURCE = VERIFY / 'rounded-ssa-add-sub'
LOCK = SOURCE / 'contracts.lock.json'
MODULE = 'NativeRoundedAddSub'
TARGETS = ('lattice_eq', 'parts_real', 'packed_rank', 'magnitude_nearest',
           'signed_sum_real', 'wide_add_neighbors', 'add_endpoint', 'sub_endpoint',
           'bounds_input_finite', 'add_numerical', 'sub_numerical')
PUBLIC = ('add_endpoint', 'sub_endpoint', 'add_numerical', 'sub_numerical')
STAGE = ('rounded_ssa_add_sub', SOURCE.name, None, 'rounded_ssa', {MODULE: TARGETS},
         tuple(MODULE + '.' + n for n in PUBLIC))
PROJECTION = 'RoundedEndpointExtraction'
EXTRA = {f'native_guards::rounded_ssa::{{native_guards::rounded_ssa::BoundedWord}}::{n}'
         for n in ('add', 'sub')}
DEPENDENCIES = [
    *(VERIFY / (n + '.lean') for n in ('NativeBinary64Scale', 'NativeBinary64Cells',
        'NativeBinary64Arithmetic', 'NativeNegateWord', 'NativeBinary64Dispatch')),
    DECODER, VERIFY / 'NativeBinary64Rounding.lean',
    VERIFY / 'rounded-arithmetic/RoundedArithmetic.lean',
    VERIFY / 'rounded-arithmetic/NativeRoundedArithmeticProof.lean',
    VERIFY / 'wide-rounded-arithmetic/WideRoundedArithmetic.lean',
    VERIFY / 'wide-rounded-arithmetic/NativeWideRoundedProof.lean',
    ENDPOINT_SOURCE / 'RoundedWordOrder.lean',
    ENDPOINT_SOURCE / 'NativeRoundedEndpointProof.lean',
    BOUNDS_SOURCE / 'NativeRoundedBoundsProof.lean',
    BOUNDS_SOURCE / 'RoundedEndpointValues.lean',
    BOUNDS_SOURCE / 'NativeRoundedNumericalBounds.lean',
]


def combined_projection(original: str, combined: str) -> str:
    # Check every prior generated block, not just the two new calls.
    snapshots(original, combined, True)
    minimal = project(combined)
    if minimal != (ENDPOINT_SOURCE / (ENDPOINT_STAGE[2] + '.lean')).read_text(encoding='utf-8'):
        raise ValueError('existing endpoint extraction changed')
    header, blocks = split_blocks(minimal)
    _, full = split_blocks(combined)
    selected = {k: v for k, v in blocks.items() if 'rounded_ssa::' in k}
    extra = {k: v for k, v in full.items() if k.split(']', 1)[0][5:] in EXTRA}
    if len(selected) != 13 or len(extra) != len(EXTRA):
        raise ValueError('incomplete combined endpoint projection')
    # finite_word and negate_word already come from NativeGuards.
    selected.update(extra)
    header = header.replace('public import Aeneas.Std.Scalar', 'public import WideRoundedArithmetic')
    return header + '\n' + '\n\n'.join(selected.values()) + '\n\nend native_guards\n'


def combined_proof(path: Path) -> str:
    text = path.read_text(encoding='utf-8')
    if path.name in ('NativeRoundedEndpointProof.lean', 'NativeRoundedBoundsProof.lean'):
        # Only tactic normalization, never theorem statements/definitions.
        text = text.replace('bind_tc_ok', 'bind_tc_eq, bind_ok, bind_tc_ok')
        if path.name == 'NativeRoundedEndpointProof.lean':
            text = text.replace('set_option autoImplicit false',
                'set_option autoImplicit false\nset_option linter.unusedSimpArgs false', 1)
    return text


def contracts(modules):
    observed = merge_sources(stage_contracts(modules, STAGE, BOUNDS_LOCK), WIDE_LOCK)
    for path in (*DEPENDENCIES, Path(__file__).resolve(), ROOT / 'scripts/ResearchAudit.lean',
                 ROOT / 'scripts/NativeIntegrity.lean'):
        observed['source_sha256'][str(path.relative_to(ROOT))] = digest(path.read_bytes())
    return observed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('output', 'aeneas', 'mathlib', 'nightly'):
        p.add_argument('--' + name, type=Path, required=True)
    p.add_argument('--aeneas-lean-lib', type=Path)
    p.add_argument('--timeout', type=int, default=600)
    p.add_argument('--memory-mib', type=int, default=8192)
    p.add_argument('--bootstrap-lock', action='store_true')
    args = p.parse_args()
    if min(args.timeout, args.memory_mib) <= 0:
        p.error('timeout and memory must be positive')
    if args.bootstrap_lock and LOCK.exists():
        p.error('refusing to overwrite an existing lock')
    out, aeneas, mathlib, nightly = (getattr(args, name).resolve() for name in
                                      ('output', 'aeneas', 'mathlib', 'nightly'))
    alib = (args.aeneas_lean_lib or aeneas / 'backends/lean/.lake/build/lib/lean').resolve()
    if not (alib / 'Aeneas.olean').is_file():
        raise ValueError('compiled Aeneas library unavailable')
    if revision(mathlib) != MATHLIB_REV:
        raise ValueError('unexpected Mathlib revision')
    manifest = json.loads((mathlib / 'lake-manifest.json').read_text(encoding='utf-8'))
    build = out / 'build'
    out.mkdir(parents=True, exist_ok=False)
    build.mkdir()
    libs = [build, alib, mathlib / '.lake/build/lib/lean']
    for package in manifest['packages']:
        path = mathlib / manifest['packagesDir'] / package['name']
        if revision(path) != package['rev']:
            raise ValueError('unexpected Mathlib package revision: ' + package['name'])
        lib = path / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), CARGO_NET_OFFLINE='true')
    renv = dict(env, PATH=str(nightly / 'bin') + os.pathsep + env['PATH'],
                LD_LIBRARY_PATH=os.pathsep.join(filter(None, (str(nightly / 'lib'), env.get('LD_LIBRARY_PATH')))),
                CHARON_TOOLCHAIN_IS_IN_PATH='1')
    report = {'status': 'incomplete', 'scope': 'native rounded interval add/sub successful enclosures',
              'whole_group_l4_promotions': 0, 'scoped_l4_promotions': 0, 'modules': {},
              'versions': {'mathlib': MATHLIB_REV}, 'compiled_dependencies': []}

    def run(command, label, cwd=build, run_env=env):
        print(label, flush=True)
        log = out / (label + '.log')
        with log.open('w', encoding='utf-8') as fp:
            proc = subprocess.run(list(map(str, command)), cwd=cwd, env=run_env,
                                  stdout=fp, stderr=subprocess.STDOUT, timeout=args.timeout)
        if proc.returncode:
            raise ValueError(f'command failed: {label}; see {log}')
        return log.read_text(encoding='utf-8')

    def extract(cwd, label):
        run([aeneas / 'charon', 'rustc', '--preset', 'aeneas', '--dest', cwd,
             '--error-on-warnings', '--', '--crate-type=lib', '--edition=2021', 'native_guards.rs'],
            label + '-charon', cwd, renv)
        run([aeneas / 'aeneas', '-backend', 'lean', '-abort-on-error', '-warnings-as-errors',
             '-dest', cwd, cwd / 'native_guards.llbc'], label + '-aeneas', cwd)
        return (cwd / 'NativeGuards.lean').read_text(encoding='utf-8')

    def compile_lean(name):
        return run(['lean', '-j1', f'-M{args.memory_mib}', '-DwarningAsError=true',
                    f'--root={build}', '-o', name + '.olean', name + '.lean'], name)

    def audit_module(name, targets):
        path = build / (name + '.lean')
        source = 'import ResearchAudit\nimport NativeIntegrity\n' + path.read_text(encoding='utf-8')
        source += '\n#auditResearch [' + ', '.join(targets) + ']\n'
        source += ''.join('#print axioms ' + n + '\n' for n in targets)
        source += '#auditNativeContracts\n'
        path.write_text(source, encoding='utf-8')
        text = compile_lean(name)
        report['modules'][name] = audit_log(text, targets, name)
        return text

    try:
        for command, label, pin, e in (
            (['lean', '--version'], 'lean-version', LEAN_PIN, env),
            ([aeneas / 'aeneas', '-version'], 'aeneas-version', AENEAS_PIN, env),
            ([aeneas / 'charon', 'version'], 'charon-version', CHARON_PIN, renv),
            ([nightly / 'bin/rustc', '--version'], 'rustc-version', NIGHTLY_PIN, renv),
        ):
            version = run(command, label, run_env=e).strip()
            if pin not in version:
                raise ValueError(f'unexpected {label}: {version}')
            report['versions'][label] = version
        original_dir = out / 'original'
        original_dir.mkdir()
        shutil.copyfile(RUST / 'native_guards.rs', original_dir / 'native_guards.rs')
        original = extract(original_dir, 'guard')
        extension = out / 'combined'
        extension.mkdir()
        native = (*MODULES, MATRIX[3], 'wide_rounded_arithmetic', INTERVAL[3])
        lib = (RUST / 'lib.rs').read_text(encoding='utf-8')
        for name in native:
            if lib.count(f'pub mod {name};') != 1:
                raise ValueError('missing public module: ' + name)
            shutil.copyfile(RUST / (name + '.rs'), extension / (name + '.rs'))
        (extension / 'native_guards.rs').write_text(
            (RUST / 'native_guards.rs').read_text(encoding='utf-8') + '\nextern crate self as native_guards;\n' +
            ''.join(f'pub mod {n};\n' for n in native), encoding='utf-8')
        combined = extract(extension, 'combined')
        projection = combined_projection(original, combined)
        report['extraction'] = {'reviewed_blocks_unchanged': len(split_blocks(combined)[1]),
                                'projected_blocks': len(split_blocks(projection)[1]),
                                'projection_sha256': digest(projection.encode())}
        (build / 'NativeGuards.lean').write_text(original, encoding='utf-8')
        compile_lean('NativeGuards')
        report['compiled_dependencies'].append('NativeGuards')
        for path in DEPENDENCIES:
            if path.stem == 'RoundedWordOrder':
                (build / (PROJECTION + '.lean')).write_text(projection, encoding='utf-8')
                compile_lean(PROJECTION)
                report['compiled_dependencies'].append(PROJECTION)
            (build / path.name).write_text(combined_proof(path), encoding='utf-8')
            compile_lean(path.stem)
            report['compiled_dependencies'].append(path.stem)
        for name in ('ResearchAudit', 'NativeIntegrity'):
            shutil.copyfile(ROOT / 'scripts' / (name + '.lean'), build / (name + '.lean'))
            compile_lean(name)
        audit_targets(build, audit_module, SOURCE, STAGE[4], ['AxiomADResearch.' + n for n in STAGE[5]])
        observed = contracts(report['modules'])
        check_lock(LOCK, observed, args.bootstrap_lock)
        report['contract_fingerprints'] = observed
        report['target_theorems'] = len(TARGETS)
        report['status'] = 'passed'
        print('PASS: native rounded interval addition and subtraction', flush=True)
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
