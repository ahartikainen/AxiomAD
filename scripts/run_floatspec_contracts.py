#!/usr/bin/env python3
"""Audit the AxiomAD FloatSpec bridge against the pinned, audited external cache.

This never downloads or rebuilds FloatSpec or Mathlib. The external compiled
cache and its build provenance are trusted; matching hashes detect corruption,
not maliciously fabricated build records. AxiomAD modules are built afresh.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from run_mathlib_research import ROOT, ALLOW, load_cases
from run_research_audit import digest, pinned_lean_env, revision, run_dag, run_one


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_cache(source, cache, pin, version, manifest_hash):
    """Require exact patched source and intact recorded compiled artifacts."""
    expected = pin['source_sha256']
    require(version == pin['lean'], 'FloatSpec Lean version mismatch')
    require(manifest_hash == pin['manifest_sha256'], 'Mathlib manifest mismatch')
    report = json.loads((cache / 'verification-report.json').read_text())
    state = json.loads((cache / 'build-state.json').read_text())
    require(report['source_sha256'] == expected, 'FloatSpec source report mismatch')
    require(report['successful'] == report['resolved_modules'] == len(expected)
            and not report['failed_or_blocked'], 'Incomplete FloatSpec build')
    audit = report['audit']
    require(audit['status'] == 'passed' and audit['returncode'] == 0
            and not audit['missing'] and not audit['unexpected']
            and not audit['unexpected_axioms'], 'External FloatSpec audit did not pass')
    rows = audit['modules']
    require(len(rows) == len(expected) and {r['module'] for r in rows} == set(expected)
            and all(set(r['axioms']) <= ALLOW for r in rows), 'FloatSpec audit coverage mismatch')
    require(state['config']['lean'] == version
            and state['config']['mathlib'] == pin['mathlib']
            and state['config']['manifest_sha256'] == manifest_hash
            and '-DwarningAsError=true' in state['config']['options'], 'FloatSpec build configuration mismatch')
    require(set(state['modules']) == set(expected), 'FloatSpec compiled module set mismatch')
    hashes = {}
    for module, source_hash in expected.items():
        relative = Path(*module.split('.'))
        path = source / relative.with_suffix('.lean')
        require(digest(path.read_bytes()) == source_hash, f'Source mismatch: {module}')
        olean = relative.with_suffix('.olean')
        recorded = state['modules'][module]['artifacts']
        actual = {str(f.relative_to(cache)): digest(f.read_bytes())
                  for f in (cache / olean).parent.glob(olean.stem + '.*') if f.is_file()}
        require(str(olean) in recorded and actual == recorded, f'Artifact mismatch: {module}')
        require(not hashes.keys() & recorded.keys(), 'Duplicate artifact path')
        hashes.update(recorded)
    compiled = {str(p.relative_to(cache)) for p in cache.rglob('*.olean')
                if 'kernel-audit' not in p.relative_to(cache).parts}
    require(compiled == {h for h in hashes if h.endswith('.olean')}, 'Unexpected compiled module')
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('mathlib', 'source', 'build', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=900)
    args = parser.parse_args()
    require(args.timeout > 0, 'Positive timeout required')
    mathlib, source, cache, output = (getattr(args, n).resolve()
                                      for n in ('mathlib', 'source', 'build', 'output'))
    output.mkdir(parents=True, exist_ok=True)
    directory = ROOT / 'research/verification'
    pin = json.loads((directory / 'floatspec-round44-pin.json').read_text())
    version = subprocess.check_output(['lean', '--version'], env=pinned_lean_env(), text=True).strip()
    require(revision(mathlib) == pin['mathlib'], 'Mathlib revision mismatch')
    manifest_bytes = (mathlib / 'lake-manifest.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    hashes = validate_cache(source, cache, pin, version, digest(manifest_bytes))
    libs = [mathlib / '.lake/build/lib/lean']
    require(libs[0].is_dir(), 'Missing Mathlib build cache')
    for package in manifest['packages']:
        path = mathlib / manifest['packagesDir'] / package['name']
        require(revision(path) == package['rev'], f"Mathlib dependency mismatch: {package['name']}")
        lib = path / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    research = ROOT / 'research/mathlib'
    cases = [c for c in load_cases(research) if c['id'] in {
        'round17-binary64-certificate', 'round45-integer-discrete-contracts',
        'round45-typed-arena-contracts', 'round46-certified-jet-arithmetic',
        'round46-float-format-certificate', 'round54-logit-range-contracts',
        'round13-stable-bounded-transform', 'round48-bulk-vector-contracts',
        'round49-bulk-glm-contracts', 'round51-bulk-optimization-contracts',
        'round52-logit-polynomial-contracts'}]
    require(len(cases) == 11, 'Required research cases missing')
    snapshots = {c['file']: (research / c['file']).read_bytes() for c in cases}
    for manifest_name in ('floatspec-contracts.json', 'floatspec-execution-contracts.json',
                          'floatspec-horner-contracts.json', 'floatspec-range-precision.json',
                          'floatspec-compact-precision.json', 'floatspec-packet-budget.json',
                          'floatspec-logit-packet.json'):
        bridge = json.loads((directory / manifest_name).read_text())
        cases.append(bridge)
        snapshots[bridge['file']] = (directory / bridge['file']).read_bytes()
    auditor = (ROOT / 'scripts/ResearchAudit.lean').read_bytes()
    print(f'Validated {len(pin["source_sha256"])} FloatSpec modules and {len(hashes)} artifacts', flush=True)
    with tempfile.TemporaryDirectory(prefix='axiomad-floatspec-contracts-') as tmp:
        build = Path(tmp)
        env = pinned_lean_env(LEAN_PATH=os.pathsep.join(map(str, [build, cache, *libs])))
        env.pop('LEAN_SRC_PATH', None)
        (build / 'ResearchAudit.lean').write_bytes(auditor)
        subprocess.run(['lean', '-j1', '-DwarningAsError=true', f'--root={build}', '-o',
                        str(build / 'ResearchAudit.olean'), str(build / 'ResearchAudit.lean')],
                       cwd=build, env=env, check=True, timeout=args.timeout)
        results = run_dag(cases, lambda c, _: run_one(c, snapshots, build, env, output, args.timeout), 1)
    report = dict(lean_version=version, mathlib_revision=pin['mathlib'],
                  mathlib_manifest_sha256=digest(manifest_bytes),
                  external_source_sha256=pin['source_sha256'], external_artifact_sha256=hashes,
                  auditor_sha256=digest(auditor), allowed_axioms=sorted(ALLOW), cases=results,
                  passed=all(r['status'] == 'passed' for r in results))
    (output / 'verification-report.json').write_text(json.dumps(report, indent=2)+'\n')
    return int(not report['passed'])


if __name__ == '__main__':
    raise SystemExit(main())
