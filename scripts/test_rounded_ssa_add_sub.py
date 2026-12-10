#!/usr/bin/env python3
"""Round 144 contract inventory, prior lock preservation and source binding."""
import json
import re
import unittest
from run_rounded_ssa_add_sub import (
    BOUNDS_LOCK, WIDE_LOCK, LOCK, MODULE, PUBLIC, ROOT, SOURCE, TARGETS,
    combined_proof, DEPENDENCIES,
)
from run_wire_refinement import digest


class RoundedAddSubScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        source = (SOURCE / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(TARGETS))
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']),
                         {'AxiomADResearch.' + MODULE + '.' + n for n in TARGETS})
        self.assertEqual(len(TARGETS), 11)
        self.assertEqual(set(PUBLIC), {'add_endpoint', 'sub_endpoint', 'add_numerical', 'sub_numerical'})

    def test_source_and_dependency_locks(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for lock in (BOUNDS_LOCK, WIDE_LOCK):
            previous = json.loads(lock.read_text())['source_sha256']
            for name, value in previous.items():
                self.assertEqual(sources[name], value, name)
            self.assertEqual(sources[str(lock.relative_to(ROOT))], digest(lock.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_overlay_only_changes_proof_tactics(self):
        for path in DEPENDENCIES:
            text = path.read_text(encoding='utf-8')
            converted = combined_proof(path)
            if path.name in ('NativeRoundedEndpointProof.lean', 'NativeRoundedBoundsProof.lean'):
                self.assertNotEqual(converted, text)
                restored = converted.replace('bind_tc_eq, bind_ok, bind_tc_ok', 'bind_tc_ok')
                if path.name == 'NativeRoundedEndpointProof.lean':
                    restored = restored.replace('\nset_option linter.unusedSimpArgs false', '', 1)
                self.assertEqual(restored, text)
            else:
                self.assertEqual(converted, text)


if __name__ == '__main__':
    unittest.main()
