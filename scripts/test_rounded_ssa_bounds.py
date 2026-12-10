#!/usr/bin/env python3
"""Check that the numerical bounds audit locks its complete declared scope."""
import json
import re
import unittest
from run_rounded_ssa_bounds import DECODER, DEPENDENCY, LOCK, ROOT, SOURCE, STAGE
from run_wire_refinement import digest


class BoundsScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        expected = set()
        for module, names in STAGE[4].items():
            source = (SOURCE / (module + '.lean')).read_text(encoding='utf-8')
            self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(names))
            expected.update('AxiomADResearch.' + module + '.' + n for n in names)
        self.assertEqual(len(expected), 43)
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']), expected)

    def test_dependency_lock_is_bound(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        previous = json.loads(DEPENDENCY.read_text())['source_sha256']
        for name, value in previous.items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(DEPENDENCY.relative_to(ROOT))], digest(DEPENDENCY.read_bytes()))
        self.assertEqual(sources[str(DECODER.relative_to(ROOT))], digest(DECODER.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_complete_native_targets_have_explicit_registry(self):
        names = {m + '.' + t for m, ts in STAGE[4].items() for t in ts}
        self.assertTrue(set(STAGE[5]) <= names)
        self.assertEqual(len(STAGE[5]), 11)


if __name__ == '__main__':
    unittest.main()
