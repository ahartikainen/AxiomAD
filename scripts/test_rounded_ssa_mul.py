#!/usr/bin/env python3
"""Round 145 theorem inventory, inherited locks and hull extraction integrity."""
import json
import re
import unittest
from unittest.mock import patch

from run_exact_matvec_composition import split_blocks
from run_rounded_ssa_mul import (
    ADD_SUB_LOCK, EXTRA, LOCK, MODULE, PUBLIC, ROOT, SOURCE, TARGETS,
    hull_projection,
)
from run_wire_refinement import digest


class RoundedMulScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        source = (SOURCE / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(TARGETS))
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']),
                         {'AxiomADResearch.' + MODULE + '.' + n for n in TARGETS})
        self.assertEqual(len(TARGETS), 8)
        self.assertEqual(set(PUBLIC), {'mul_endpoint', 'mul_numerical'})

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(ADD_SUB_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(ADD_SUB_LOCK.relative_to(ROOT))], digest(ADD_SUB_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_projection_preserves_three_exact_bodies(self):
        # Isolate the selection step. The earlier combined_projection gate
        # independently checks the complete fresh native extraction in CI.
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        expected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in EXTRA}
        with patch('run_rounded_ssa_mul.combined_projection', return_value='\nend native_guards') as verify:
            actual = hull_projection('original', text)
            verify.assert_called_once_with('original', text)
        self.assertEqual(len(expected), 3)
        self.assertEqual(split_blocks(actual)[1], expected)

    def test_missing_and_overlapping_hull_blocks_reject(self):
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        corner = next(v for k, v in blocks.items() if '::binary_hull]' in k)
        with patch('run_rounded_ssa_mul.combined_projection', return_value='\nend native_guards'):
            with self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                hull_projection('original', text.replace(corner, '', 1))
        with patch('run_rounded_ssa_mul.combined_projection', return_value=text):
            with self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                hull_projection('original', text)


if __name__ == '__main__':
    unittest.main()
