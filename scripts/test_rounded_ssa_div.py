#!/usr/bin/env python3
"""Round 146 theorem inventory, inherited locks and division projection integrity."""
import json
import re
import unittest
from unittest.mock import patch

from run_exact_matvec_composition import split_blocks
from run_rounded_ssa_div import (
    EXTRA, LOCK, MODULE, MUL_LOCK, PUBLIC, ROOT, SOURCE, TARGETS,
    div_projection,
)
from run_wire_refinement import digest


class RoundedDivScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        source = (SOURCE / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(TARGETS))
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']),
                         {'AxiomADResearch.' + MODULE + '.' + n for n in TARGETS})
        self.assertEqual(len(TARGETS), 9)
        self.assertEqual(set(PUBLIC), {'div_endpoint', 'div_numerical', 'reciprocal_numerical'})

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(MUL_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(MUL_LOCK.relative_to(ROOT))], digest(MUL_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_projection_preserves_three_exact_bodies(self):
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        expected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in EXTRA}
        with patch('run_rounded_ssa_div.hull_projection', return_value='\nend native_guards') as hull, \
             patch('run_rounded_ssa_div.combined_projection', return_value='\nend native_guards') as prior:
            actual = div_projection('original', text)
            hull.assert_called_once_with('original', text)
            prior.assert_called_once_with('original', text)
        self.assertEqual(len(expected), 3)
        self.assertEqual(split_blocks(actual)[1], expected)

    def test_missing_and_overlapping_division_blocks_reject(self):
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        with patch('run_rounded_ssa_div.hull_projection', return_value='\nend native_guards'), \
             patch('run_rounded_ssa_div.combined_projection', return_value='\nend native_guards'):
            for k, v in blocks.items():
                if k.split(']', 1)[0][5:] in EXTRA:
                    with self.subTest(declaration=k), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                        div_projection('original', text.replace(v, '', 1))
        for name in ('hull_projection', 'combined_projection'):
            with patch('run_rounded_ssa_div.hull_projection', return_value='\nend native_guards'), \
                 patch('run_rounded_ssa_div.combined_projection', return_value='\nend native_guards'), \
                 patch('run_rounded_ssa_div.' + name, return_value=text):
                with self.subTest(projection=name), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                    div_projection('original', text)


if __name__ == '__main__':
    unittest.main()
