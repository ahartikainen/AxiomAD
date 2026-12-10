#!/usr/bin/env python3
"""Round 147 theorem inventory, inherited locks and FMA/sqrt projection integrity."""
import json
import re
import unittest
from unittest.mock import patch

from run_exact_matvec_composition import split_blocks
from run_rounded_ssa_fma_sqrt import (
    EXTRA, LOCK, MODULE, DIV_LOCK, PUBLIC, ROOT, SOURCE, TARGETS,
    fma_sqrt_projection,
)
from run_wire_refinement import digest


class RoundedFmaSqrtScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        source = (SOURCE / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(TARGETS))
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']),
                         {'AxiomADResearch.' + MODULE + '.' + n for n in TARGETS})
        self.assertEqual(len(TARGETS), 11)
        self.assertEqual(set(PUBLIC), {'fma_endpoint', 'fma_hull_corners', 'fma_numerical', 'sqrt_endpoint', 'sqrt_numerical'})

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(DIV_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(DIV_LOCK.relative_to(ROOT))], digest(DIV_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def test_projection_preserves_three_exact_bodies(self):
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        expected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in EXTRA}
        with patch('run_rounded_ssa_fma_sqrt.div_projection', return_value='\nend native_guards') as division, \
             patch('run_rounded_ssa_fma_sqrt.hull_projection', return_value='\nend native_guards') as hull, \
             patch('run_rounded_ssa_fma_sqrt.combined_projection', return_value='\nend native_guards') as prior:
            actual = fma_sqrt_projection('original', text)
            division.assert_called_once_with('original', text)
            hull.assert_called_once_with('original', text)
            prior.assert_called_once_with('original', text)
        self.assertEqual(len(expected), 3)
        self.assertEqual(split_blocks(actual)[1], expected)

    def test_missing_and_overlapping_fma_sqrt_blocks_reject(self):
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        _, blocks = split_blocks(text)
        with patch('run_rounded_ssa_fma_sqrt.div_projection', return_value='\nend native_guards'), \
             patch('run_rounded_ssa_fma_sqrt.hull_projection', return_value='\nend native_guards'), \
             patch('run_rounded_ssa_fma_sqrt.combined_projection', return_value='\nend native_guards'):
            for k, v in blocks.items():
                if k.split(']', 1)[0][5:] in EXTRA:
                    with self.subTest(declaration=k), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                        fma_sqrt_projection('original', text.replace(v, '', 1))
        for name in ('div_projection', 'hull_projection', 'combined_projection'):
            with patch('run_rounded_ssa_fma_sqrt.div_projection', return_value='\nend native_guards'), \
             patch('run_rounded_ssa_fma_sqrt.hull_projection', return_value='\nend native_guards'), \
                 patch('run_rounded_ssa_fma_sqrt.combined_projection', return_value='\nend native_guards'), \
                 patch('run_rounded_ssa_fma_sqrt.' + name, return_value=text):
                with self.subTest(projection=name), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                    fma_sqrt_projection('original', text)


if __name__ == '__main__':
    unittest.main()
