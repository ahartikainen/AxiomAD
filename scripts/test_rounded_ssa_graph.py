#!/usr/bin/env python3
"""Round 149 theorem inventory, lock, and exact graph projection checks."""
import json
import re
import unittest
from unittest.mock import patch

from run_exact_matvec_composition import split_blocks
from run_rounded_ssa_graph import (
    EXTRA, LOCAL_LOCK, LOCK, PUBLIC, ROOT, SOURCE, TARGETS, graph_projection,
)
from run_wire_refinement import digest


class RoundedGraphScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        expected = set()
        for module, targets in TARGETS.items():
            source = (SOURCE / (module + '.lean')).read_text(encoding='utf-8')
            self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(targets))
            expected.update('AxiomADResearch.' + module + '.' + n for n in targets)
        self.assertEqual(len(expected), 24)
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']), expected)
        self.assertIn('NativeRoundedForward.public_forward', PUBLIC)
        self.assertIn('NativeRoundedReverse.public_ad', PUBLIC)

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(LOCAL_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(LOCAL_LOCK.relative_to(ROOT))], digest(LOCAL_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def projection_source(self):
        verify = ROOT / 'research/verification'
        header, blocks = split_blocks((verify / 'rounded-ssa/RoundedSsa.lean').read_text())
        # The two structural declarations are already reviewed in earlier
        # exact-SSA snapshots; the graph projection must preserve them too.
        for file in ('exact-matvec/ExactMatvec.lean', 'exact-ssa/ExactSsa.lean'):
            _, old = split_blocks((verify / file).read_text())
            blocks.update({k: v for k, v in old.items() if k in EXTRA})
        return header + '\n' + '\n\n'.join(blocks.values()) + '\n\nend native_guards\n'

    def test_projection_preserves_exact_bodies(self):
        text = self.projection_source()
        _, blocks = split_blocks(text)
        expected = {k: v for k, v in blocks.items() if k in EXTRA}
        with patch('run_rounded_ssa_graph.local_projection', return_value='\nend native_guards') as gate:
            actual = graph_projection('original', text)
            gate.assert_called_once_with('original', text)
        self.assertEqual(len(expected), 19)
        self.assertEqual(split_blocks(actual)[1], expected)

    def test_missing_and_overlapping_blocks_reject(self):
        text = self.projection_source()
        _, blocks = split_blocks(text)
        with patch('run_rounded_ssa_graph.local_projection', return_value='\nend native_guards'):
            for k, v in blocks.items():
                if k in EXTRA:
                    with self.subTest(declaration=k), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                        graph_projection('original', text.replace(v, '', 1))
        with patch('run_rounded_ssa_graph.local_projection', return_value=text):
            with self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                graph_projection('original', text)


if __name__ == '__main__':
    unittest.main()
