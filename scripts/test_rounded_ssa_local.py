#!/usr/bin/env python3
"""Round 148 local jet theorem inventory, lock and exact projection checks."""
import json
import re
import unittest
from contextlib import ExitStack
from unittest.mock import patch

from run_exact_matvec_composition import split_blocks
from run_rounded_ssa_local import (
    EXTRA, FMA_LOCK, LOCK, MODULE, PUBLIC, ROOT, SOURCE, TARGETS,
    local_projection,
)
from run_wire_refinement import digest


class RoundedLocalScope(unittest.TestCase):
    def test_exact_theorem_inventory(self):
        source = (SOURCE / (MODULE + '.lean')).read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'(?m)^theorem (\w+)', source)), set(TARGETS))
        self.assertEqual(set(json.loads(LOCK.read_text())['contracts']),
                         {'AxiomADResearch.' + MODULE + '.' + n for n in TARGETS})
        self.assertEqual(len(TARGETS), 20)
        self.assertIn('local_numerical', PUBLIC)
        self.assertIn('get_matches', PUBLIC)

    def test_source_and_dependency_lock(self):
        sources = json.loads(LOCK.read_text())['source_sha256']
        for name, value in json.loads(FMA_LOCK.read_text())['source_sha256'].items():
            self.assertEqual(sources[name], value, name)
        self.assertEqual(sources[str(FMA_LOCK.relative_to(ROOT))], digest(FMA_LOCK.read_bytes()))
        for name, value in sources.items():
            self.assertEqual(digest((ROOT / name).read_bytes()), value, name)

    def projection_source(self):
        # Combine the two existing exact snapshots; no hand-reconstructed
        # instruction or dispatcher definitions are allowed in the projection.
        text = (ROOT / 'research/verification/rounded-ssa/RoundedSsa.lean').read_text(encoding='utf-8')
        header, blocks = split_blocks(text)
        _, exact = split_blocks((ROOT / 'research/verification/exact-ssa-extended/ExactSsaExtended.lean').read_text())
        instr = next(v for k, v in exact.items() if k.startswith('/-- [native_guards::exact_ssa_extended::Instruction]'))
        return header + '\n' + instr + '\n\n' + '\n\n'.join(blocks.values()) + '\n\nend native_guards\n'

    def patched_dependencies(self, stack, **overrides):
        names = ('fma_sqrt_projection', 'div_projection', 'hull_projection', 'combined_projection')
        return {name: stack.enter_context(patch('run_rounded_ssa_local.' + name,
                                               return_value=overrides.get(name, '\nend native_guards')))
                for name in names}

    def test_projection_preserves_exact_bodies(self):
        text = self.projection_source()
        _, blocks = split_blocks(text)
        expected = {k: v for k, v in blocks.items() if k.split(']', 1)[0][5:] in EXTRA}
        with ExitStack() as stack:
            gates = self.patched_dependencies(stack)
            actual = local_projection('original', text)
            for gate in gates.values():
                gate.assert_called_once_with('original', text)
        self.assertEqual(len(expected), 12)
        self.assertEqual(split_blocks(actual)[1], expected)

    def test_missing_and_overlapping_blocks_reject(self):
        text = self.projection_source()
        _, blocks = split_blocks(text)
        with ExitStack() as stack:
            self.patched_dependencies(stack)
            for k, v in blocks.items():
                if k.split(']', 1)[0][5:] in EXTRA:
                    with self.subTest(declaration=k), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                        local_projection('original', text.replace(v, '', 1))
        for name in ('fma_sqrt_projection', 'div_projection', 'hull_projection', 'combined_projection'):
            with ExitStack() as stack:
                self.patched_dependencies(stack, **{name: text})
                with self.subTest(projection=name), self.assertRaisesRegex(ValueError, 'incomplete or overlapping'):
                    local_projection('original', text)


if __name__ == '__main__':
    unittest.main()
