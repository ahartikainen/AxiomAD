#!/usr/bin/env python3
"""Test the endpoint projection's deterministic selection and failure modes."""
import unittest
from run_rounded_ssa_endpoints import SOURCE, STAGE, project
from run_exact_matvec_composition import split_blocks


class EndpointProjection(unittest.TestCase):
    def setUp(self):
        self.expected = (SOURCE / (STAGE[2] + '.lean')).read_text(encoding='utf-8')
        self.combined = self.expected.replace('public import Aeneas.Std.Scalar\n',
                                              'public import Aeneas\n', 1)

    def test_projection_is_exact_and_ignores_unrelated_block(self):
        source = self.combined.replace('\nend native_guards',
                                       '\n/-- [native_guards::unrelated]:\n    -- Unrelated\n-/\ndef unrelated := 1\n\nend native_guards')
        self.assertEqual(project(source), self.expected)

    def test_missing_declaration_rejects(self):
        header, blocks = split_blocks(self.combined)
        blocks.pop(next(iter(blocks)))
        source = header + '\n' + '\n\n'.join(blocks.values()) + '\n\nend native_guards\n'
        with self.assertRaises(ValueError):
            project(source)

    def test_duplicate_declaration_rejects(self):
        _, blocks = split_blocks(self.combined)
        source = self.combined.replace('\nend native_guards',
                                       '\n' + next(iter(blocks.values())) + '\n\nend native_guards')
        with self.assertRaises(ValueError):
            project(source)

    def test_changed_selected_body_cannot_match_review(self):
        changed = self.combined.replace('9223372036854775808#u64', '1#u64', 1)
        self.assertNotEqual(project(changed), self.expected)


if __name__ == '__main__':
    unittest.main()
