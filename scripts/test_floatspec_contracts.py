#!/usr/bin/env python3
"""Regression tests for the pinned external-cache admission gate."""

import json
from pathlib import Path
import tempfile
import unittest

from run_floatspec_contracts import validate_cache
from run_research_audit import digest


class CacheAdmissionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        root = Path(self.temp.name)
        self.source, self.cache = root/'source', root/'cache'
        self.source.mkdir()
        self.cache.mkdir()
        self.source_file = self.source/'FloatSpec.lean'
        self.source_file.write_bytes(b'example : True := trivial\n')
        self.artifact = self.cache/'FloatSpec.olean'
        self.artifact.write_bytes(b'test artifact, not a Lean module')
        self.pin = dict(lean='test-version', manifest_sha256='manifest', mathlib='revision',
                        source_sha256={'FloatSpec': digest(self.source_file.read_bytes())})
        self.report = dict(source_sha256=self.pin['source_sha256'], successful=1,
                           resolved_modules=1, failed_or_blocked=[], audit=dict(
                               status='passed', returncode=0, missing=[], unexpected=[],
                               unexpected_axioms=[], modules=[dict(module='FloatSpec', axioms=[])]))
        self.state = dict(config=dict(lean='test-version', manifest_sha256='manifest',
                                      mathlib='revision', options=['-DwarningAsError=true']),
                          modules={'FloatSpec': {'artifacts': {'FloatSpec.olean': digest(self.artifact.read_bytes())}}})
        self.write_records()

    def write_records(self):
        (self.cache/'verification-report.json').write_text(json.dumps(self.report))
        (self.cache/'build-state.json').write_text(json.dumps(self.state))

    def validate(self):
        return validate_cache(self.source, self.cache, self.pin, 'test-version', 'manifest')

    def test_consistent_metadata(self):
        self.assertEqual(len(self.validate()), 1)

    def test_modified_source_rejected(self):
        self.source_file.write_text('different source')
        with self.assertRaisesRegex(ValueError, 'Source mismatch'):
            self.validate()

    def test_modified_artifact_rejected(self):
        self.artifact.write_text('different artifact')
        with self.assertRaisesRegex(ValueError, 'Artifact mismatch'):
            self.validate()

    def test_extra_compiled_module_rejected(self):
        (self.cache/'Mathlib.olean').write_bytes(b'extra')
        with self.assertRaisesRegex(ValueError, 'Unexpected compiled module'):
            self.validate()

    def test_incomplete_audit_rejected(self):
        self.report['audit']['modules'] = []
        self.write_records()
        with self.assertRaisesRegex(ValueError, 'audit coverage mismatch'):
            self.validate()

    def test_unexpected_axiom_rejected(self):
        self.report['audit']['modules'][0]['axioms'] = ['sorryAx']
        self.write_records()
        with self.assertRaisesRegex(ValueError, 'audit coverage mismatch'):
            self.validate()

    def test_incomplete_build_rejected(self):
        self.report['failed_or_blocked'] = ['FloatSpec']
        self.write_records()
        with self.assertRaisesRegex(ValueError, 'Incomplete FloatSpec build'):
            self.validate()


if __name__ == '__main__':
    unittest.main()
