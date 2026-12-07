#!/usr/bin/env python3
"""Exercise the FloatSpec audit against tiny real Lean modules."""

from pathlib import Path
from types import SimpleNamespace
import subprocess
import tempfile
import unittest

from build_floatspec_offline import audit_modules
from run_research_audit import pinned_lean_env


class TestFloatSpecAudit(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / 'FloatSpec').mkdir()
        self.env = pinned_lean_env(LEAN_PATH=str(self.root))
        self.args = SimpleNamespace(threads=1, memory_mib=3000, audit_timeout=60)

    def compile(self, name, text):
        path = self.root / 'FloatSpec' / (name + '.lean')
        path.write_text(text)
        subprocess.run(['lean', '-DwarningAsError=true', '-o',
                        str(path.with_suffix('.olean')), str(path.relative_to(self.root))],
                       cwd=self.root, env=self.env, check=True, capture_output=True)

    def test_private_helpers_audited(self):
        self.compile('Good', 'private theorem helper : True := True.intro\n'
                              'theorem good : True := helper\n')
        report = audit_modules(['FloatSpec.Good'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'passed', report)
        self.assertEqual(report['modules'][0]['theorems'], 2)
        self.assertEqual(report['unexpected_axioms'], [])

    def test_unused_private_axiom_rejected(self):
        self.compile('Bad', 'private axiom unused : False\n'
                             'theorem good : True := True.intro\n')
        report = audit_modules(['FloatSpec.Bad'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'failed', report)
        self.assertTrue(any(name.endswith('.unused') for name in report['unexpected_axioms']))

    def test_module_private_axiom_rejected(self):
        self.compile('Mod', 'module\npublic section\n'
                            'private axiom unused : False\n'
                            'theorem good : True := True.intro\n')
        report = audit_modules(['FloatSpec.Mod'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'failed', report)
        self.assertTrue(any(name.endswith('.unused') for name in report['unexpected_axioms']))

    def test_unlisted_dependency_rejected(self):
        self.compile('Dep', 'theorem dep : True := True.intro\n')
        self.compile('Root', 'import FloatSpec.Dep\ntheorem root : True := dep\n')
        report = audit_modules(['FloatSpec.Root'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'failed', report)
        self.assertEqual(report['unexpected'], ['FloatSpec.Dep'])
        report = audit_modules(['FloatSpec.Root', 'FloatSpec.Dep'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'passed', report)

    def test_empty_audit_rejected(self):
        self.assertEqual(audit_modules([], self.root, self.env, self.args)['status'], 'not_run')

    def test_missing_module_rejected(self):
        report = audit_modules(['FloatSpec.Missing'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'failed', report)
        self.assertEqual(report['missing'], ['FloatSpec.Missing'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
