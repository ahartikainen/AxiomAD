#!/usr/bin/env python3
"""Exercise the FloatSpec audit against tiny real Lean modules."""

from pathlib import Path
from types import SimpleNamespace
import subprocess
import tempfile
import unittest

from build_floatspec_offline import audit_modules, auto_memory_mib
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

    def test_unsafe_inventory(self):
        self.compile('Unsafe', 'unsafe def testUnsafe : Nat := 7\n'
                               'theorem testSafe : True := True.intro\n')
        report = audit_modules(['FloatSpec.Unsafe'], self.root, self.env, self.args)
        self.assertEqual(report['status'], 'passed', report)
        self.assertEqual(report['modules'][0]['unsafe_names'], ['testUnsafe'])
        self.assertEqual(report['modules'][0]['unsafe'], 1)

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


class TestRunnerMemory(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.meminfo = self.root/'meminfo'
        self.meminfo.write_text('MemAvailable: 15360000 kB\n')
        self.membership = self.root/'membership'
        self.membership.write_text('0::/job\n')
        self.cgroup = self.root/'cgroup'
        (self.cgroup/'job').mkdir(parents=True)

    def limit(self, path, maximum, current):
        (path/'memory.max').write_text(str(maximum))
        (path/'memory.current').write_text(str(current))

    def calculate(self):
        return auto_memory_mib(self.meminfo, self.membership, self.cgroup)

    def test_available_host_memory(self):
        self.assertEqual(self.calculate(), 12000)

    def test_cgroup_and_ancestor_headroom(self):
        mib = 1024 * 1024
        self.limit(self.cgroup/'job', 10000*mib, 2000*mib)
        self.limit(self.cgroup, 12000*mib, 5000*mib)
        self.assertEqual(self.calculate(), 5600)

    def test_reclaimable_file_cache(self):
        mib = 1024 * 1024
        group = self.cgroup/'job'
        self.limit(group, 10000*mib, 9500*mib)
        stats = dict(active_file=4000*mib, inactive_file=3000*mib,
                     file_dirty=500*mib, file_writeback=500*mib)
        (group/'memory.stat').write_text(''.join(f'{k} {v}\n' for k,v in stats.items()))
        self.assertEqual(self.calculate(), 5200)

    def test_unlimited_cgroup(self):
        self.limit(self.cgroup/'job', 'max', 0)
        self.assertEqual(self.calculate(), 12000)

    def test_insufficient_headroom_rejected(self):
        self.meminfo.write_text('MemAvailable: 1536000 kB\n')
        with self.assertRaises(ValueError):
            self.calculate()

    def test_missing_memavailable_rejected(self):
        self.meminfo.write_text('MemFree: 15360000 kB\n')
        with self.assertRaises(ValueError):
            self.calculate()


if __name__ == '__main__':
    unittest.main(verbosity=2)
