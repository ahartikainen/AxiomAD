"""Regression tests for the separate scoped L4 registration gate."""
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_rounded_ssa_registration as reg


class RegistrationTests(unittest.TestCase):
    def test_registered_scope(self):
        lock, scope, receipt = reg.check_registry()
        self.assertEqual(len(lock['contracts']), 90)
        self.assertFalse(scope['whole_group_l4'])
        self.assertFalse(scope['total_finite_admission'])
        self.assertEqual(receipt['counts']['mutation_challenges'], 43)

    def test_registry_cannot_overclaim(self):
        lock, scope, receipt = reg.check_registry()
        with TemporaryDirectory() as d:
            root = Path(d)
            for name in (reg.REGISTRY, reg.RECEIPT, reg.policy.LOCK, reg.policy.SCOPE):
                dst = root / name
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(reg.ROOT / name, dst)
            registry_path = root / reg.REGISTRY
            for key, value in (('level', 5), ('total_finite_admission', True),
                               ('complete_policy_admission', False), ('theorems', []),
                               ('registration_evidence_sha256', '0' * 64)):
                registry = reg.read(reg.ROOT / reg.REGISTRY)
                group = next(e for e in registry['operations'] if e['operation'] == 'typed-ssa')
                group['native_l4']['verified_scoped_paths'][reg.PATH_ID][key] = value
                reg.policy.write(registry_path, registry)
                with self.subTest(key=key), patch.object(reg.policy, 'check_inputs', return_value=(lock, scope)):
                    with self.assertRaisesRegex(ValueError, 'registered policy scope differs'):
                        reg.check_registry(root)
            registry = reg.read(reg.ROOT / reg.REGISTRY)
            next(e for e in registry['operations'] if e['operation'] == 'typed-ssa')['native_l4']['complete'] = True
            reg.policy.write(registry_path, registry)
            with patch.object(reg.policy, 'check_inputs', return_value=(lock, scope)):
                with self.assertRaisesRegex(ValueError, 'whole typed SSA group'):
                    reg.check_registry(root)
            shutil.copyfile(reg.ROOT / reg.REGISTRY, registry_path)
            (root / reg.RECEIPT).write_text(json.dumps(dict(receipt, policy_lock_sha256='0' * 64)))
            with patch.object(reg.policy, 'check_inputs', return_value=(lock, scope)):
                with self.assertRaisesRegex(ValueError, 'registration proof lock mismatch'):
                    reg.check_registry(root)

    def test_missing_or_failed_report_rejected(self):
        lock, scope, receipt = reg.check_registry()
        def failed(name):
            return b'{"status":"failed"}'
        with self.assertRaisesRegex(ValueError, 'unsuccessful report'):
            reg.check_evidence(failed, lock, scope, receipt, receipt['audited_commit'])
        def missing(name):
            raise FileNotFoundError(name)
        with self.assertRaises(FileNotFoundError):
            reg.check_evidence(missing, lock, scope, receipt, receipt['audited_commit'])

    def test_mixed_commit_rejected_before_kernel_log_check(self):
        lock, scope, receipt = reg.check_registry()
        def mixed(name):
            return json.dumps({'status':'passed', 'commit':'0'*40, 'scope':reg.PATH_ID}).encode()
        with self.assertRaisesRegex(ValueError, 'policy commit or scope mismatch'):
            reg.check_evidence(mixed, lock, scope, receipt, receipt['audited_commit'])


if __name__ == '__main__':
    unittest.main()
