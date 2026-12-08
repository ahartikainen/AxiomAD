#!/usr/bin/env python3
"""Regression and mutation checks for the exact QR admission oracle."""
import struct
import unittest
from check_qr_certificate import check_record, decode


def word(x):
    return struct.unpack('>Q', struct.pack('>d', x))[0]


def fixture():
    # X=[3,4,0], y=0 => R=[5,0], z=0. All numbers exact.
    return {'rows': 3, 'cols': 1, 'bound_word': word(0),
            'matrix': [word(x) for x in [3,4,0]], 'y': [word(0)]*3,
            'factor_matrix': [word(5),word(0)], 'factor_y': [word(0)]*2}


class QrCertificateTests(unittest.TestCase):
    def test_exact_factor(self):
        self.assertTrue(check_record(fixture())['passed'])

    def test_corrupted_factor(self):
        r = fixture()
        r['factor_matrix'][0] = word(4)
        self.assertFalse(check_record(r)['passed'])

    def test_corrupted_tail(self):
        r = fixture()
        r['factor_y'][1] = word(1)
        self.assertFalse(check_record(r)['passed'])

    def test_subnormal_is_not_zero(self):
        r = fixture()
        r['factor_y'][1] = 1
        self.assertFalse(check_record(r)['passed'])
        self.assertGreater(decode(1), 0)

    def test_invalid_budget(self):
        for v in [-1, float('nan'), float('inf')]:
            r = fixture()
            r['bound_word'] = word(v)
            with self.assertRaises(ValueError):
                check_record(r)

    def test_invalid_data_or_shape(self):
        for field in ['matrix','factor_y']:
            r = fixture()
            r[field].pop()
            with self.assertRaises(ValueError):
                check_record(r)
        for v in [-1, 2**64, True, word(float('inf'))]:
            with self.assertRaises(ValueError):
                decode(v)


if __name__ == '__main__':
    unittest.main()
