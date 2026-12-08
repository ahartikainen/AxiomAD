import struct
import tempfile
import unittest
from pathlib import Path
from check_half_storage import check_file, reference_round


def word(x):
    return int.from_bytes(struct.pack('>d', x), 'big')


class HalfStorageTests(unittest.TestCase):
    def test_midpoints_and_signed_zero(self):
        for fmt, one, midpoint in [('f16', 0x3c00, 1+2**-11), ('bf16', 0x3f80, 1+2**-8)]:
            self.assertEqual(reference_round(fmt, word(midpoint)), one)
            self.assertEqual(reference_round(fmt, word(midpoint)+1), one+1)
            self.assertEqual(reference_round(fmt, word(midpoint)-1), one)
            self.assertEqual(reference_round(fmt, word(-0.0)), 0x8000)

    def test_exceptions(self):
        self.assertIsNone(reference_round('f16', word(65520.)))
        self.assertEqual(reference_round('f16', word(65520.)-1), 0x7bff)
        self.assertIsNone(reference_round('bf16', word(float('inf'))))

    def test_mutated_trace(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)/'trace.csv'
            header = 'format,op,input,output\n'
            path.write_text(header+f'f16,round,{word(1.)},15360\n')
            self.assertTrue(check_file(path)['passed'])
            path.write_text(header+f'f16,round,{word(1.)},15361\n')
            self.assertFalse(check_file(path)['passed'])


if __name__ == '__main__':
    unittest.main()
