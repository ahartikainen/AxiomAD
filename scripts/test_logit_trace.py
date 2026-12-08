"""Regression tests for the high-precision trace reader (not a proof)."""
import math
import struct
import tempfile
import unittest
from pathlib import Path
from check_logit_trace import check


def word(x):
    return struct.pack(">d", x).hex()


class LogitTraceTests(unittest.TestCase):
    def run_trace(self, value=-4*math.log(2), g=2., h=-1., backend="Avx2", rows=4, y=1, layout="row-major"):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/"trace.csv"
            path.write_text("backend,rows,eta_bits,y,value_bits,gradient_bits,hvp_bits,layout\n"
                            f"{backend},{rows},{word(0.)},{y},{word(value)},{word(g)},{word(h)},{layout}\n")
            return check(path)

    def test_correct(self):
        self.assertEqual(self.run_trace()["Avx2"]["points"], 1)

    def test_blocked_avx2(self):
        self.assertEqual(self.run_trace(value=-8*math.log(2), g=4., h=-2.,
                                        rows=8, layout="blocked")["Avx2"]["points"], 1)

    def test_invalid_layout(self):
        with self.assertRaises(ValueError):
            self.run_trace(layout="unknown")

    def test_changed_score(self):
        with self.assertRaises(ValueError):
            self.run_trace(g=2.01)

    def test_changed_curvature(self):
        with self.assertRaises(ValueError):
            self.run_trace(h=-0.9)

    def test_invalid_packet(self):
        with self.assertRaises(ValueError):
            self.run_trace(rows=8)

    def test_invalid_label(self):
        with self.assertRaises(ValueError):
            self.run_trace(y=2)

    def test_nan(self):
        with self.assertRaises(ValueError):
            self.run_trace(value=math.nan)


if __name__ == "__main__":
    unittest.main()
