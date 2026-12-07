import unittest
from fractions import Fraction
from axiomad_v2 import InvalidProgram, prepare
from structured_reference import prepare_ideal
from native_certificate import check_result, FIELDS


class ReferenceTests(unittest.TestCase):
    def test_packed(self):
        for op, dense in [
            ('tri 0 2 lower p:0 l:2:1 p:0', 'mat 0 2 2 p:0 l:0:1 l:2:1 p:0'),
            ('band 0 2 2 0 1 p:0 l:2:1 p:0', 'mat 0 2 2 p:0 l:2:1 l:0:1 p:0'),
            ('block 0 2 1 1 1 1 p:0 l:2:1', 'mat 0 2 2 p:0 l:0:1 l:0:1 l:2:1'),
            ('batchmat 0 1 1 1 2 p:0', 'mat 0 2 2 p:0 l:0:1 l:0:1 p:0'),
        ]:
            t = 'AXIOMAD 3\ninputs 0 1 2\n'+op+'\nunary 0 square\nsum 0\noutput 0'
            r = 'AXIOMAD 2\ninputs 0 1 2\n'+dense+'\nunary 0 square\nsum 0\noutput 0'
            a = prepare_ideal(t, []).run([3], [[1, 2]], [2], [1], [[-1, 1]], [3], backend='rational')
            b = prepare(r, []).run([3], [[1, 2]], [2], [1], [[-1, 1]], [3], backend='rational')
            for f in FIELDS:
                self.assertEqual(getattr(a, f), getattr(b, f))

    def test_error_gate(self):
        t = 'AXIOMAD 3\ninputs 0 0 3\nmat 0 1 3 l:3:1 l:3:1 l:3:1\noutput 0'
        p = prepare_ideal(t, [])
        r = p.run([], [[1e16, 1, -1e16]], backend='interval')
        correct = {f: [float(x.lo) for x in getattr(r, f)] for f in FIELDS}
        self.assertTrue(check_result(r, correct, Fraction(0)).accepted)
        wrong = dict(correct, value=[4.])
        c = check_result(r, wrong, Fraction(1, 2))
        self.assertEqual(c.max_error, 1)
        self.assertFalse(c.accepted)
        with self.assertRaises(InvalidProgram):
            check_result(r, dict(correct, value=[]), 0)

    def test_invalid_layouts(self):
        for op in ['band 0 2 2 1 1 l:1:1', 'block 0 1 2 0', 'batchmat 0 1 1 0 2 l:1:1',
                   'csr 0 2 2 2 0 0 l:1:1 0 0 l:1:1', 'tri 0 2 left l:1:1 l:1:1 l:1:1']:
            with self.assertRaises(InvalidProgram):
                prepare_ideal('AXIOMAD 3\ninputs 0 0 2\n'+op+'\noutput 0', [])


if __name__ == '__main__':
    unittest.main()
