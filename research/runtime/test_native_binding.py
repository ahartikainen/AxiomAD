"""Integration tests are enabled after building the release cdylib."""
import copy
import concurrent.futures
import unittest
from pathlib import Path

from native import PreparedNative, default_library, FIELDS
from structured_reference import prepare_ideal
from axiomad_v2 import DomainError, InvalidProgram


@unittest.skipUnless(default_library().is_file(), "build release native library first")
class NativeBindingTests(unittest.TestCase):
    def test_six_vectors_and_reuse(self):
        text = (Path(__file__).parent/'fixtures'/'mixed.axd').read_text()
        oracle = prepare_ideal(text, [1.])
        p = len(oracle.param_ids); shapes = oracle.input_shapes; m = len(oracle.output_ids)
        inputs = [[float(i+1) for i in range(n)] for n in shapes]
        directions = [[0.25]*n for n in shapes]
        flat = lambda rows: [x for row in rows for x in row]
        with PreparedNative(text, [1.]) as native:
            self.assertEqual(native.parameter_count,p)
            def run(i):
                params = [1+i/32]*p
                expected = oracle.run(params, inputs, [0.5]*p, [1.]*m, directions, [0.25]*m)
                got = native.run(params, flat(inputs), [0.5]*p, [1.]*m, flat(directions), [0.25]*m)
                for name in FIELDS:
                    for a,b in zip(getattr(got,name),getattr(expected,name),strict=True):
                        self.assertAlmostEqual(a,b,places=9)
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
                list(executor.map(run,range(40)))
            with self.assertRaises(TypeError): copy.copy(native)
            with self.assertRaises(InvalidProgram): native.run([], [])
        with self.assertRaises(RuntimeError): native.run([1.]*p, flat(inputs), seed=[1.]*m)
        native.close()

    def test_error_recovery_and_sampler_interface(self):
        text = 'AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 log\noutput 0'
        with PreparedNative(text) as native:
            with self.assertRaises(DomainError): native.log_density_gradient([-1.])
            f,g = native.log_density_gradient([2.])
            self.assertAlmostEqual(f,0.6931471805599453)
            self.assertEqual(g,(0.5,))
            self.assertEqual(native.hessian_vector([2.],[1.]),(-0.25,))
        with self.assertRaises(InvalidProgram): PreparedNative('broken')

    def test_empty_vectors(self):
        with PreparedNative('AXIOMAD 3\ninputs 0 0 0\noutput 0') as native:
            r=native.run([], [], seed=[])
            self.assertTrue(all(not getattr(r,f) for f in FIELDS))


if __name__ == '__main__': unittest.main()
