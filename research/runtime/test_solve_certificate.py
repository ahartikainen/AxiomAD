from fractions import Fraction as Q
import random
import unittest
from solve_certificate import certify_triangle
from axiomad_v2 import DomainError


class SolveCertificateTests(unittest.TestCase):
    def test_exact_residual_bounds(self):
        rng=random.Random(23)
        for lower in (True,False):
            for n in range(1,9):
                rows=[]; rhs=[]; exact=[Q(rng.randrange(-5,6),4) for _ in range(n)]
                for i in range(n):
                    indices=list(range(0 if lower else i, i+1 if lower else n))
                    a=[Q(rng.randrange(1,5),4) if j==i else Q(rng.randrange(-4,5),4) for j in indices]
                    rows.append(a); rhs.append(sum(v*exact[j] for j,v in zip(indices,a)))
                reported=[x+Q(rng.randrange(-5,6),128) for x in exact]
                cert=certify_triangle(rows,rhs,reported,lower=lower,tolerance=10)
                self.assertTrue(all(abs(a-b)<=e for a,b,e in zip(exact,reported,cert.error_bounds)))
                self.assertTrue(certify_triangle(rows,rhs,exact,lower=lower,tolerance=0).accepted)
        # Tiny pivot amplifies small residual. Do not equate small residual with small error.
        cert=certify_triangle([[Q(1,10**12)]],[Q(1,10**12)],[0],tolerance=Q(1,1000))
        self.assertEqual(cert.max_error,1);self.assertFalse(cert.accepted)
        with self.assertRaises(DomainError): certify_triangle([[0]],[1],[0])
