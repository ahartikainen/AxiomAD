import itertools
import math
import random
import unittest
from fractions import Fraction as F

from normal_reference import normal_partials, normal_float_reference


class Jet:
    """Independent exact directional jet; second-order forward over a basis seed."""
    def __init__(self, v, a=0, b=0, ab=0):
        self.v, self.a, self.b, self.ab = map(F, (v, a, b, ab))

    def __add__(self, o):
        return Jet(self.v+o.v, self.a+o.a, self.b+o.b, self.ab+o.ab)

    def __neg__(self):
        return Jet(-self.v, -self.a, -self.b, -self.ab)

    def __sub__(self, o):
        return self+-o

    def __mul__(self, o):
        return Jet(self.v*o.v, self.a*o.v+self.v*o.a, self.b*o.v+self.v*o.b,
                   self.ab*o.v+self.a*o.b+self.b*o.a+self.v*o.ab)

    def inv(self):
        v = self.v
        return Jet(1/v, -self.a/v**2, -self.b/v**2,
                   2*self.a*self.b/v**3-self.ab/v**2)

    def log_derivatives(self):
        # Value is irrelevant to all downstream additions and constant scaling.
        return Jet(0, self.a/self.v, self.b/self.v,
                   self.ab/self.v-self.a*self.b/self.v**2)


class FusedNormalTests(unittest.TestCase):
    def test_exact_broadcast_gradient_hvp(self):
        rng = random.Random(15001)
        cases = 0
        for widths in itertools.product((1, 5), repeat=3):
            for keep in (False, True):
                for _ in range(10):
                    args = tuple(tuple(F(rng.randint(1 if k == 2 else -8, 8), 4) for _ in range(n)) for k, n in enumerate(widths))
                    d = tuple(tuple(F(rng.randint(-8, 8), 8) for _ in a) for a in args)
                    q, g, h = normal_partials(*args, log_scale=keep, direction=d)
                    for k, a in enumerate(args):
                        for j in range(len(a)):
                            js = tuple(tuple(Jet(x, int((k,j)==(l,t)), d[l][t]) for t,x in enumerate(v)) for l,v in enumerate(args))
                            total = Jet(0)
                            for i in range(max(widths)):
                                y, m, s = (v[0 if len(v)==1 else i] for v in js)
                                z = (y-m)*s.inv()
                                total = total+Jet(F(-1,2))*z*z
                                if keep:
                                    total = total-s.log_derivatives()
                            self.assertEqual((total.v, total.a, total.ab), (q, g[k][j], h[k][j]))
                            self.assertEqual(total.b, sum(x*y for a,b in zip(g,d) for x,y in zip(a,b)))
                            cases += 1
        self.assertEqual(cases, 1440)

    def test_known_values_and_invalid(self):
        v, g = normal_float_reference([1.,3.,-2.], [.5], [2.])
        self.assertAlmostEqual(v, -3.1875/2-3*math.log(2)-1.5*math.log(2*math.pi))
        self.assertEqual(g, ((-.125,-.625,.625),(.125,),(.09375,)))
        for args in (([],[1],[1]),([1,2],[1,2,3],[1]),([1],[1],[0])):
            with self.assertRaises(ValueError):
                normal_partials(*args)


try:
    import numpy as np
    from qr_experiment import AugmentedQR, direct
except ImportError:
    np = None


@unittest.skipIf(np is None, 'optional NumPy QR research')
class QRTests(unittest.TestCase):
    def test_direct_and_compressed(self):
        rng = np.random.default_rng(15)
        for n,p in ((12,3),(100,4),(5000,8)):
            x = rng.normal(size=(n,p)); y = rng.normal(size=n)
            for xx in (x, np.column_stack((x[:,:-1], x[:,0]))):
                model = AugmentedQR(xx,y)
                for _ in range(10):
                    b = rng.normal(size=p); s = rng.uniform(-1,1)
                    a,g = direct(xx,y,b,s); aa,gg = model.value_gradient(b,s)
                    np.testing.assert_allclose(aa,a,rtol=1e-11,atol=1e-10)
                    np.testing.assert_allclose(gg,g,rtol=1e-10,atol=1e-9)

    def test_cancellation(self):
        # Gram formula can erase a tiny residual entirely at high offsets.
        n=1000; x=np.ones((n,1)); y=1e8+np.tile([-1.,1.],n//2); b=np.array([1e8])
        a,g=direct(x,y,b,0.); aa,gg=AugmentedQR(x,y).value_gradient(b,0.)
        np.testing.assert_allclose(aa,a,rtol=1e-8,atol=1e-6)
        np.testing.assert_allclose(gg,g,rtol=1e-5,atol=1e-3)
        gram=float(y@y-2*(b@(x.T@y))+b@(x.T@x)@b)
        self.assertGreater(abs(gram-1000.),1.)


class ShardTests(unittest.TestCase):
    def test_exact_shard_reassembly(self):
        rng = random.Random(15002)
        n=11
        for widths in itertools.product((1,n), repeat=3):
            args=tuple(tuple(F(rng.randint(1 if k==2 else -8,8),4) for _ in range(w)) for k,w in enumerate(widths))
            d=tuple(tuple(F(rng.randint(-8,8),8) for _ in a) for a in args)
            for keep in (False,True):
                value,g,h=normal_partials(*args,log_scale=keep,direction=d)
                q=F(0); gg=[[F(0)]*len(a) for a in args]; hh=[[F(0)]*len(a) for a in args]
                for lo,hi in ((0,3),(3,7),(7,n)) if n in widths else ((0,1),):
                    local=tuple(a if len(a)==1 else a[lo:hi] for a in args)
                    ld=tuple(a if len(a)==1 else a[lo:hi] for a in d)
                    v,lg,lh=normal_partials(*local,log_scale=keep,direction=ld)
                    q+=v
                    for a,b,c,e in zip(gg,hh,lg,lh,strict=True):
                        for j,(x,y) in enumerate(zip(c,e,strict=True)):
                            idx=0 if len(a)==1 else lo+j
                            a[idx]+=x; b[idx]+=y
                self.assertEqual((q,tuple(map(tuple,gg)),tuple(map(tuple,hh))),(value,g,h))

    def test_execution_cost_gate(self):
        from execution_cost import ExecutionCost, choose_plan, first_profitable_evaluation, sampler_seconds
        cpu=ExecutionCost('serial',0,100)
        gpu=ExecutionCost('gpu',1000,25)
        unverified=ExecutionCost('unverified',0,0,False)
        self.assertEqual(first_profitable_evaluation(cpu,gpu),14)
        self.assertIs(choose_plan([cpu,gpu,unverified],13),cpu)
        self.assertIs(choose_plan([cpu,gpu,unverified],14),gpu)
        self.assertIsNone(first_profitable_evaluation(cpu,unverified))
        self.assertIsNone(first_profitable_evaluation(cpu,ExecutionCost('slower',1,101)))
        self.assertAlmostEqual(sampler_seconds(gpu,100,1500),5e-6)
