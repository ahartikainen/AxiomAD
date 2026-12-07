"""Actual stanc3 fixtures; independent analytic objectives and derivatives."""
import math
from pathlib import Path
import random
import unittest
from stan_mir import lower_mir
from axiomad_v2 import InvalidProgram, DomainError
from structured_reference import prepare_ideal

MIR = Path(__file__).parent/'fixtures'/'mir'


def extra_models():
    yield 'bounded_loop', {'N':3,'y':[.2,1.3,-.4]}
    yield 'densities', {'N':3,'y':[.5,1.3,2.4]}


def analytic(name,data,x):
    if name=='bounded_loop':
        a,t,*theta=x; mu=3-math.exp(a); p=1/(1+math.exp(-t)); s=2*p; ds=s*(1-p)
        r=[v-mu for v in theta]; u=[y-v for y,v in zip(data['y'],theta)]
        value=-mu*mu/2-sum(v*v for v in r)/(2*s*s)-len(r)*math.log(s)-sum(v*v for v in u)/2+a+math.log(ds)
        gmu=-mu+sum(r)/(s*s); gs=sum(v*v for v in r)/(s**3)-len(r)/s
        return value,[1-math.exp(a)*gmu,1-2*p+ds*gs,*[-v/(s*s)+w for v,w in zip(r,u)]]
    a,t=x; s=math.exp(t); r=[math.log(y)-a for y in data['y']]; p=1/(1+math.exp(-a))
    value=-math.log1p(math.exp(a))-math.log1p(math.exp(-a))-sum(v*v for v in r)/(2*s*s)-len(r)*t-sum(map(math.log,data['y']))+t
    return value,[1-2*p+sum(r)/(s*s),1-len(r)+sum(v*v for v in r)/(s*s)]


class MIRExtensionTests(unittest.TestCase):
    def test_new_models(self):
        rng=random.Random(13)
        for name,data in extra_models():
            p=lower_mir((MIR/(name+'.sexp')).read_text(),data).prepare(); n=len(p.param_ids)
            offset=None
            for _ in range(20):
                x=[rng.uniform(-1,1) for _ in range(n)]; d=[rng.uniform(-1,1) for _ in range(n)]
                f,g=analytic(name,data,x); got=p.run(x,[[1]],d)
                if offset is None: offset=got.value[0]-f
                self.assertAlmostEqual(got.value[0]-f,offset,places=9)
                for a,b in zip(got.gradient,g,strict=True): self.assertAlmostEqual(a,b,places=9)
                self.assertAlmostEqual(got.jvp[0],sum(a*b for a,b in zip(d,g)),places=9)
                h=1e-5; plus=analytic(name,data,[a+h*b for a,b in zip(x,d)])[1]; minus=analytic(name,data,[a-h*b for a,b in zip(x,d)])[1]
                for a,b,c in zip(got.hvp,plus,minus,strict=True): self.assertTrue(math.isclose(a,(b-c)/(2*h),rel_tol=1e-6,abs_tol=1e-6))

    def test_stable_primitives(self):
        for op in ('softplus','sigmoid'):
            plan=prepare_ideal(f'AXIOMAD 3\ninputs 0 0 1\nunary 0 {op}\noutput 0',[])
            for x in (-1000.,-50.,0.,50.,1000.):
                r=plan.run([],[[x]],input_direction=[[1.]])
                self.assertTrue(all(math.isfinite(z) for z in (*r.value,*r.jvp,*r.input_gradient,*r.input_hvp)))
                if op=='softplus' and x==1000.: self.assertEqual(r.value,(1000.,))
                if op=='sigmoid' and x==50.: self.assertGreater(r.input_gradient[0],0.)
            # Interval reference independently encloses moderate values.
            a=plan.run([],[[3.]],input_direction=[[1.]])
            e=plan.run([],[[3.]],input_direction=[[1.]],backend='interval')
            self.assertLess(float(e.value[0].error(a.value[0])),1e-14)
            with self.assertRaises(DomainError): plan.run([],[[0]],backend='rational')

    def test_index_and_constraint_rejections(self):
        t=(MIR/'bounded_loop.sexp').read_text(); d={'N':3,'y':[.2,1.3,-.4]}
        with self.assertRaises(InvalidProgram): lower_mir(t.replace('(loopvar i)','(loopvar theta)'),d)
        # Actual compiler output is trusted, but incorrect fixed addresses reject.
        with self.assertRaises(InvalidProgram): lower_mir(t.replace('(Var i)', '(Lit Int 0)'),d)
