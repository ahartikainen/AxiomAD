"""Independent analytic and exact regression tests for the portable VM."""
import math
from fractions import Fraction
from pathlib import Path
import random
import unittest

from axiomad_v2 import DomainError, InvalidProgram, certify, prepare
from stan_subset import lower_named, translate

FIELDS = ('value', 'jvp', 'gradient', 'hvp', 'input_gradient', 'input_hvp')
FIXTURE = Path(__file__).parent / 'fixtures' / 'mixed.axd'


def cases(n=12, d=3):
    schools = dict(J=8, y=[28, 8, -3, 7, -1, 1, 18, 12],
                   sigma=[15, 10, 16, 11, 9, 11, 10, 18])
    rng = random.Random(165)
    blr = dict(N=n, D=d, y=[rng.randrange(-5, 6)/4 for _ in range(n)],
               X=[[rng.randrange(-8, 9)/4 for _ in range(d)] for _ in range(n)])
    return [('eight_schools_centered', schools), ('eight_schools_noncentered', schools), ('blr', blr)]


def target_and_gradient(name, data, p):
    if name == 'blr':
        n, d = data['N'], data['D']
        beta, z = p[:d], p[d]
        s2 = math.exp(2*z)
        r = [y - sum(a*b for a, b in zip(row, beta)) for row, y in zip(data['X'], data['y'])]
        rss = sum(x*x for x in r)
        f = -(sum(b*b for b in beta)+s2)/200 - rss/(2*s2) - (n-1)*z
        g = [-beta[j]/100 + sum(row[j]*v for row, v in zip(data['X'], r))/s2 for j in range(d)]
        return f, g + [-s2/100+rss/s2-(n-1)]
    j = data['J']; x, mu, z = p[:j], p[j], p[j+1]
    t = math.exp(z); t2 = t*t
    prior = -mu*mu/50 - math.log1p(t2/25) + z
    gz = 1 - 2*t2/(25+t2)
    if name == 'eight_schools_centered':
        r = [a-mu for a in x]
        q = [(y-a)/(s*s) for y, a, s in zip(data['y'], x, data['sigma'])]
        f = prior - sum(a*a for a in r)/(2*t2)-j*z
        f -= sum((y-a)**2/(2*s*s) for y,a,s in zip(data['y'],x,data['sigma']))
        return f, [q0-a/t2 for q0,a in zip(q,r)] + [sum(r)/t2-mu/25, gz+sum(a*a for a in r)/t2-j]
    theta = [mu+t*a for a in x]
    q = [(y-a)/(s*s) for y,a,s in zip(data['y'],theta,data['sigma'])]
    f = prior-sum(a*a for a in x)/2-sum((y-a)**2/(2*s*s) for y,a,s in zip(data['y'],theta,data['sigma']))
    return f, [-a+t*b for a,b in zip(x,q)]+[sum(q)-mu/25,gz+t*sum(a*b for a,b in zip(x,q))]


class RuntimeTests(unittest.TestCase):
    def assertVectorClose(self, actual, expected, tol=1e-8):
        self.assertEqual(len(actual), len(expected))
        for a,b in zip(actual,expected):
            self.assertTrue(math.isclose(a,b,abs_tol=tol,rel_tol=tol), (a,b))

    def test_lean_fixture(self):
        p=prepare(FIXTURE.read_text(),[1])
        expected=((130,), (72,), (16,56), (4,16), (60,100), (32,56))
        for block in (None,1,3,7,100):
            r=p.run([2,3],[[1,2]],[1,1],backend='rational',checkpoint=block)
            self.assertEqual(tuple(getattr(r,f) for f in FIELDS),expected)

    def test_seed_and_input_directions(self):
        p=prepare('AXIOMAD 2\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 square\noutput 0',[])
        r=p.run([2],[[3]],[5],[7],[[11]],[13],backend='rational',checkpoint=2)
        self.assertEqual((r.value,r.jvp,r.gradient,r.hvp,r.input_gradient,r.input_hvp),
                         ((36,),(444,),(252,),(2946,),(168,),(1768,)))

    def test_multi_input_and_empty(self):
        p=prepare('AXIOMAD 2\ninputs 0 0 1 2\nmat 1 1 2 l:2:1 l:3:1\nadd 0 1\noutput 0',[])
        r=p.run([],[[5],[7,11]],backend='rational')
        self.assertEqual(r.value,(52,)); self.assertEqual(r.input_gradient,(1,2,3))
        p=prepare('AXIOMAD 2\ninputs 0 0 0\nmat 0 2 0\nsum 0\noutput 0',[])
        self.assertEqual(p.run([], [[]],backend='rational').value,(0,))

    def test_guards(self):
        for op,value in [('inv',0),('log',0),('log',-1),('exp',1000)]:
            p=prepare(f'AXIOMAD 2\ninputs 0 0 1\nunary 0 {op}\noutput 1',[])
            with self.assertRaises(DomainError): p.run([],[[value]],checkpoint=1)
        p=prepare('AXIOMAD 2\ninputs 0 0 1\nunary 0 exp\noutput 0',[])
        with self.assertRaises(DomainError): p.run([],[[1]],backend='rational')
        with self.assertRaises(InvalidProgram): p.run([],[[1,2]])
        with self.assertRaises(DomainError): p.run([],[[float('nan')]])

    def test_malformed(self):
        for text in ('AXIOMAD 1\ninputs 0 0 1\noutput 0', 'AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 p:0\noutput 0', 'AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 l:1:0\noutput 0', 'AXIOMAD 2\ninputs 0 0 1 2\nadd 0 1\noutput 0', 'AXIOMAD 2\ninputs 0 0 1\noutput 1', 'AXIOMAD 2\ninputs 0 0 1\noutput 0\ncopy 0'):
            with self.assertRaises(InvalidProgram): prepare(text,[])
        with self.assertRaises(InvalidProgram): translate(b'modified model',{})

    def test_generated_exact(self):
        rng=random.Random(44)
        for _ in range(100):
            a,b,c,d=[rng.randrange(-4,5) for i in range(4)]
            p=prepare(f'AXIOMAD 2\ninputs 0 2 1\nmat 0 2 1 p:0,l:{a}:1,*,p:1,l:{b}:1,*,+ p:0,l:{c}:1,*,p:1,l:{d}:1,*,+\nunary 0 square\nsum 0\noutput 0',[])
            x,y,v,w=[rng.randrange(-4,5) for i in range(4)]
            q,r=a*x+b*y,c*x+d*y; dq,dr=a*v+b*w,c*v+d*w
            expected=((q*q+r*r,),(2*q*dq+2*r*dr,),(2*(a*q+c*r),2*(b*q+d*r)),(2*(a*dq+c*dr),2*(b*dq+d*dr)))
            for block in (None,3,5):
                out=p.run([x,y],[[1]],[v,w],backend='rational',checkpoint=block)
                self.assertEqual(tuple(getattr(out,f) for f in FIELDS[:4]),expected)

    def test_checkpoint_storage(self):
        p=prepare('AXIOMAD 2\ninputs 0 0 1\n'+'unary 0 neg\n'*300+'output 0',[])
        a=p.run([],[[2]],input_direction=[[3]],backend='rational')
        b=p.run([],[[2]],input_direction=[[3]],backend='rational',checkpoint=17)
        self.assertEqual(tuple(getattr(a,f) for f in FIELDS),tuple(getattr(b,f) for f in FIELDS))
        self.assertLess(b.stats['peak_primal_duals'],a.stats['peak_primal_duals'])
        self.assertEqual(b.stats['replay_evals'],len(p.nodes))

    def test_certificate_accept_and_reject(self):
        p=prepare('AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 l:1:3\noutput 0',[])
        _,e,ok=certify(p,[],[[1]],tolerance=0)
        self.assertFalse(ok); self.assertGreater(e['value'][0],0)
        self.assertTrue(certify(p,[],[[1]],tolerance=1e-12)[2])
        p=prepare('AXIOMAD 2\ninputs 0 0 1\nunary 0 log\nunary 0 exp\noutput 0',[])
        self.assertTrue(certify(p,[],[[Fraction(7,3)]],tolerance=1e-12)[2])

    def test_models(self):
        rng=random.Random(780)
        for name,data in cases():
            model=lower_named(name,data); p=model.prepare(); n=len(model.param_names)
            for _ in range(20):
                x=[rng.uniform(-1,1) for i in range(n)]; d=[rng.uniform(-1,1) for i in range(n)]
                f,g=target_and_gradient(name,data,x)
                h=1e-5
                gp=target_and_gradient(name,data,[a+h*b for a,b in zip(x,d)])[1]
                gm=target_and_gradient(name,data,[a-h*b for a,b in zip(x,d)])[1]
                out=p.run(x,[[1]],d,checkpoint=13)
                self.assertVectorClose(out.value,[f]); self.assertVectorClose(out.gradient,g)
                self.assertVectorClose(out.jvp,[sum(a*b for a,b in zip(g,d))])
                self.assertVectorClose(out.hvp,[(a-b)/(2*h) for a,b in zip(gp,gm)],1e-6)

if __name__=='__main__': unittest.main()
