"""MIR tests with real stanc3 outputs, no model-specific hash selection."""
import math
from pathlib import Path
import random
import unittest

from axiomad_v2 import InvalidProgram, DomainError
from stan_mir import lower_mir, sexp
from stan_subset import lower_named
from test_runtime import cases, target_and_gradient

MIR = Path(__file__).parent / "fixtures" / "mir"
GENERIC = {"N": 3, "y": [1., 2., 3.], "X": [[1., 2.], [3., 4.], [5., 6.]]}


def models():
    yield from cases()
    yield "generic", GENERIC


def analytic_generic(d,p):
    b, z, shift = p[:2], p[2], p[3]
    sigma = math.exp(z); s2 = sigma*sigma
    r = [y-(sum(a*c for a,c in zip(x,b))+shift) for y,x in zip(d['y'],d['X'])]
    value = -sum(x*x for x in b)/2 - math.log1p(s2/4) - sum(x*x for x in r)/(2*s2) - (d['N']-1)*z - shift*shift/2
    g = [-b[j]+sum(x[j]*v for x,v in zip(d['X'],r))/s2 for j in range(2)]
    g += [-2*s2/(4+s2)+sum(x*x for x in r)/s2-d['N']+1, sum(r)/s2-shift]
    return value,g


class MIRTests(unittest.TestCase):
    def test_four_models(self):
        rng=random.Random(921)
        for name,data in models():
            model=lower_mir((MIR/(name+'.sexp')).read_text(),data); p=model.prepare(); n=len(model.param_names)
            analytic=analytic_generic if name=='generic' else lambda d,x:target_and_gradient(name,d,x)
            reference=None if name=='generic' else lower_named(name,data).prepare()
            constant=None
            for _ in range(20):
                x=[rng.uniform(-1,1) for _ in range(n)]; d=[rng.uniform(-1,1) for _ in range(n)]
                f,g=analytic(data,x); r=p.run(x,[[1]],d,checkpoint=7)
                if constant is None: constant=r.value[0]-f
                self.assertAlmostEqual(r.value[0]-f,constant,places=9)
                for a,b in zip(r.gradient,g,strict=True): self.assertAlmostEqual(a,b,places=9)
                self.assertAlmostEqual(r.jvp[0],sum(a*b for a,b in zip(g,d)),places=9)
                if reference is not None:
                    v=reference.run(x,[[1]],d)
                    for field in ('gradient','hvp','jvp'):
                        for a,b in zip(getattr(r,field),getattr(v,field),strict=True):
                            self.assertTrue(math.isclose(a,b,abs_tol=1e-8,rel_tol=1e-9),(name,field,a,b))
                else:
                    h=1e-5; gp=analytic(data,[a+h*b for a,b in zip(x,d)])[1]; gm=analytic(data,[a-h*b for a,b in zip(x,d)])[1]
                    for a,b,c in zip(r.hvp,gp,gm,strict=True): self.assertTrue(math.isclose(a,(b-c)/(2*h),abs_tol=1e-6,rel_tol=1e-6))

    def test_reject_unsupported(self):
        t=(MIR/'generic.sexp').read_text()
        for bad in (t.replace('normal_lpdf','student_t_lpdf'),t.replace('TargetPE','For'),t.replace('out_trans Identity','out_trans Unsupported'),t.replace('prepare_data','unknown_field'),t+'()',t[:-10], '(' * 200 + ')' * 200):
            with self.assertRaises(InvalidProgram): lower_mir(bad,GENERIC)
        for data in ({**GENERIC,'N':0},{**GENERIC,'N':4},{**GENERIC,'N':True},{**GENERIC,'X':[[1.,2.]]*2},{**GENERIC,'y':[1.,2.,float('nan')]}):
            with self.assertRaises((InvalidProgram,DomainError)): lower_mir(t,data)
        self.assertEqual(sexp('(a (b c))'), ['a',['b','c']])

    def test_domain_guards(self):
        t=(MIR/'eight_schools_centered.sexp').read_text(); d=cases()[0][1]
        with self.assertRaises(InvalidProgram): lower_mir(t,{**d,'sigma':[-1.]*8})
        p=lower_mir(t,{**d,'sigma':[0.]*8}).prepare()
        with self.assertRaises(DomainError): p.run([0.]*10,[[1]])

    def test_density_not_accepted_as_arbitrary_subexpression(self):
        # Dropping normalizing constants is safe only for additive target contributions.
        from stan_mir import Compiler, record, pattern
        tree=sexp((MIR/'generic.sexp').read_text()); c=Compiler(tree,GENERIC)
        def targets(nodes):
            for st in nodes:
                p=pattern(st)
                if p[0]=='TargetPE': yield p[1]
                elif p[0]=='Block': yield from targets(p[1])
        e=next(e for e in targets(record(tree)['log_prob']) if pattern(e)[0]=='FunApp' and pattern(e)[1][1]=='normal_lpdf')
        with self.assertRaises(InvalidProgram): c.expression(e)


if __name__=='__main__': unittest.main()
