"""Absolute target-mode tests using a real stanc3 mixed-notation fixture."""
import math
from pathlib import Path
import unittest
from axiomad_v2 import InvalidProgram, DomainError
from stan_mir import lower_mir

MIR=Path(__file__).parent/'fixtures'/'mir'/'target_modes.sexp'


def expected(mu,y,s,propto):
    norm=-.5*math.log(2*math.pi)
    def normal(y,loc,scale,full):
        return -.5*((y-loc)/scale)**2+(norm-math.log(scale) if full else 0.)
    def lognormal(full):
        # Actual Stan 2.40 includes the universal normalization in BOTH modes.
        return norm-.5*((math.log(y)-mu)/s)**2+(-math.log(s)-math.log(y) if full else 0.)
    z=mu/s
    return (normal(mu,0,s,not propto)+normal(mu,0,s,True)
            +(0. if propto else normal(y,0,s,True))+normal(y,0,s,True)
            +lognormal(not propto)+lognormal(True)
            -math.log1p(z*z)-(math.log(math.pi)+math.log(s) if not propto else 0.)
            -math.log1p(math.exp(z))-math.log1p(math.exp(-z))-(math.log(s) if not propto else 0.))


class TargetModeTests(unittest.TestCase):
    def test_absolute_targets(self):
        t=MIR.read_text();data={'y':1.3,'s':2.1}
        for mode in ('full','proportional','prepared-full'):
            low=lower_mir(t,data,target_mode=mode);self.assertEqual(low.target_mode,mode)
            p=low.prepare()
            for x in (-1.3,-.25,0.,.7,1.8):
                got=p.run([x],[[1.]],[.5]);f=lambda x:expected(x,**data,propto=mode=='proportional')
                self.assertAlmostEqual(got.value[0],f(x),places=12)
                self.assertAlmostEqual(got.gradient[0],(f(x+1e-5)-f(x-1e-5))/2e-5,places=7)
        self.assertEqual(lower_mir(t,data).target_mode,'full')
        with self.assertRaises(InvalidProgram):lower_mir(t,data,target_mode='bad')

    def test_prepared_invalid_constants_and_reuse(self):
        t=MIR.read_text()
        for s in (0.,-1.):
            with self.assertRaises((InvalidProgram,DomainError)):
                lower_mir(t,{'y':1.3,'s':s},target_mode='prepared-full')
        for s in (1.,2.,3.):
            p=lower_mir(t,{'y':1.3,'s':s},target_mode='prepared-full').prepare()
            self.assertAlmostEqual(p.run([.4],[[1.]]).value[0],expected(.4,1.3,s,False),places=12)


if __name__=='__main__':unittest.main()
