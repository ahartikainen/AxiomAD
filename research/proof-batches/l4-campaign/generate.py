#!/usr/bin/env python3
"""Deterministically emit independently stated exact-real local jet problems.

This is an exploratory reference campaign, not a native certificate. Each case
names the operation and actual formula/branch. Opaque log-normalizer functions
have explicit primitive derivative premises; those premises remain to be
established by provider contracts. Discrete data and recurrence indices are
fixed, never silently differentiated. No sorry or proof axioms are generated.
"""
from __future__ import annotations
import ast
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'research/proof-batches'
OUT = BASE / 'l4-campaign-jets'
NS = 'AxiomADBatch.CampaignJets'

# Expressions are small immutable trees. The reference formula and the
# derivative target are printed explicitly in each independent Lean file.
def expr(s):
    def walk(n):
        if isinstance(n, ast.Name): return ('v', n.id)
        if isinstance(n, ast.Constant) and type(n.value) is int: return ('n', n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub): return neg(walk(n.operand))
        if isinstance(n, ast.BinOp):
            a, b = walk(n.left), walk(n.right)
            if isinstance(n.op, ast.Pow):
                assert b[0] == 'n' and 0 <= b[1] <= 6
                out = N(1)
                for _ in range(b[1]): out = mul(out,a)
                return out
            return {ast.Add:add,ast.Sub:sub,ast.Mult:mul,ast.Div:div}[type(n.op)](a,b)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and len(n.args)==1:
            return (n.func.id,walk(n.args[0]))
        raise ValueError(ast.dump(n))
    return walk(ast.parse(s,mode='eval').body)
def N(i): return ('n',i)
def V(s): return ('v',s)
def neg(a):
    if a[0]=='n': return N(-a[1])
    if a[0]=='neg': return a[1]
    return ('neg',a)
def add(a,b):
    if a==N(0): return b
    if b==N(0): return a
    return ('add',a,b)
def sub(a,b):
    if b==N(0): return a
    if a==N(0): return neg(b)
    if a==b:return N(0)
    return ('sub',a,b)
def mul(a,b):
    if a==N(0) or b==N(0):return N(0)
    if a==N(1):return b
    if b==N(1):return a
    return ('mul',a,b)
def div(a,b):
    if a==N(0):return N(0)
    if b==N(1):return a
    return ('div',a,b)
def sq(a):return mul(a,a)
def children(e):return e[1:] if e[0] not in ('n','v') else ()
def variables(e):
    if e[0]=='v':return {e[1]}
    return set().union(*(variables(a) for a in children(e)))
def contains(e, names):return bool(variables(e)&set(names))
def nodes(e):
    yield e
    for a in children(e):yield from nodes(a)

def diff(e, slopes):
    k=e[0]
    if k=='n':return N(0)
    if k=='v':return slopes.get(e[1],N(0))
    a=e[1]; da=diff(a,slopes)
    if k=='neg':return neg(da)
    if k in ('add','sub','mul','div'):
        b=e[2];db=diff(b,slopes)
        if k=='add':return add(da,db)
        if k=='sub':return sub(da,db)
        if k=='mul':return add(mul(da,b),mul(a,db))
        return div(sub(mul(da,b),mul(a,db)),sq(b))
    if k=='exp':return mul(e,da)
    if k=='log':return div(da,a)
    if k=='sqrt':return div(da,mul(N(2),e))
    if k=='sin':return mul(('cos',a),da)
    if k=='cos':return mul(neg(('sin',a)),da)
    if k=='atan':return mul(div(N(1),add(N(1),sq(a))),da)
    if k=='asin':return mul(div(N(1),('sqrt',sub(N(1),sq(a)))),da)
    if k=='acos':return mul(neg(div(N(1),('sqrt',sub(N(1),sq(a))))),da)
    if k in ('lg','lg1'):return mul(('lg1' if k=='lg' else 'lg2',a),da)
    raise ValueError(k)

def lean(e, names=None):
    names=names or {}; k=e[0]
    if k=='n':return str(e[1]) if e[1]>=0 else f'({e[1]})'
    if k=='v':return names.get(e[1],e[1])
    a=lean(e[1],names)
    if k=='neg':return f'(-{a})'
    if k in ('add','sub','mul','div'):
        return f'({a} '+dict(add='+',sub='-',mul='*',div='/')[k]+f' {lean(e[2],names)})'
    name={'exp':'Real.exp','log':'Real.log','sqrt':'Real.sqrt','sin':'Real.sin','cos':'Real.cos','atan':'Real.arctan','asin':'Real.arcsin','acos':'Real.arccos'}.get(k,k)
    return f'({name} {a})'

# Explicit domain assumptions include every log/sqrt/division in the original
# expression and the differentiated score. Positive domains are intentionally
# conservative for the real kernels; endpoint semantics are separate tasks.
class Derivation:
    def __init__(self, base, slopes, point, line):
        self.base=base; self.slopes=slopes; self.point=point; self.line=line
        self.assumptions={};self.proofs={};self.lines=[]
        self.names={v:(f'({v} + qparam * d_{v})' if line else 'qparam') for v in slopes}
    def need(self, condition):
        if condition not in self.assumptions:self.assumptions[condition]='dom'+str(len(self.assumptions))
        return self.assumptions[condition]
    def positive(self,e):
        if e[0]=='n' and e[1]>0:return f'(show 0 < ({lean(e)} : ℝ) from by norm_num)'
        return self.need(f'0 < ({lean(e)} : ℝ)')
    def nonzero(self,e):
        # Avoid vacuous constant premises and provide direct proofs for obvious
        # positive expressions. For other cases retain a mathematical domain guard.
        if e[0]=='n' and e[1]!=0:return f'(show ({lean(e)} : ℝ) ≠ 0 from by norm_num)'
        if e[0]=='exp':return f'(Real.exp_ne_zero {lean(e[1])})'
        if e[0]=='sqrt':return f'(ne_of_gt (Real.sqrt_pos.2 {self.positive(e[1])}))'
        if e[0]=='mul':return f'(mul_ne_zero {self.nonzero(e[1])} {self.nonzero(e[2])})'
        return self.need(f'({lean(e)} : ℝ) ≠ 0')
    def domains(self,e):
        for a in nodes(e):
            k=a[0]
            if k in ('log','sqrt','lg','lg1','lg2'):self.positive(a[1])
            elif k=='div':self.nonzero(a[2])
            elif k in ('asin','acos'):
                self.need(f'(-1 : ℝ) < {lean(a[1])}');self.need(f'({lean(a[1])} : ℝ) < 1')
    def guard(self,proof):
        return f'(by simpa only [zero_mul, add_zero] using {proof})' if self.line else proof
    def prove(self,e):
        if e in self.proofs:return self.proofs[e]
        k=e[0]; de=diff(e,self.slopes)
        if not contains(e,self.slopes):rhs=f'hasDerivAt_const ({self.point} : ℝ) ({lean(e)} : ℝ)'
        elif k=='v':
            rhs=(f'(hasDerivAt_const (0:ℝ) {e[1]}).add ((hasDerivAt_id (0:ℝ)).mul_const d_{e[1]})' if self.line else f'hasDerivAt_id {self.point}')
        else:
            a=e[1];ha=self.prove(a)
            if k=='neg':rhs=f'{ha}.fun_neg'
            elif k in ('add','sub','mul','div'):
                b=e[2];hb=self.prove(b)
                rhs=f'{ha}.fun_{k} {hb}'
                if k=='div':rhs+=f' {self.guard(self.nonzero(b))}'
            elif k in ('exp','sin','cos'):rhs=f'{ha}.{k}'
            elif k=='atan':rhs=f'{ha}.arctan'
            elif k in ('log','sqrt'):rhs=f'{ha}.{k} {self.guard("(ne_of_gt "+self.positive(a)+")")}'
            elif k in ('asin','acos'):
                lo=self.need(f'(-1 : ℝ) < {lean(a)}');hi=self.need(f'({lean(a)} : ℝ) < 1')
                method='arcsin' if k=='asin' else 'arccos'
                h1=self.guard(f'(ne_of_gt {lo})');h2=self.guard(f'(ne_of_lt {hi})')
                rhs=f'(Real.hasDerivAt_{method} {h1} {h2}).comp ({self.point}:ℝ) {ha}'
            elif k in ('lg','lg1'):
                nxt='lg1' if k=='lg' else 'lg2'
                h=self.need(f'HasDerivAt {k} ({nxt} {lean(a)}) {lean(a)}')
                # Explicit function-value at the base point, not at an unrelated input.
                if self.line:
                    rhs=f'{h}.comp_of_eq (x := (0:ℝ)) {ha} (by simp [zero_mul, add_zero])'
                else:
                    rhs=f'{h}.comp ({self.point}:ℝ) {ha}'
            else:raise ValueError(k)
        h=f'jet{len(self.proofs)}';self.proofs[e]=h
        # Convert only the derivative scalar; function equality is definitional
        # for pointwise operations. ring resolves multiplication ordering etc.
        self.lines.append(f'have {h} : HasDerivAt (fun qparam : ℝ => {lean(e,self.names)}) ({lean(de)} : ℝ) ({self.point} : ℝ) := by\n  first\n  | exact {rhs}\n  | simpa only [zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, sub_zero, zero_sub, neg_zero, zero_div, div_one, sub_self, pow_two] using ({rhs})\n  | convert ({rhs}) using 1 <;> (first | rfl | ring)')
        return h

CASES=[]
def case(key,labels,active,formula,*,fixed='',domain=(),note='',skip=()):
    f=expr(formula); active=active.split(); fixed=fixed.split()
    assert variables(f)==set(active+fixed),(key,variables(f),active,fixed)
    CASES.append(dict(key=key,labels=labels.split(),active=active,fixed=fixed,formula=formula,domain=domain,note=note,skip=skip))

# Exact-real elementary reference branches. Reuse earlier proofs for plain
# neg/add/square/reciprocal and existing sigmoid/softplus identities rather than
# creating aliases. Transcendental implementations still need provider proofs.
case('exponential-base2','exp2','x','exp(log(2)*x)')
case('logarithm-base2','log2','x','log(x)/log(2)')
case('logarithm-base10','log10','x','log(x)/log(10)')
case('exponential-minus-one','expm1','x','exp(x)-1')
case('log-one-plus','log1p','x','log(1+x)')
case('log-one-minus-exp','log1m_exp','x','log(1-exp(x))',domain=('x < 0',))
case('log-one-minus-sigmoid','log1m_inv_logit','x','-log(1+exp(x))')
case('log-sigmoid','log_inv_logit','x','-log(1+exp(-x))')
case('logit','logit','x','log(x)-log(1-x)',domain=('0 < x','x < 1'))
case('complementary-loglog','cloglog','x','log(-log(1-x))',domain=('0 < x','x < 1'))
case('inverse-cloglog','inv_cloglog','x','1-exp(-exp(x))')
case('inverse-sqrt','inv_sqrt','x','1/sqrt(x)',domain=('0 < x',))
case('sine','sin','x','sin(x)')
case('cosine','cos','x','cos(x)')
case('tangent','tan','x','sin(x)/cos(x)',note='Real tangent chart, excludes poles.')
case('sinh','sinh','x','(exp(x)-exp(-x))/2')
case('cosh','cosh','x','(exp(x)+exp(-x))/2')
case('tanh','tanh','x','(exp(x)-exp(-x))/(exp(x)+exp(-x))')
case('asinh','asinh','x','log(x+sqrt(x*x+1))',note='Independent exact real logarithmic formula.')
case('acosh','acosh','x','log(x+sqrt(x*x-1))',domain=('1 < x',))
case('atanh','atanh','x','(log(1+x)-log(1-x))/2',domain=('(-1:ℝ)<x','x<1'))
case('arctan','atan','x','atan(x)')
case('arcsin','asin','x','asin(x)',domain=('(-1:ℝ)<x','x<1'))
case('arccos','acos','x','acos(x)',domain=('(-1:ℝ)<x','x<1'))
# Joint elementary jets, including mixed partials and arbitrary HVP seeds.
case('power-positive-base','Pow__ pow','a b','exp(b*log(a))',domain=('0<a',))
case('log-multiply','lmultiply','a b','a*log(b)',domain=('0<b',))
case('hypot-away-origin','hypot','a b','sqrt(a*a+b*b)',domain=('0<a*a+b*b',))
case('atan2-right-chart','atan2','a b','atan(a/b)',domain=('0<b',),note='Right half-plane chart; other quadrants/branch-cut obligations remain.')
case('log-difference-exp','log_diff_exp','a b','log(exp(a)-exp(b))',domain=('b<a',))
case('log-mixture','log_mix','p a b','log(p*exp(a)+(1-p)*exp(b))',domain=('0<p','p<1'))
case('logsumexp-three','log_sum_exp','a b c','log(exp(a)+exp(b)+exp(c))',note='Three-component local reference; generic finite-vector reduction separately required.')
case('softmax-three-coordinate','softmax','a b c','exp(a)/(exp(a)+exp(b)+exp(c))',note='One coordinate; permutation and arbitrary vector width separately required.')
case('log1pmx','log1p','x','log(1+x)-x',domain=('(-1:ℝ)<x',),note='Cancellation-sensitive provider subexpression.')
# Distribution log densities. Constants independent of active coordinates are
# omitted; lg is the log-Gamma reference primitive with explicit local jet
# assumptions, NOT the unverified native approximation.
case('normal-joint','normal_lpdf','x mu s','-log(s)-(x-mu)*(x-mu)/(2*s*s)',domain=('0<s',),skip=('d-x','d-mu','d-s','h-mu-mu','h-s-s'),note='Up to fixed additive normalizing constant; joint and mixed derivatives.')
case('normal-glm-two-coeff','normal_id_glm_lpdf','a b c s','-log(s)-(y-a-b*u-c*v)*(y-a-b*u-c*v)/(2*s*s)',fixed='y u v',domain=('0<s',),note='One observation, fixed two-column design; finite reduction still separate.')
case('cauchy-joint','cauchy_lpdf','x mu s','-log(s)-log(1+((x-mu)/s)**2)',domain=('0<s',),skip=('d-mu','h-mu-mu'))
case('lognormal-joint','lognormal_lpdf','x mu s','-log(x)-log(s)-(log(x)-mu)**2/(2*s*s)',domain=('0<x','0<s'))
case('logistic-joint','logistic_lpdf','x mu s','-log(s)-(x-mu)/s-2*log(1+exp(-(x-mu)/s))',domain=('0<s',))
case('laplace-positive-branch','double_exponential_lpdf','x mu s','-log(s)-(x-mu)/s',domain=('0<s','mu<x'),note='Smooth positive branch; negative branch and cusp policy remain.')
case('laplace-negative-branch','double_exponential_lpdf','x mu s','-log(s)+(x-mu)/s',domain=('0<s','x<mu'),note='Smooth negative branch; cusp policy remains.')
case('exponential-joint','exponential_lpdf','x r','log(r)-r*x',domain=('0<r','0<x'),skip=('d-r',))
case('uniform-interior','uniform_lpdf','a b','-log(b-a)',domain=('a<b',),note='Interior observation fixed in support; support boundaries separate.')
case('weibull-joint','weibull_lpdf','x a s','log(a)-log(s)+(a-1)*log(x/s)-exp(a*log(x/s))',domain=('0<x','0<a','0<s'))
case('gamma-joint','gamma_lpdf','a r x','a*log(r)+(a-1)*log(x)-r*x-lg(a)',domain=('0<a','0<r','0<x'),skip=('d-r','h-r-r'),note='Conditional on exact log-Gamma primitive jet, not native Stirling error.')
case('beta-joint','beta_lpdf','a b x','(a-1)*log(x)+(b-1)*log(1-x)+lg(a+b)-lg(a)-lg(b)',domain=('0<a','0<b','0<x','x<1'),skip=('d-x',),note='Conditional on exact log-Gamma primitive jet.')
case('inverse-gamma-joint','inv_gamma_lpdf','a b x','a*log(b)-(a+1)*log(x)-b/x-lg(a)',domain=('0<a','0<b','0<x'),note='Conditional on exact log-Gamma primitive jet.')
case('student-joint','student_t_lpdf','x mu s nu','lg((nu+1)/2)-lg(nu/2)-log(nu)/2-log(s)-(nu+1)/2*log(1+((x-mu)/s)**2/nu)',domain=('0<nu','0<s'),note='Conditional log-Gamma normalization; fixed additive constant omitted.')
case('bernoulli-probability','bernoulli_lpmf','p','y*log(p)+(1-y)*log(1-p)',fixed='y',domain=('0<p','p<1','y=0 ∨ y=1'))
case('binomial-probability','binomial_lpmf','p','k*log(p)+(n-k)*log(1-p)',fixed='k n',domain=('0<p','p<1','0≤k','k≤n'),note='Counts fixed; combinatorial constant omitted.')
case('binomial-logit','binomial_logit_lpmf','eta','k*eta-n*log(1+exp(eta))',fixed='k n',domain=('0≤k','k≤n'))
case('bernoulli-logit-glm-two','bernoulli_logit_glm_lpmf','a b c','y*(a+b*u+c*v)-log(1+exp(a+b*u+c*v))',fixed='y u v',domain=('y=0 ∨ y=1',))
case('poisson-log-glm-two','poisson_log_glm_lpmf','a b c','k*(a+b*u+c*v)-exp(a+b*u+c*v)',fixed='k u v',domain=('0≤k',))
case('negative-binomial2','neg_binomial_2_lpmf','mu phi','lg(k+phi)-lg(phi)+phi*(log(phi)-log(phi+mu))+k*(log(mu)-log(phi+mu))',fixed='k',domain=('0<mu','0<phi','0≤k'),note='Conditional log-Gamma jet; fixed log-factorial omitted.')
case('categorical-logit-three','categorical_logit_lpmf','a b c','a-log(exp(a)+exp(b)+exp(c))',note='Selected first category, three logits; full finite-category selection separate.')
case('categorical-probability-two-logit','categorical_lpmf','a b','log(a/(a+b))',domain=('0<a','0<b'),note='Positive unnormalized two weights normalized before categorical evaluation.')
case('dirichlet-two-shape','dirichlet_lpdf','a b x','lg(a+b)-lg(a)-lg(b)+(a-1)*log(x)+(b-1)*log(1-x)',domain=('0<a','0<b','0<x','x<1'),note='Same two-category expression as beta: shared theorem, not emitted separately.',skip=('all',))
case('dirichlet-three-simplex','dirichlet_lpdf','a b c x y','lg(a+b+c)-lg(a)-lg(b)-lg(c)+(a-1)*log(x)+(b-1)*log(y)+(c-1)*log(1-x-y)',domain=('0<a','0<b','0<c','0<x','0<y','x+y<1'),note='Three-category simplex interior chart; conditional log-Gamma jet.')
# Structured factorizations and covariance. Small exact local steps rather
# than claim arbitrary-dimensional factorization or native rounding.
case('cholesky-first-pivot','cholesky_decompose','a','sqrt(a)',domain=('0<a',),skip=('all',),note='Covered by scalar sqrt reference, do not duplicate.')
case('cholesky-offdiagonal','cholesky_decompose','a b','b/sqrt(a)',domain=('0<a',),note='2x2 leading-column update.')
case('cholesky-second-pivot','cholesky_decompose','a b c','sqrt(c-b*b/a)',domain=('0<a','0<c-b*b/a'),note='2x2 Schur complement pivot; positive definite branch.')
case('eigenvalue-symmetric2-plus','eigenvalues_sym','a b c','(a+c+sqrt((a-c)*(a-c)+4*b*b))/2',domain=('0<(a-c)*(a-c)+4*b*b',),note='Distinct eigenvalue branch, 2x2 only.')
case('eigenvalue-symmetric2-minus','eigenvalues_sym','a b c','(a+c-sqrt((a-c)*(a-c)+4*b*b))/2',domain=('0<(a-c)*(a-c)+4*b*b',),note='Distinct eigenvalue branch, 2x2 only.')
case('gp-exp-quad-one-coordinate','gp_exp_quad_cov','a l x y','a*a*exp(-(x-y)*(x-y)/(2*l*l))',domain=('0<l','0<a'),note='One-dimensional pairwise covariance; general dimensions require sum.')
case('multi-normal-cholesky-two','multi_normal_cholesky_lpdf','a b c x y','-log(a)-log(c)-((x/a)**2+((y-b*x/a)/c)**2)/2',domain=('0<a','0<c'),note='2D centered residuals with lower triangular factor.')
case('multi-normal-covariance-two','multi_normal_lpdf','a b c x y','-log(a*c-b*b)/2-(c*x*x-2*b*x*y+a*y*y)/(2*(a*c-b*b))',domain=('0<a','0<a*c-b*b'),note='2D SPD covariance; independent determinant/quadratic form.')
case('lkj-cholesky-coordinate','lkj_corr_cholesky_lpdf','eta d','(2*eta+k)*log(d)',fixed='k',domain=('0<eta','0<d'),note='Single diagonal log term, fixed dimension/index coefficient; shape normalizer not included.')
# Special-function algorithm subexpressions, not whole function correctness.
case('gamma-front','gamma_p gamma_q gamma_cdf gamma_lcdf gamma_lccdf','a z','a*log(z)-z-lg(a)',domain=('0<a','0<z'),note='Gamma regularized tail prefactor in log space; no infinite-series claim.')
case('beta-front','beta_inc inc_beta beta_cdf beta_lcdf beta_lccdf','a b x','a*log(x)+b*log(1-x)+lg(a+b)-lg(a)-lg(b)',domain=('0<a','0<b','0<x','x<1'),note='Beta regularized tail prefactor; conditional normalization.')
case('gamma-series-step','gamma_p gamma_q','term a z','term*z/(a+n+1)',fixed='n',domain=('0<a','0≤n','0<z'),note='One recurrence multiplier with active shape and threshold.')
case('beta-series-step','beta_inc inc_beta','term a b x','term*(a+n)*(1-b+n)*x/((a+n+1)*(n+1))',fixed='n',domain=('0<a','0<b','0<x','x<1','0≤n'),note='Power-series recurrence of incomplete beta, mathematical reference; concrete provider may use alternative recurrence.')
case('hypergeom-series-step','hypergeometric_2F1','term a b c z','term*(a+n)*(b+n)*z/((c+n)*(n+1))',fixed='n',domain=('0<c','0≤n'),note='Parameter sensitivities exploratory; current public provider has fixed a,b,c.')
case('bessel-j-series-step','bessel_first_kind','term x','-term*x*x/(4*(n+1)*(k+n+1))',fixed='n k',domain=('0≤n','0≤k'),note='Integer-order power-series recurrence.')
case('bessel-i-series-step','modified_bessel_first_kind','term x','term*x*x/(4*(n+1)*(k+n+1))',fixed='n k',domain=('0≤n','0≤k'),note='Integer-order modified Bessel I recurrence.')
case('bessel-k-integrand','modified_bessel_second_kind','a x t','exp(-x*(exp(t)+exp(-t))/2)*(exp(a*t)+exp(-a*t))/2',domain=('0<x','0≤t'),note='Integral integrand jets only; improper integral and quadrature error remain.')
case('owen-integrand','owens_t','h t','exp(-h*h*(1+t*t)/2)/(1+t*t)',note='Integrand excluding fixed 2*pi factor, not derivative under integral.')
case('gaussian-density-location-scale','Phi normal_cdf normal_lcdf normal_lccdf erf erfc','x mu s','exp(-(x-mu)*(x-mu)/(2*s*s))/s',domain=('0<s',),note='Density without fixed sqrt(2*pi), CDF bridge/integration separate.')
case('lambert-forward','lambert_w0 lambert_wm1','w','w*exp(w)',skip=('d-w','h-w-w'),note='Existing forward derivatives; inverse branch theorem still needed.')
case('lambert-inverse-slope-chart','lambert_w0 lambert_wm1','w','1/(exp(w)*(1+w))',domain=('w≠-1',),note='Differentiate reciprocal slope w.r.t. w; multiply by dw/dx for inverse curvature.')
case('gaussian-inverse-slope-chart','inv_Phi inv_erfc','z','exp(z*z/2)',note='Inverse density slope without fixed scale; requires inverse theorem for quantile.')
case('log-gamma-shift-correction','lgamma gamma tgamma digamma trigamma polygamma','x','log(x)',domain=('0<x',),note='One recurrence correction; gamma recurrence and asymptotic remainder separate.')
# Independent reference compression / ordered summation intermediates.
case('weighted-variance-two','sd mean','a b p','p*(1-p)*(a-b)*(a-b)',domain=('0≤p','p≤1'),note='Two-point population variance with normalized weights; generic reduction separate.')
case('two-point-stddev','sd','a b','sqrt((a-b)*(a-b)/2)',domain=('a≠b',),note='Two-point sample standard deviation away from zero variance.')
case('normal-qr-residual','normal_id_glm_lpdf','a b s','-log(s)-(r11*a+r12*b-y)*(r11*a+r12*b-y)/(2*s*s)',fixed='r11 r12 y',domain=('0<s',),note='One compressed triangular row; full QR and residual constant separate.')
case('rk45-first-stage-state','integrate_ode_rk45','x h k1','x+h*k1/5',note='Dormand-Prince first intermediate stage, independent reference; stage evaluation and full method remain.')
case('rk45-third-stage-state','integrate_ode_rk45','x h k1 k2','x+h*(3*k1/40+9*k2/40)',note='Dormand-Prince third-stage state; stage evaluation and full method remain.')
case('bdf-linear-step','integrate_ode_bdf','x h a','x/(1-h*a)',domain=('1-h*a≠0',),note='One implicit Euler/BDF1 linear step, not general BDF solver.')
case('quadrature-simpson-weighted','integrate_1d','a b c h','h*(a+4*b+c)/6',note='One Simpson panel weight/step derivative; integrand sampling and truncation separate.')

# Additional independent charts for previously uncovered operation labels.
case('eigenvector-symmetric2-first','eigenvectors_sym','a b c','b/sqrt(b*b+((c-a+sqrt((a-c)*(a-c)+4*b*b))/2)**2)',domain=('b≠0',),note='One normalized eigenvector component for the larger eigenvalue in the nonzero off-diagonal chart; sign/basis and degeneracy separate.')
case('eigenvector-symmetric2-second','eigenvectors_sym','a b c','((c-a+sqrt((a-c)*(a-c)+4*b*b))/2)/sqrt(b*b+((c-a+sqrt((a-c)*(a-c)+4*b*b))/2)**2)',domain=('b≠0',),note='Second normalized component of the same eigenvector chart.')
case('student-tail-beta-chart','student_t_lccdf','x mu s nu','nu/(nu+((x-mu)/s)**2)',domain=('0<s','0<nu','mu<x'),note='Positive standardized threshold chart for the regularized beta upper tail; beta value/normalizer and inverse chart separate.')
case('quadratic-diagonal-offentry','quad_form_diag','a di dj','di*a*dj',note='Off-diagonal coordinate of D*A*D; two active diagonal weights.')
case('quadratic-diagonal-selfentry','quad_form_diag','a di','di*a*di',note='Diagonal coordinate with two occurrences of the same active weight.')
case('diagonal-row-scale','diag_pre_multiply','d a','d*a',skip=('h-d-d','h-a-a'),note='One output entry, shared row weight; full row contraction separate.')
case('triangular-gram-two-terms','multiply_lower_tri_self_transpose','a b c d','a*c+b*d',note='Two included entries of a lower-triangular Gram product, mask and general finite sums separate.')
case('ordered-product-three','prod','a b c','a*b*c',note='Three active factors, including zero factors; no division-by-factor premise.')
case('mean-square-two','dot_self','a b','a*a+b*b',note='Two-coordinate quadratic reference, general finite reduction separate.')
case('bernoulli-logit-single','bernoulli_logit_lpmf','eta','y*eta-log(1+exp(eta))',fixed='y',domain=('y=0 ∨ y=1',),note='Binary logit mass; stable implementation and numerical bound separate.')
case('poisson-rate-density','poisson_lpmf','r','k*log(r)-r',fixed='k',domain=('0<r','0≤k'),skip=('d-r',),note='Positive-rate curvature; earlier score proof reused. Zero-rate policy separate.')
case('standard-normal-density','std_normal_lpdf','x','-x*x/2',note='Standard normal log-density up to fixed additive constant.')

IMPORTS='''import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
'''
HEADER='''set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
-- Intentional ordered tactic fallbacks; kernel and axiom checks remain strict.
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
'''

def emit():
    OUT.mkdir(exist_ok=True)
    problems=[]; index=[]
    for c in CASES:
        if 'all' in c['skip']:continue
        f=expr(c['formula']); active=c['active']; fixed=c['fixed']; partial={v:diff(f,{v:N(1)}) for v in active}
        requests=[]
        for v in active:requests.append(('d-'+v, f, {v:N(1)},False,'coordinate_gradient'))
        for i,v in enumerate(active):
            for w in active[i:]:requests.append(('h-'+v+'-'+w,partial[v],{w:N(1)},False,'ordered_hessian_entry'))
        if len(active)>1:
            slopes={v:V('d_'+v) for v in active}
            requests.append(('jvp',f,slopes,True,'joint_directional_derivative'))
            for v in active:requests.append(('hvp-'+v,partial[v],slopes,True,'joint_directional_score_derivative'))
        for suffix,source,slopes,line,role in requests:
            if suffix in c['skip']:continue
            point='0' if line else next(iter(slopes))
            d=Derivation(f,slopes,point,line)
            for constraint in c['domain']:d.need(constraint)
            d.domains(f);d.domains(source)
            result=d.prove(source)
            derivative=diff(source,slopes)
            # Keep mathematical base-point expressions explicit, rather than
            # hide the derivative target behind the differentiation function.
            pid='campaign-'+c['key']+'-'+suffix
            name=pid.replace('-','_');module='Campaign'+''.join(x.title() for x in (c['key']+'-'+suffix).split('-'))
            names=' '.join(active+fixed+(['d_'+v for v in active] if line else []))
            bind=f'({names} : ℝ)'
            if any(n[0] in ('lg','lg1','lg2') for n in nodes(f)):
                bind+=' (lg lg1 lg2 : ℝ → ℝ)'
            bind+=''.join(f' ({h} : {cond})' for cond,h in d.assumptions.items())
            statement=f'theorem {name} {bind} :\n    HasDerivAt (fun qparam : ℝ => {lean(source,d.names)}) ({lean(derivative)} : ℝ) ({point} : ℝ) := by\n  {{{{PROOF}}}}\n'
            imports=IMPORTS
            kinds={n[0] for n in nodes(f)} | {n[0] for n in nodes(source)}
            if not (kinds & {'asin','acos'}): imports=imports.replace('import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv\n','')
            if not (kinds & {'atan'}): imports=imports.replace('import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv\n','')
            if kinds & {'sin','cos'}: imports+='import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv\n'
            if 'sqrt' not in kinds: imports=imports.replace('import Mathlib.Analysis.SpecialFunctions.Sqrt\n','')
            if 'log' not in kinds: imports=imports.replace('import Mathlib.Analysis.SpecialFunctions.Log.Deriv\n','')
            if 'exp' not in kinds: imports=imports.replace('import Mathlib.Analysis.SpecialFunctions.ExpDeriv\n','')
            template=imports+'\n/-! '+c['key']+'. '+c['note']+' Exact-real local reference, exploratory only. -/\nnamespace '+NS+'\n'+HEADER+'\n'+statement+'\nend '+NS+'\n'
            path=OUT/(module+'.lean.in');path.write_text(template)
            tactics='\n'.join(d.lines)+f'\nexact {result}'
            problems.append(dict(id=pid,group='180-master-reference-jets',module=module,theorems=[NS+'.'+name],template=path.relative_to(ROOT).as_posix(),depends_on=[],timeout_seconds=300,candidates=[dict(id='explicit-chain',tactics=tactics)]))
            index.append(dict(id=pid,labels=c['labels'],case=c['key'],role=role,active=c['active'],fixed=c['fixed'],formula=c['formula'],scope='conditional_primitive_jet' if any(n[0] in ('lg','lg1','lg2') for n in nodes(f)) else 'exact_real_local_reference',note=c['note'],work_items=['operation:'+label+':derivatives' for label in c['labels']]))
    assert len({p['id'] for p in problems})==len(problems)
    assert len({p['module'] for p in problems})==len(problems)
    (BASE/'l4-campaign-jets.json').write_text(json.dumps(dict(schema_version=1,batch_id='l4-campaign-jets',description='Exact-real coordinate and joint directional reference jets, not native certification',problems=problems),indent=2,ensure_ascii=False)+'\n')
    (BASE/'l4-campaign-jets-index.json').write_text(json.dumps(dict(schema_version=1,certification='exploratory_only',cases=CASES,targets=index),indent=2,ensure_ascii=False)+'\n')
    print(len(CASES),'formula cases;',len(problems),'new independent Lean targets')

if __name__=='__main__':emit()
