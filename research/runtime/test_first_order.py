"""Parameter-only path versus independent exact and full mixed-mode execution."""
import math
import random
import struct
import unittest
from native import PreparedNative, default_library
from axiomad_v2 import DomainError
from structured_reference import prepare_ideal


@unittest.skipUnless(default_library().is_file(),'build release native library first')
class FirstOrderTests(unittest.TestCase):
    def test_generated_operators(self):
        rng=random.Random(140033);count=0
        for k in range(240):
            # Include all supported matrix storage families, shared active
            # factors, repeated parameter occurrences, and active input paths.
            n=rng.randrange(1,5);choice=lambda:rng.choice(['p:0','p:1,p:0,*','p:2,p:2,+','l:1:2','l:-1:1','d:0'])
            cs=lambda n:' '.join(choice() for _ in range(n))
            kind=k%12
            if kind==0: op=f'mat 0 {n} {n} '+cs(n*n);m=n
            elif kind==1:op=f'diag 0 {n} '+cs(n);m=n
            elif kind==2:op=f'csr 0 {n} {n} {n} '+' '.join(f'{i} {(i+1)%n} {choice()}' for i in range(n));m=n
            elif kind==3:op=f'lowrank 0 {n} {n} 2 '+cs(4*n);m=n
            elif kind==4:n=4;m=4;op='kron 0 2 2 2 2 '+cs(8)
            elif kind==5:op=f'band 0 {n} {n} 1 0 '+cs(2*n-1);m=n
            elif kind==6:op=f'tri 0 {n} upper '+cs(n*(n+1)//2);m=n
            elif kind==7:op=f'block 0 {n} '+('1 1 '*n)+cs(n);m=n
            elif kind==8:n=8;m=8;op='batchmat 0 2 2 2 2 '+cs(4)
            elif kind==9:
                m=n;side=rng.choice(['lower','upper']);co=[]
                for i in range(n):
                    for j in (range(i+1) if side=='lower' else range(i,n)):co.append('p:0' if i==j else choice())
                op=f'trisolve 0 {n} {side} '+ ' '.join(co)
            elif kind==10:m=5;op='gather 0 '+' '.join(str(rng.randrange(n)) for _ in range(m))
            else:m=4;op=f'scatter 0 {m} '+' '.join(str(rng.randrange(m)) for _ in range(n))
            # The first matrix produces active input vectors, even when the
            # subsequent indexed instruction has no coefficients of its own.
            text='\n'.join(['AXIOMAD 3','inputs 1 3 1','mat 0 '+str(n)+' 1 '+cs(n),op,'unary 0 square','add 0 1','sum 0','output 0'])
            params=[rng.choice([.5,1.,2.]),rng.randrange(-5,6)/4,rng.randrange(-5,6)/4];data=[.25]
            oracle=prepare_ideal(text,data)
            with PreparedNative(text,data) as p:
                for x in (.5,1.):
                    v,g=p.log_density_gradient(params,[x]);full=p.run(params,[x]);want=oracle.run(params,[[x]],backend='rational')
                    for a,b,c in zip((v,*g),(*full.value,*full.gradient),(*want.value,*want.gradient),strict=True):
                        self.assertTrue(math.isclose(a,b,abs_tol=1e-9,rel_tol=1e-10),(kind,a,b));self.assertTrue(math.isclose(a,float(c),abs_tol=1e-9,rel_tol=1e-10),(kind,a,c))
                    count+=1
        self.assertEqual(count,480)

    def test_nonlinear_inactive_and_guards(self):
        for op in ('exp','log','inv','neg','square','sigmoid','softplus'):
            text=f'AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 {op}\nunary 2 {op}\nadd 0 1\noutput 0'
            with PreparedNative(text) as p:
                for x in (.25,1.,2.):
                    v,g=p.log_density_gradient([x],[2.]);r=p.run([x],[2.]);self.assertEqual(v,r.value[0]);self.assertEqual(g,r.gradient)
        # A dead invalid operation must still fail; recovery must be safe.
        text='AXIOMAD 3\ninputs 0 1 1\nunary 0 log\nmat 1 1 1 p:0\noutput 0'
        with PreparedNative(text) as p:
            with self.assertRaises(DomainError):p.log_density_gradient([2.],[-1.])
            self.assertEqual(p.log_density_gradient([2.],[1.]),(2.,(1.,)))
        with PreparedNative('AXIOMAD 3\ninputs 0 1 1\noutput 0') as p:self.assertEqual(p.log_density_gradient([4.],[2.]),(2.,(0.,)))


    def test_fixed_dense_cancellation_and_signed_zero(self):
        text = ('AXIOMAD 3\ninputs 6 3 1\nmat 0 3 1 p:0 p:1 p:2\n'
                'mat 0 2 3 d:0 d:1 d:2 d:3 d:4 d:5\nunary 0 square\nsum 0\noutput 0')
        data = [1., 1., 1., -0., 1e-200, -1.]
        # The first row must reduce in order: (1e16 - 1e16) + 1.
        with PreparedNative(text, data) as p:
            for params in ([1e16, -1e16, 1.], [-0., 0., -0.], [1e-200, -1e-200, 1e-200]):
                value, grad = p.log_density_gradient(params)
                full = p.run(params, [1.])
                self.assertEqual(value, full.value[0])
                self.assertEqual(grad, full.gradient)
                if params[0] == 1e16:
                    self.assertEqual(value, 2.)
            value, grad = p.log_density_gradient([-0., 0., -0.])
            self.assertEqual(struct.pack('d', value), struct.pack('d', 0.))

    def test_batched_overflow_and_workspace_recovery(self):
        # Primal is finite at p0=0, but its reverse broadcast accumulation
        # overflows at p1=1e308. The next valid call must not see stale adjoints.
        text = ('AXIOMAD 3\ninputs 0 2 1\nmat 0 1 1 p:0\nmat 1 1 1 p:1\n'
                'broadcast 1 3\nbroadcast 1 3\nmul 1 0\nsum 0\noutput 0')
        with PreparedNative(text) as p:
            self.assertEqual(p.log_density_gradient([2., 3.]), (18., (9., 6.)))
            with self.assertRaises(DomainError):
                p.log_density_gradient([0., 1e308])
            with self.assertRaises(DomainError):
                p.log_density_gradient([1e308, 1e308])
            self.assertEqual(p.log_density_gradient([2., 3.]), (18., (9., 6.)))


if __name__=='__main__':unittest.main()
