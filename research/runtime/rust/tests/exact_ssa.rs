use axiomad_v2::exact_matvec::ActiveWord;
use axiomad_v2::exact_matvec_active_all::exact_matvec_active_all;
use axiomad_v2::exact_matvec_ssa::exact_matvec_ssa_ad;
use axiomad_v2::exact_ssa::{exact_ssa_ad, exact_ssa_forward, Instruction, MAX_NODES};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}
fn p(z: (u64, u64)) -> (f64, f64) {
    (f64::from_bits(z.0), f64::from_bits(z.1))
}
fn n(op: u8, left: usize, right: usize) -> Instruction {
    Instruction { op, left, right }
}

#[test]
fn active_array_order_and_atomic_rejection() {
    let a = [w(2., 3.), w(4., 5.)];
    let x = [w(7., 8.)];
    let seed = [w(1., 2.), w(3., 4.)];
    let out = exact_matvec_active_all(&a, &x, &seed).unwrap();
    assert_eq!(
        out.into_iter().map(p).collect::<Vec<_>>(),
        vec![(14., 37.), (28., 67.), (14., 38.), (7., 22.), (21., 52.)]
    );
    assert!(exact_matvec_active_all(&a, &x, &seed[..1]).is_none());
    assert_eq!(exact_matvec_active_all(&[], &[], &[]), Some(vec![]));
    assert_eq!(exact_matvec_active_all(&[], &x, &[]), Some(vec![(0, 0)]));
    assert_eq!(
        exact_matvec_active_all(&[], &[], &seed),
        Some(vec![(0, 0); 2])
    );
    let zeros = [w(0., 0.); 2];
    let large_x = [w(1., 0.), w(f64::MAX, 0.)];
    // Forward rows and vector pullbacks succeed, only last matrix tangent fails.
    assert!(exact_matvec_active_all(&zeros, &large_x, &[w(0., 2.)]).is_none());
    assert!(exact_matvec_active_all(&[], &vec![w(0., 0.); MAX_NODES + 1], &[]).is_none());
}

#[test]
fn chronological_shared_and_rejecting_graphs() {
    // f = (x*y + x*y)^2 - x, including aliasing at two levels.
    let inputs = [w(2., 3.), w(4., -1.)];
    let code = [n(2, 0, 1), n(0, 2, 2), n(2, 3, 3), n(1, 4, 0)];
    let (trace, adj) = exact_ssa_ad(&inputs, &code).unwrap();
    assert_eq!(p(*trace.last().unwrap()), (254., 637.));
    assert_eq!(p(adj[0]), (255., 256.));
    assert_eq!(p(adj[1]), (128., 352.));
    assert_eq!(p(adj[2]), (64., 80.));
    let (trace, adj) = exact_ssa_ad(&[w(-0., 2.)], &[]).unwrap();
    assert_eq!(p(trace[0]), (0., 2.));
    assert_eq!(p(adj[0]), (1., 0.));
    assert!(exact_ssa_ad(&[], &[]).is_none());
    assert!(exact_ssa_ad(&[], &[n(0, 0, 0)]).is_none());
    assert!(exact_ssa_ad(&inputs, &[n(3, 0, 1)]).is_none());
    assert!(exact_ssa_ad(&inputs, &[n(0, 0, 2)]).is_none());
    assert!(exact_ssa_ad(&inputs, &[n(0, usize::MAX, 0)]).is_none());
    assert!(exact_ssa_ad(&[w(f64::NAN, 0.)], &[]).is_none());
    assert!(exact_ssa_ad(&[w(1., f64::INFINITY)], &[]).is_none());
    assert!(exact_ssa_ad(&[w(2f64.powi(53), 0.), w(1., 0.)], &[n(0, 0, 1)]).is_none());
    assert!(exact_ssa_ad(&vec![w(0., 0.); MAX_NODES + 1], &[]).is_none());
    let large = [w(0., 0.), w(f64::MAX, 0.)];
    let code = [n(2, 0, 1), n(0, 2, 2)];
    assert!(exact_ssa_forward(&large, &code).is_some());
    assert!(exact_ssa_ad(&large, &code).is_none()); // exact forward, overflowing reverse
}

/// Independent forward propagation of value, directional derivative, gradient,
/// and directional gradient, using integer arithmetic, never the reverse sweep.
#[derive(Clone, Debug)]
struct RefJet {
    value: i128,
    dir: i128,
    grad: Vec<i128>,
    hvp: Vec<i128>,
}
impl RefJet {
    fn add(&self, b: &Self, sign: i128) -> Self {
        Self {
            value: self.value + sign * b.value,
            dir: self.dir + sign * b.dir,
            grad: self
                .grad
                .iter()
                .zip(&b.grad)
                .map(|(x, y)| x + sign * y)
                .collect(),
            hvp: self
                .hvp
                .iter()
                .zip(&b.hvp)
                .map(|(x, y)| x + sign * y)
                .collect(),
        }
    }
    fn mul(&self, b: &Self) -> Self {
        Self {
            value: self.value * b.value,
            dir: self.dir * b.value + self.value * b.dir,
            grad: (0..self.grad.len())
                .map(|i| self.grad[i] * b.value + self.value * b.grad[i])
                .collect(),
            hvp: (0..self.grad.len())
                .map(|i| {
                    self.hvp[i] * b.value
                        + self.grad[i] * b.dir
                        + self.dir * b.grad[i]
                        + self.value * b.hvp[i]
                })
                .collect(),
        }
    }
}
fn leaves(v: &[i128], d: &[i128]) -> Vec<RefJet> {
    (0..v.len())
        .map(|i| RefJet {
            value: v[i],
            dir: d[i],
            grad: (0..v.len()).map(|j| i128::from(i == j)).collect(),
            hvp: vec![0; v.len()],
        })
        .collect()
}
fn reference(mut tape: Vec<RefJet>, code: &[Instruction]) -> Vec<RefJet> {
    for node in code {
        let a = &tape[node.left];
        let b = &tape[node.right];
        tape.push(match node.op {
            0 => a.add(b, 1),
            1 => a.add(b, -1),
            2 => a.mul(b),
            _ => unreachable!(),
        });
    }
    tape
}
fn gen(state: &mut u64, m: u64) -> usize {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    ((*state >> 32) % m) as usize
}
fn codegen(state: &mut u64, ninputs: usize) -> Vec<Instruction> {
    (0..8)
        .map(|i| {
            n(
                gen(state, 3) as u8,
                gen(state, (ninputs + i) as u64),
                gen(state, (ninputs + i) as u64),
            )
        })
        .collect()
}
#[test]
fn integer_reference_random_shared_dags() {
    let mut state = 12345;
    for _ in 0..1024 {
        let v = (0..4)
            .map(|_| gen(&mut state, 5) as i128 - 2)
            .collect::<Vec<_>>();
        let d = (0..4)
            .map(|_| gen(&mut state, 5) as i128 - 2)
            .collect::<Vec<_>>();
        let x = v
            .iter()
            .zip(&d)
            .map(|(&v, &d)| w(v as f64, d as f64))
            .collect::<Vec<_>>();
        let code = codegen(&mut state, 4);
        let expected = reference(leaves(&v, &d), &code);
        let (trace, adj) = exact_ssa_ad(&x, &code).unwrap();
        for (pair, r) in trace.into_iter().zip(&expected) {
            assert_eq!(p(pair), (r.value as f64, r.dir as f64));
        }
        let r = expected.last().unwrap();
        for i in 0..4 {
            assert_eq!(p(adj[i]), (r.grad[i] as f64, r.hvp[i] as f64));
        }
    }
}
#[test]
fn nonlinear_matvec_integer_reference() {
    let mut state = 98765;
    for _ in 0..256 {
        // Independent inputs: vector first, then row-major matrix.
        let v = (0..6)
            .map(|_| gen(&mut state, 3) as i128 - 1)
            .collect::<Vec<_>>();
        let d = (0..6)
            .map(|_| gen(&mut state, 3) as i128 - 1)
            .collect::<Vec<_>>();
        let words = v
            .iter()
            .zip(&d)
            .map(|(&v, &d)| w(v as f64, d as f64))
            .collect::<Vec<_>>();
        let r = leaves(&v, &d);
        let rows = vec![
            r[2].mul(&r[0]).add(&r[3].mul(&r[1]), 1),
            r[4].mul(&r[0]).add(&r[5].mul(&r[1]), 1),
        ];
        let code = codegen(&mut state, 2);
        let expected = reference(rows, &code);
        let f = expected.last().unwrap();
        let out = exact_matvec_ssa_ad(&words[2..], &words[..2], 2, &code).unwrap();
        assert_eq!(out.len(), 7);
        assert_eq!(p(out[0]), (f.value as f64, f.dir as f64));
        for i in 0..6 {
            assert_eq!(p(out[i + 1]), (f.grad[i] as f64, f.hvp[i] as f64));
        }
    }
    assert!(exact_matvec_ssa_ad(&[], &[w(1., 0.)], 1, &[]).is_none());
    assert!(exact_matvec_ssa_ad(&[], &[], 0, &[]).is_none());
    assert!(exact_matvec_ssa_ad(&[w(1., 0.)], &[w(1., 0.)], 1, &[n(0, 1, 0)]).is_none());
    assert_eq!(exact_matvec_ssa_ad(&[], &[], 1, &[]).unwrap(), vec![(0, 0)]);
}
