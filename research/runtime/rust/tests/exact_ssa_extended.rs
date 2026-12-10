use axiomad_v2::exact_matvec::ActiveWord;
use axiomad_v2::exact_ssa::MAX_NODES;
use axiomad_v2::exact_ssa_extended::{exact_ssa_extended_ad, Instruction::*};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}
fn p(z: (u64, u64)) -> (f64, f64) {
    (f64::from_bits(z.0), f64::from_bits(z.1))
}

/// Independent forward differentiation of all input coordinates; never calls
/// the reverse implementation or its arithmetic kernels. Test values are
/// small dyadics with power-of-two denominators and exact positive roots.
#[derive(Clone)]
struct Jet {
    v: f64,
    d: f64,
    g: Vec<f64>,
    h: Vec<f64>,
}
impl Jet {
    fn input(v: f64, d: f64, i: usize, n: usize) -> Self {
        Self {
            v,
            d,
            g: (0..n).map(|j| if i == j { 1. } else { 0. }).collect(),
            h: vec![0.; n],
        }
    }
    fn unary(&self, value: f64, g: f64, h: f64) -> Self {
        Self {
            v: value,
            d: g * self.d,
            g: self.g.iter().map(|x| g * x).collect(),
            h: self
                .h
                .iter()
                .zip(&self.g)
                .map(|(dh, dg)| g * dh + h * self.d * dg)
                .collect(),
        }
    }
    fn add(&self, b: &Self) -> Self {
        Self {
            v: self.v + b.v,
            d: self.d + b.d,
            g: self.g.iter().zip(&b.g).map(|(a, b)| a + b).collect(),
            h: self.h.iter().zip(&b.h).map(|(a, b)| a + b).collect(),
        }
    }
    fn mul(&self, b: &Self) -> Self {
        Self {
            v: self.v * b.v,
            d: self.d * b.v + self.v * b.d,
            g: (0..self.g.len())
                .map(|i| self.g[i] * b.v + self.v * b.g[i])
                .collect(),
            h: (0..self.g.len())
                .map(|i| self.h[i] * b.v + self.g[i] * b.d + self.d * b.g[i] + self.v * b.h[i])
                .collect(),
        }
    }
    fn neg(&self) -> Self {
        self.unary(-self.v, -1., 0.)
    }
    fn reciprocal(&self) -> Self {
        self.unary(1. / self.v, -1. / (self.v * self.v), 2. / self.v.powi(3))
    }
    fn square(&self) -> Self {
        self.unary(self.v * self.v, 2. * self.v, 2.)
    }
    fn sqrt(&self) -> Self {
        self.unary(
            self.v.sqrt(),
            0.5 / self.v.sqrt(),
            -0.25 / (self.v * self.v.sqrt()),
        )
    }
}

#[test]
fn mixed_nine_operator_graphs() {
    let mut state = 3498361u64;
    let mut next = |n: u64| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 32) % n
    };
    for _ in 0..512 {
        let v = [
            next(7) as f64 - 3.,
            next(7) as f64 - 3.,
            2f64.powi(next(5) as i32 - 2),
            4f64.powi(next(5) as i32 - 2),
        ];
        let d = [
            next(5) as f64 - 2.,
            next(5) as f64 - 2.,
            next(5) as f64 - 2.,
            next(5) as f64 - 2.,
        ];
        let inputs = (0..4).map(|i| w(v[i], d[i])).collect::<Vec<_>>();
        let code = [
            Neg(0),
            Square(1),
            Reciprocal(2),
            Div(0, 2),
            Fma(5, 6, 6),
            Sqrt(3),
            Mul(7, 9),
            Sub(8, 10),
            Add(11, 10),
            Fma(12, 9, 12),
        ];
        let mut r = (0..4)
            .map(|i| Jet::input(v[i], d[i], i, 4))
            .collect::<Vec<_>>();
        r.push(r[0].neg());
        r.push(r[1].square());
        r.push(r[2].reciprocal());
        r.push(r[0].mul(&r[2].reciprocal()));
        r.push(r[5].mul(&r[6]).add(&r[6]));
        r.push(r[3].sqrt());
        r.push(r[7].mul(&r[9]));
        r.push(r[8].add(&r[10].neg()));
        r.push(r[11].add(&r[10]));
        r.push(r[12].mul(&r[9]).add(&r[12]));
        let (trace, adj) = exact_ssa_extended_ad(&inputs, &code).expect("small exact dyadic case");
        assert_eq!(trace.len(), r.len());
        for (pair, j) in trace.into_iter().zip(&r) {
            assert_eq!(p(pair), (j.v, j.d));
        }
        let output = r.last().unwrap();
        for (i, pair) in adj.iter().take(4).enumerate() {
            assert_eq!(p(*pair), (output.g[i], output.h[i]));
        }
    }
}

#[test]
fn repeated_unary_binary_ternary_operands() {
    // f = x*x+x, all three edges of the FMA share a target.
    let (_, a) = exact_ssa_extended_ad(&[w(2., 3.)], &[Fma(0, 0, 0)]).unwrap();
    assert_eq!(p(a[0]), (5., 6.));
    let (t, a) = exact_ssa_extended_ad(&[w(2., 3.)], &[Div(0, 0)]).unwrap();
    assert_eq!(p(t[1]), (1., 0.));
    assert_eq!(p(a[0]), (0., 0.));
    let (t, a) = exact_ssa_extended_ad(&[w(2., 3.)], &[Square(0), Sqrt(1), Neg(2)]).unwrap();
    assert_eq!(p(t[3]), (-2., -3.));
    assert_eq!(p(a[0]), (-1., 0.));
}

#[test]
fn domain_chronology_and_atomic_rejection() {
    assert!(exact_ssa_extended_ad(&[], &[]).is_none());
    assert!(exact_ssa_extended_ad(&[w(1., 0.)], &[Neg(1)]).is_none());
    assert!(exact_ssa_extended_ad(&[w(1., 0.)], &[Fma(0, 0, usize::MAX)]).is_none());
    for x in [0., -0., f64::INFINITY, f64::NAN] {
        assert!(exact_ssa_extended_ad(&[w(x, 0.)], &[Reciprocal(0)]).is_none());
        assert!(exact_ssa_extended_ad(&[w(1., 0.), w(x, 0.)], &[Div(0, 1)]).is_none());
    }
    for x in [0., -0., -4., 2., 9.] {
        assert!(exact_ssa_extended_ad(&[w(x, 0.)], &[Sqrt(0)]).is_none());
    }
    assert!(exact_ssa_extended_ad(&[w(3., 1.)], &[Reciprocal(0)]).is_none());
    assert!(exact_ssa_extended_ad(&[w(1., f64::NAN)], &[]).is_none());
    let (t, a) = exact_ssa_extended_ad(&[w(1., 2.)], &[]).unwrap();
    assert_eq!(p(t[0]), (1., 2.));
    assert_eq!(p(a[0]), (1., 0.));
    let large = [w(0., 0.), w(f64::MAX, 0.)];
    // Forward jets exist; reverse accumulation of two large contributions fails.
    assert!(exact_ssa_extended_ad(&large, &[Mul(0, 1), Add(2, 2)]).is_none());
    assert!(exact_ssa_extended_ad(&vec![w(0., 0.); MAX_NODES + 1], &[]).is_none());
}

#[test]
fn extended_matrix_graph_reference() {
    use axiomad_v2::exact_matvec_ssa_extended::exact_matvec_ssa_extended_ad;
    for i in 0..128 {
        let v = [2., 4., 2., 0., 0., 1.];
        let d = core::array::from_fn::<_, 6, _>(|j| ((i + j * 3) % 5) as f64 - 2.);
        let x = v.iter().zip(d).map(|(&v, d)| w(v, d)).collect::<Vec<_>>();
        let r = (0..6)
            .map(|j| Jet::input(v[j], d[j], j, 6))
            .collect::<Vec<_>>();
        let mut t = vec![
            r[2].mul(&r[0]).add(&r[3].mul(&r[1])),
            r[4].mul(&r[0]).add(&r[5].mul(&r[1])),
        ];
        // Both matrix rows equal 4; all jets are dyadic and sqrt is positive.
        let code = [
            Sqrt(0),
            Reciprocal(1),
            Square(2),
            Div(4, 1),
            Fma(5, 3, 3),
            Neg(6),
            Add(7, 4),
            Sub(8, 2),
            Mul(9, 3),
        ];
        t.push(t[0].sqrt());
        t.push(t[1].reciprocal());
        t.push(t[2].square());
        t.push(t[4].mul(&t[1].reciprocal()));
        t.push(t[5].mul(&t[3]).add(&t[3]));
        t.push(t[6].neg());
        t.push(t[7].add(&t[4]));
        t.push(t[8].add(&t[2].neg()));
        t.push(t[9].mul(&t[3]));
        let out = exact_matvec_ssa_extended_ad(&x[2..], &x[..2], 2, &code).unwrap();
        let expected = t.last().unwrap();
        assert_eq!(out.len(), 7);
        assert_eq!(p(out[0]), (expected.v, expected.d));
        for (j, a) in out[1..].iter().enumerate() {
            assert_eq!(p(*a), (expected.g[j], expected.h[j]));
        }
    }
    assert!(exact_matvec_ssa_extended_ad(&[], &[w(1., 0.)], 1, &[]).is_none());
    assert!(exact_matvec_ssa_extended_ad(&[w(1., 0.)], &[w(1., 0.)], 1, &[Sqrt(1)]).is_none());
    assert!(exact_matvec_ssa_extended_ad(&[w(-1., 0.)], &[w(1., 0.)], 1, &[Sqrt(0)]).is_none());
}
