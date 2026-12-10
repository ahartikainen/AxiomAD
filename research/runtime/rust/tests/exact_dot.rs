//! Independent integer/fixed-grid oracles for the ordered bilinear jet.
use axiomad_v2::exact_dot::{exact_dot_coordinate, exact_dot_jet, DotLane};

fn lane(x: f64, y: f64, dx: f64, dy: f64) -> DotLane {
    DotLane { left: x.to_bits(), right: y.to_bits(), dleft: dx.to_bits(), dright: dy.to_bits() }
}

#[test]
fn empty_and_independent_active_operands() {
    assert_eq!(exact_dot_jet(&[]), Some((0, 0)));
    assert!(exact_dot_coordinate(&[], 0).is_none());
    let xs = [lane(2.0, 3.0, 5.0, 7.0), lane(-1.0, 4.0, 2.0, -3.0)];
    assert_eq!(exact_dot_jet(&xs), Some((2.0f64.to_bits(), 40.0f64.to_bits())));
    let j = exact_dot_coordinate(&xs, 0).unwrap();
    assert_eq!((j.value, j.tangent), (6.0f64.to_bits(), 29.0f64.to_bits()));
    assert_eq!((j.gradient_a, j.gradient_b, j.hvp_a, j.hvp_b),
               (3.0f64.to_bits(), 2.0f64.to_bits(), 7.0f64.to_bits(), 5.0f64.to_bits()));
    assert!(exact_dot_coordinate(&xs, 2).is_none());
    assert!(exact_dot_coordinate(&xs, usize::MAX).is_none());
}

#[test]
fn rejects_inexact_nonfinite_and_overflowing_steps() {
    for bad in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        for x in [lane(bad, 1., 0., 0.), lane(1., bad, 0., 0.), lane(1., 1., bad, 0.), lane(1., 1., 0., bad)] {
            assert!(exact_dot_jet(&[x]).is_none());
            assert!(exact_dot_coordinate(&[x], 0).is_none());
        }
    }
    assert!(exact_dot_jet(&[lane(0.1, 0.1, 0., 0.)]).is_none());
    assert!(exact_dot_jet(&[lane(f64::MAX, 2., 0., 0.)]).is_none());
    assert!(exact_dot_jet(&[lane(1., 1., 0.1, 0.), lane(1., 1., 0.2, 0.)]).is_none());
    let big = 2.0f64.powi(53);
    let xs = [lane(big, 1., 0., 0.), lane(1., 1., 0., 0.), lane(-big, 1., 0., 0.)];
    assert!(exact_dot_jet(&xs).is_none());
    assert!(exact_dot_coordinate(&xs, 1).is_some()); // local, not global admission
    assert_eq!(exact_dot_jet(&[xs[0], xs[2], xs[1]]), Some((1.0f64.to_bits(), 0)));
    assert_eq!(exact_dot_jet(&[lane(f64::from_bits(1), 2., 0., 0.)]), Some((2, 0)));
    assert!(exact_dot_jet(&[lane(f64::from_bits(1), 0.5, 0., 0.)]).is_none());
}

#[test]
fn independent_fixed_grid_oracles() {
    let mut state = 0x7a3d_1042_98ae_72a1u64;
    fn next(s: &mut u64) -> i64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((*s >> 32) % 2049) as i64 - 1024
    }
    for trial in 0..1024 {
        let n = trial % 65;
        let mut xs = Vec::new();
        let (mut value, mut tangent) = (0i64, 0i64);
        for _ in 0..n {
            let (a,b,da,db) = (next(&mut state), next(&mut state), next(&mut state), next(&mut state));
            value += a*b;
            tangent += da*b+a*db;
            let q = |v: i64| v as f64 / 256.0;
            xs.push(lane(q(a), q(b), q(da), q(db)));
            let j = exact_dot_coordinate(&xs, xs.len()-1).unwrap();
            assert_eq!(f64::from_bits(j.gradient_a), q(b));
            assert_eq!(f64::from_bits(j.gradient_b), q(a));
            assert_eq!(f64::from_bits(j.hvp_a), q(db));
            assert_eq!(f64::from_bits(j.hvp_b), q(da));
            assert_eq!(f64::from_bits(j.value), (a*b) as f64 / 65536.0);
            assert_eq!(f64::from_bits(j.tangent), (da*b+a*db) as f64 / 65536.0);
        }
        let (v,t) = exact_dot_jet(&xs).unwrap();
        assert_eq!(f64::from_bits(v), value as f64 / 65536.0);
        assert_eq!(f64::from_bits(t), tangent as f64 / 65536.0);
    }
}
