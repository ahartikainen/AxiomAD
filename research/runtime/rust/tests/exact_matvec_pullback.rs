use axiomad_v2::exact_matvec::{exact_matvec_row, ActiveWord};
use axiomad_v2::exact_matvec_pullback::{exact_matvec_pullback_a, exact_matvec_pullback_x};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}
fn pair(p: Option<(u64, u64)>) -> (f64, f64) {
    let (a, b) = p.unwrap();
    (f64::from_bits(a), f64::from_bits(b))
}

#[test]
fn shared_coordinate_rectangular_pullback() {
    let a = [
        w(1., 2.),
        w(2., -1.),
        w(3., 1.),
        w(-4., 3.),
        w(5., 0.),
        w(6., -2.),
    ];
    let x = [w(2., 1.), w(-3., 2.), w(4., -1.)];
    let v = [2f64.to_bits(), (-3f64).to_bits()];
    assert_eq!(pair(exact_matvec_pullback_x(&a, &v, 3, 0)), (14., -5.));
    assert_eq!(pair(exact_matvec_pullback_x(&a, &v, 3, 1)), (-11., -2.));
    assert_eq!(pair(exact_matvec_pullback_x(&a, &v, 3, 2)), (-12., 8.));
    assert_eq!(
        pair(exact_matvec_pullback_a(a.len(), &x, &v, 0, 1)),
        (-6., 4.)
    );
    assert_eq!(
        pair(exact_matvec_pullback_a(a.len(), &x, &v, 1, 2)),
        (-12., 3.)
    );
}

#[test]
fn local_shape_empty_and_nonfinite() {
    let a = [w(2., 3.), w(f64::NAN, 4.), w(5., 6.), w(7., 8.)];
    let x = [w(1., 2.), w(3., f64::INFINITY)];
    let v = [1f64.to_bits(), 2f64.to_bits()];
    assert_eq!(pair(exact_matvec_pullback_x(&a, &v, 2, 0)), (12., 15.));
    assert!(exact_matvec_pullback_x(&a, &v, 2, 1).is_none());
    assert!(exact_matvec_pullback_x(&a, &v, 3, 0).is_none());
    assert!(exact_matvec_pullback_x(&a, &v, 2, 2).is_none());
    assert!(exact_matvec_pullback_x(&a, &v, usize::MAX, 0).is_none());
    assert!(exact_matvec_pullback_x(&[], &[], 0, 0).is_none());
    assert_eq!(
        exact_matvec_pullback_x(&[], &[], usize::MAX, usize::MAX - 1),
        Some((0, 0))
    );
    assert_eq!(
        pair(exact_matvec_pullback_a(a.len(), &x, &v, 1, 0)),
        (2., 4.)
    );
    assert!(exact_matvec_pullback_a(a.len(), &x, &v, 0, 1).is_none());
    assert!(exact_matvec_pullback_a(3, &x, &v, 0, 0).is_none());
    assert!(exact_matvec_pullback_a(4, &x, &v, 2, 0).is_none());
    assert!(exact_matvec_pullback_a(4, &x, &v, 0, 2).is_none());
    assert!(exact_matvec_pullback_a(0, &[], &v, 0, 0).is_none());
    assert!(exact_matvec_pullback_a(0, &x, &[], 0, 0).is_none());
    assert!(exact_matvec_pullback_x(&[w(1., 2.)], &[f64::INFINITY.to_bits()], 1, 0).is_none());
}

#[test]
fn exact_policy_rejects_bad_products_and_prefixes() {
    let ones = [1f64.to_bits(); 2];
    let large = 2f64.powi(53);
    assert!(exact_matvec_pullback_x(&[w(large, 0.), w(1., 0.)], &ones, 1, 0).is_none());
    assert!(exact_matvec_pullback_x(&[w(1., large), w(1., 1.)], &ones, 1, 0).is_none());
    let seed = [2f64.to_bits()];
    assert!(exact_matvec_pullback_x(&[w(f64::MAX, 0.)], &seed, 1, 0).is_none());
    assert!(exact_matvec_pullback_a(1, &[w(1., f64::MAX)], &seed, 0, 0).is_none());
    assert!(exact_matvec_pullback_a(1, &[w(1., f64::NAN)], &[0], 0, 0).is_none());
}

#[test]
fn independent_dyadic_oracle_and_hvp_gradient_difference() {
    let mut state = 23u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((state >> 32) % 65) as i64 - 32
    };
    for case in 0..256 {
        let rows = case % 5 + 1;
        let cols = case % 7 + 1;
        let a: Vec<_> = (0..rows * cols).map(|_| (next(), next())).collect();
        let x: Vec<_> = (0..cols).map(|_| (next(), next())).collect();
        let v: Vec<_> = (0..rows).map(|_| next()).collect();
        let av: Vec<_> = a
            .iter()
            .map(|&(p, d)| w(p as f64 / 8., d as f64 / 8.))
            .collect();
        let xv: Vec<_> = x
            .iter()
            .map(|&(p, d)| w(p as f64 / 8., d as f64 / 8.))
            .collect();
        let vv: Vec<_> = v.iter().map(|&p| (p as f64 / 8.).to_bits()).collect();
        let ad: Vec<_> = a.iter().map(|&(p, d)| w((p + d) as f64 / 8., 0.)).collect();
        let xd: Vec<_> = x.iter().map(|&(p, d)| w((p + d) as f64 / 8., 0.)).collect();
        let mut adjoint_rhs = 0.;
        for c in 0..cols {
            let mut expected = (0i64, 0i64);
            for r in 0..rows {
                expected.0 += a[r * cols + c].0 * v[r];
                expected.1 += a[r * cols + c].1 * v[r];
            }
            let (g, h) = pair(exact_matvec_pullback_x(&av, &vv, cols, c));
            assert_eq!((g, h), (expected.0 as f64 / 64., expected.1 as f64 / 64.));
            assert_eq!(pair(exact_matvec_pullback_x(&ad, &vv, cols, c)).0 - g, h);
            adjoint_rhs += g * x[c].1 as f64 / 8.;
            for (r, &vr) in v.iter().enumerate() {
                let (g, h) = pair(exact_matvec_pullback_a(av.len(), &xv, &vv, r, c));
                assert_eq!(
                    (g, h),
                    ((x[c].0 * vr) as f64 / 64., (x[c].1 * vr) as f64 / 64.)
                );
                assert_eq!(
                    pair(exact_matvec_pullback_a(av.len(), &xd, &vv, r, c)).0 - g,
                    h
                );
                adjoint_rhs += g * a[r * cols + c].1 as f64 / 8.;
            }
        }
        let adjoint_lhs: f64 = v
            .iter()
            .enumerate()
            .map(|(r, &vr)| vr as f64 / 8. * pair(exact_matvec_row(&av, &xv, rows, r)).1)
            .sum();
        assert_eq!(adjoint_lhs, adjoint_rhs);
    }
}
