use axiomad_v2::exact_matvec::{exact_matvec_row, ActiveWord};
use axiomad_v2::exact_matvec_all::exact_matvec_all;
use axiomad_v2::exact_matvec_dynamic::{exact_matvec_dynamic_a, exact_matvec_dynamic_x};
use axiomad_v2::exact_matvec_graph::exact_matvec_binary;
use axiomad_v2::exact_matvec_pullback::{exact_matvec_pullback_a, exact_matvec_pullback_x};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}
fn decode((a, b): (u64, u64)) -> (f64, f64) {
    (f64::from_bits(a), f64::from_bits(b))
}
fn p(z: Option<(u64, u64)>) -> (f64, f64) {
    decode(z.unwrap())
}

#[test]
fn atomic_order_shape_and_late_failure() {
    let a = [w(1., 2.), w(3., 4.), w(5., 6.), w(7., 8.)];
    let x = [w(2., -1.), w(1., 3.)];
    let v = [1f64.to_bits(), (-2f64).to_bits()];
    let out = exact_matvec_all(&a, &x, &v).unwrap();
    assert_eq!(out.len(), 8);
    for r in 0..2 {
        assert_eq!(out[r], exact_matvec_row(&a, &x, 2, r).unwrap());
        for c in 0..2 {
            assert_eq!(
                out[4 + r * 2 + c],
                exact_matvec_pullback_a(4, &x, &v, r, c).unwrap()
            );
        }
    }
    for c in 0..2 {
        assert_eq!(out[2 + c], exact_matvec_pullback_x(&a, &v, 2, c).unwrap());
    }
    assert!(exact_matvec_all(&a, &x, &v[..1]).is_none());
    assert_eq!(exact_matvec_all(&[], &[], &[]), Some(vec![]));
    assert_eq!(exact_matvec_all(&[], &[], &v), Some(vec![(0, 0); 2]));
    assert_eq!(exact_matvec_all(&[], &x, &[]), Some(vec![(0, 0); 2]));
    let invalid_seed = [v[0], f64::NAN.to_bits()];
    assert!(exact_matvec_all(&a, &x, &invalid_seed).is_none());
    // All forward rows and vector pullbacks admit; only the final matrix
    // coordinate overflows. No prefix of the result may escape.
    let z = [w(0., 0.); 2];
    let large_x = [w(1., 0.), w(f64::MAX, 0.)];
    let seed = [2f64.to_bits()];
    assert!(exact_matvec_row(&z, &large_x, 1, 0).is_some());
    assert!(exact_matvec_pullback_x(&z, &seed, 2, 1).is_some());
    assert!(exact_matvec_all(&z, &large_x, &seed).is_none());
    let huge = vec![w(0., 0.); 1_048_577];
    assert!(exact_matvec_all(&[], &huge, &[]).is_none());
}

#[test]
fn graph_shared_rows_and_rejections() {
    let a = [w(2., 1.), w(3., -1.)];
    let x = [w(4., 2.)];
    assert_eq!(p(exact_matvec_binary(&a, &x, 2, 0, 1, 0)), (20., 10.));
    assert_eq!(p(exact_matvec_binary(&a, &x, 2, 0, 1, 1)), (-4., 6.));
    assert_eq!(p(exact_matvec_binary(&a, &x, 2, 0, 1, 2)), (96., 112.));
    assert_eq!(p(exact_matvec_binary(&a, &x, 2, 0, 0, 2)), (64., 128.));
    assert!(exact_matvec_binary(&a, &x, 2, 0, 1, 3).is_none());
    assert!(exact_matvec_binary(&a, &x, 2, 0, 2, 2).is_none());
    assert!(exact_matvec_binary(&[w(f64::MAX, 0.)], &[w(1., 0.)], 1, 0, 0, 0).is_none());
}

#[test]
fn active_seed_shape_and_rejection() {
    let a = [w(2., 3.), w(4., 5.)];
    let v = [w(1., 2.), w(3., 4.)];
    let x = [w(7., 8.)];
    assert_eq!(p(exact_matvec_dynamic_x(&a, &v, 1, 0)), (14., 38.));
    assert_eq!(p(exact_matvec_dynamic_a(2, &x, &v, 1, 0)), (21., 52.));
    assert!(exact_matvec_dynamic_x(&a, &v, 2, 0).is_none());
    assert!(exact_matvec_dynamic_x(&a, &v, 1, 1).is_none());
    assert!(exact_matvec_dynamic_x(&a, &v, usize::MAX, 0).is_none());
    assert!(exact_matvec_dynamic_a(3, &x, &v, 0, 0).is_none());
    assert!(exact_matvec_dynamic_a(2, &x, &v, 2, 0).is_none());
    assert!(exact_matvec_dynamic_a(2, &x, &v, 0, 1).is_none());
    assert_eq!(
        exact_matvec_dynamic_x(&[], &[], usize::MAX, usize::MAX - 1),
        Some((0, 0))
    );
    assert!(exact_matvec_dynamic_x(&[w(1., 0.)], &[w(1., f64::INFINITY)], 1, 0).is_none());
    assert!(exact_matvec_dynamic_a(1, &[w(1., 0.)], &[w(1., f64::NAN)], 0, 0).is_none());
    assert!(
        exact_matvec_dynamic_x(&[w(2f64.powi(53), 0.), w(1., 0.)], &[w(1., 0.); 2], 1, 0).is_none()
    );
    assert!(exact_matvec_dynamic_x(
        &[w(1., 0.), w(1., 0.)],
        &[w(1., 2f64.powi(53)), w(1., 1.)],
        1,
        0
    )
    .is_none());
}

#[test]
fn independent_dyadic_full_arrays_graphs_and_changing_seeds() {
    let mut state = 113u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((state >> 32) % 33) as i64 - 16
    };
    for case in 0..256 {
        let rows = case % 5 + 1;
        let cols = case % 7 + 1;
        let a: Vec<_> = (0..rows * cols).map(|_| (next(), next())).collect();
        let x: Vec<_> = (0..cols).map(|_| (next(), next())).collect();
        let v: Vec<_> = (0..rows).map(|_| (next(), next())).collect();
        let words = |z: &[(i64, i64)]| {
            z.iter()
                .map(|&(u, d)| w(u as f64 / 8., d as f64 / 8.))
                .collect::<Vec<_>>()
        };
        let aw = words(&a);
        let xw = words(&x);
        let vw = words(&v);
        let fixed: Vec<_> = vw.iter().map(|w| w.value).collect();
        let out = exact_matvec_all(&aw, &xw, &fixed).unwrap();
        let mut y = vec![(0i64, 0i64); rows];
        for r in 0..rows {
            for c in 0..cols {
                let (av, ad) = a[r * cols + c];
                let (xv, xd) = x[c];
                y[r].0 += av * xv;
                y[r].1 += ad * xv + av * xd;
            }
            assert_eq!(decode(out[r]), (y[r].0 as f64 / 64., y[r].1 as f64 / 64.));
        }
        // Independent integer-numerator oracle for both fixed and active seeds.
        for c in 0..cols {
            let mut g = 0;
            let mut h = 0;
            let mut h_fixed = 0;
            for r in 0..rows {
                let (av, ad) = a[r * cols + c];
                let (vv, vd) = v[r];
                let (xv, xd) = x[c];
                g += av * vv;
                h_fixed += ad * vv;
                h += ad * vv + av * vd;
                assert_eq!(
                    decode(out[rows + cols + r * cols + c]),
                    ((xv * vv) as f64 / 64., (xd * vv) as f64 / 64.)
                );
                assert_eq!(
                    p(exact_matvec_dynamic_a(aw.len(), &xw, &vw, r, c)),
                    ((xv * vv) as f64 / 64., (xd * vv + xv * vd) as f64 / 64.)
                );
            }
            assert_eq!(
                decode(out[rows + c]),
                (g as f64 / 64., h_fixed as f64 / 64.)
            );
            assert_eq!(
                p(exact_matvec_dynamic_x(&aw, &vw, cols, c)),
                (g as f64 / 64., h as f64 / 64.)
            );
        }
        let l = case % rows;
        let r = (case + 1) % rows;
        let (u, du) = y[l];
        let (v, dv) = y[r];
        for (op, expected) in [
            (0, ((u + v) as f64 / 64., (du + dv) as f64 / 64.)),
            (1, ((u - v) as f64 / 64., (du - dv) as f64 / 64.)),
            (
                2,
                ((u * v) as f64 / 4096., (du * v + u * dv) as f64 / 4096.),
            ),
        ] {
            assert_eq!(p(exact_matvec_binary(&aw, &xw, rows, l, r, op)), expected);
        }
        // Nonlinear downstream objective 1/2 ||Ax||^2: v=y, dv=dy.
        // HVP oracle evaluated in independent integer arithmetic (denominator 512).
        let active_y: Vec<_> = y
            .iter()
            .map(|&(u, d)| w(u as f64 / 64., d as f64 / 64.))
            .collect();
        for c in 0..cols {
            let mut g = 0;
            let mut h = 0;
            for r in 0..rows {
                let (av, ad) = a[r * cols + c];
                let (yv, yd) = y[r];
                let (xv, xd) = x[c];
                g += av * yv;
                h += ad * yv + av * yd;
                assert_eq!(
                    p(exact_matvec_dynamic_a(aw.len(), &xw, &active_y, r, c)),
                    ((xv * yv) as f64 / 512., (xd * yv + xv * yd) as f64 / 512.)
                );
            }
            assert_eq!(
                p(exact_matvec_dynamic_x(&aw, &active_y, cols, c)),
                (g as f64 / 512., h as f64 / 512.)
            );
        }
    }
}
