use axiomad_v2::exact_matvec::{exact_matvec_row, ActiveWord};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}

#[test]
fn shared_vector_rectangular_rows() {
    let a = [
        w(1., 2.),
        w(2., -1.),
        w(3., 1.),
        w(-4., 3.),
        w(5., 0.),
        w(6., -2.),
    ];
    let x = [w(2., 1.), w(-3., 2.), w(4., -1.)];
    for r in 0..2 {
        let mut v = 0.;
        let mut d = 0.;
        for c in 0..3 {
            let a = a[3 * r + c];
            v += f64::from_bits(a.value) * f64::from_bits(x[c].value);
            d += f64::from_bits(a.direction) * f64::from_bits(x[c].value)
                + f64::from_bits(a.value) * f64::from_bits(x[c].direction);
        }
        let (av, ad) = exact_matvec_row(&a, &x, 2, r).unwrap();
        assert_eq!((f64::from_bits(av), f64::from_bits(ad)), (v, d));
    }
}

#[test]
fn shape_empty_and_rejection() {
    let x = [w(1., 0.), w(2., 0.)];
    let a = [w(1., 0.); 4];
    assert!(exact_matvec_row(&a, &x, 1, 0).is_none());
    assert!(exact_matvec_row(&a, &x, 2, 2).is_none());
    assert!(exact_matvec_row(&a, &x, usize::MAX, 0).is_none());
    assert_eq!(exact_matvec_row(&[], &[], 3, 2), Some((0, 0)));
    assert!(exact_matvec_row(&[], &[], 0, 0).is_none());
    assert!(exact_matvec_row(&a, &[], 3, 1).is_none());
    let bad = [w(f64::NAN, 0.), w(1., 0.), w(1., 0.), w(1., 0.)];
    assert!(exact_matvec_row(&bad, &x, 2, 0).is_none());
    assert!(exact_matvec_row(&bad, &x, 2, 1).is_some());
    let bad_prefix = [w(2f64.powi(53), 0.), w(1., 0.)];
    assert!(exact_matvec_row(&bad_prefix, &[w(1., 0.); 2], 1, 0).is_none());
}

#[test]
fn independent_dyadic_oracle() {
    // Integer numerators with denominator 8. Every product and sum fits
    // exactly, independently of the binary64 implementation under test.
    let mut state = 17u64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((state >> 32) % 65) as i64 - 32
    };
    for _ in 0..256 {
        let a: Vec<_> = (0..15).map(|_| (next(), next())).collect();
        let x: Vec<_> = (0..5).map(|_| (next(), next())).collect();
        let aw: Vec<_> = a
            .iter()
            .map(|&(v, d)| w(v as f64 / 8., d as f64 / 8.))
            .collect();
        let xw: Vec<_> = x
            .iter()
            .map(|&(v, d)| w(v as f64 / 8., d as f64 / 8.))
            .collect();
        for r in 0..3 {
            let (mut v, mut d) = (0i64, 0i64);
            for c in 0..5 {
                let (av, ad) = a[r * 5 + c];
                let (xv, xd) = x[c];
                v += av * xv;
                d += ad * xv + av * xd;
            }
            let (av, ad) = exact_matvec_row(&aw, &xw, 3, r).unwrap();
            assert_eq!(f64::from_bits(av), v as f64 / 64.);
            assert_eq!(f64::from_bits(ad), d as f64 / 64.);
        }
    }
}
