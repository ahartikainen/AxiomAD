use axiomad_v2::exact_arithmetic::*;

fn w(v: f64) -> u64 {
    v.to_bits()
}
fn binary(j: BinaryJet) -> [f64; 6] {
    [
        j.value,
        j.tangent,
        j.gradient_a,
        j.gradient_b,
        j.hvp_a,
        j.hvp_b,
    ]
    .map(f64::from_bits)
}
fn unary(j: UnaryJet) -> [f64; 4] {
    [j.value, j.tangent, j.gradient, j.hvp].map(f64::from_bits)
}

#[test]
fn exact_primitive_boundaries() {
    let min = 1u64;
    let max = f64::MAX.to_bits();
    let one = w(1.);
    let two = w(2.);
    assert_eq!(exact_add_words(min, min), Some(2));
    assert_eq!(exact_sub_words(min, min), Some(0));
    assert_eq!(exact_mul_words(min, one), Some(min));
    assert_eq!(exact_div_words(min, one), Some(min));
    assert_eq!(exact_mul_words(min, two), Some(2));
    assert_eq!(exact_div_words(2, two), Some(min));
    assert_eq!(exact_mul_words(max, one), Some(max));
    assert_eq!(exact_div_words(max, one), Some(max));
    assert_eq!(exact_add_words(max, 0), Some(max));
    assert_eq!(exact_sub_words(max, max), Some(0));
    assert_eq!(exact_add_words(w(-0.), w(-0.)), Some(w(-0.)));
    assert_eq!(exact_add_words(w(-0.), 0), Some(0));
    assert_eq!(exact_mul_words(w(-0.), two), Some(w(-0.)));
    assert_eq!(exact_div_words(0, w(-2.)), Some(w(-0.)));
    assert_eq!(exact_div_words(w(7.), w(4.)), Some(w(1.75)));
    for (a, b) in [
        (one, w(f64::NAN)),
        (w(f64::INFINITY), one),
        (w(f64::NEG_INFINITY), one),
    ] {
        assert_eq!(exact_add_words(a, b), None);
        assert_eq!(exact_sub_words(a, b), None);
        assert_eq!(exact_mul_words(a, b), None);
        assert_eq!(exact_div_words(a, b), None);
    }
    assert_eq!(exact_add_words(one, w(2.0_f64.powi(-53))), None);
    assert_eq!(exact_add_words(one, min), None);
    assert_eq!(exact_add_words(max, max), None);
    assert_eq!(exact_mul_words(max, two), None);
    assert_eq!(exact_mul_words(min, w(0.5)), None);
    assert_eq!(exact_div_words(min, two), None);
    assert_eq!(exact_div_words(one, w(3.)), None);
    assert_eq!(exact_div_words(one, 0), None);
    assert_eq!(exact_div_words(one, w(-0.)), None);
}

#[test]
fn exact_local_jets() {
    for a in -12..=12 {
        for b in -12..=12 {
            let (a, b) = (f64::from(a), f64::from(b));
            let (da, db) = (2., -3.);
            let (aw, bw, daw, dbw) = (w(a), w(b), w(da), w(db));
            assert_eq!(
                binary(exact_add_jet(aw, bw, daw, dbw).unwrap()),
                [a + b, da + db, 1., 1., 0., 0.]
            );
            assert_eq!(
                binary(exact_sub_jet(aw, bw, daw, dbw).unwrap()),
                [a - b, da - db, 1., -1., 0., 0.]
            );
            assert_eq!(
                binary(exact_mul_jet(aw, bw, daw, dbw).unwrap()),
                [a * b, da * b + a * db, b, a, db, da]
            );
            assert_eq!(
                unary(exact_square_jet(aw, daw).unwrap()),
                [a * a, 2. * a * da, 2. * a, 2. * da]
            );
        }
    }
    for p in -20..=20 {
        for sign in [-1., 1.] {
            let a = sign * 2.0_f64.powi(p);
            let d = 3.;
            assert_eq!(
                unary(exact_reciprocal_jet(w(a), w(d)).unwrap()),
                [1. / a, -d / (a * a), -1. / (a * a), 2. * d / (a * a * a)]
            );
            let (x, dx, dy) = (5., 2., -3.);
            assert_eq!(
                binary(exact_div_jet(w(x), w(a), w(dx), w(dy)).unwrap()),
                [
                    x / a,
                    dx / a - x * dy / (a * a),
                    1. / a,
                    -x / (a * a),
                    -dy / (a * a),
                    -dx / (a * a) + 2. * x * dy / (a * a * a)
                ]
            );
        }
    }
    let nan = w(f64::NAN);
    assert!(exact_mul_jet(w(0.), w(1.), w(1.), nan).is_none());
    assert!(exact_add_jet(w(1.), w(2.), nan, w(1.)).is_none());
    assert!(exact_reciprocal_jet(0, w(1.)).is_none());
    assert!(exact_div_jet(w(1.), w(3.), w(1.), 0).is_none());
}
