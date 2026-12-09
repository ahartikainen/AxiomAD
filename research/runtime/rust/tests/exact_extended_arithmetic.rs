use axiomad_v2::exact_extended_arithmetic::{
    exact_fma_jet, exact_positive_sqrt_words, exact_sqrt_jet,
};

#[test]
fn exact_sqrt_dyadic_jets() {
    for e in -100..=100 {
        let root = 2.0_f64.powi(e);
        let x = root * root;
        for d in [-2.0_f64, -0.0, 0.0, 1.0, 8.0] {
            let j = exact_sqrt_jet(x.to_bits(), d.to_bits()).unwrap();
            assert_eq!(f64::from_bits(j.value), root);
            assert_eq!(f64::from_bits(j.gradient), 1.0 / (2.0 * root));
            assert_eq!(f64::from_bits(j.tangent), d / (2.0 * root));
            assert_eq!(f64::from_bits(j.hvp), -d / (4.0 * root * root * root));
        }
    }
    // The exact square-root primitive can admit sqrt(9), while the full
    // exact jet must reject the nonrepresentable gradient 1/6.
    assert_eq!(
        exact_positive_sqrt_words(9.0_f64.to_bits()),
        Some(3.0_f64.to_bits())
    );
    assert!(exact_sqrt_jet(9.0_f64.to_bits(), 1.0_f64.to_bits()).is_none());
    for x in [
        -1.0_f64,
        -0.0,
        0.0,
        2.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ] {
        assert!(exact_sqrt_jet(x.to_bits(), 1.0_f64.to_bits()).is_none());
    }
    for d in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert!(exact_sqrt_jet(4.0_f64.to_bits(), d.to_bits()).is_none());
    }
    assert!(exact_sqrt_jet(f64::from_bits(1).to_bits(), 1.0_f64.to_bits()).is_none());
}

#[test]
fn exact_fma_jets_and_rejection() {
    for a in -4..=4 {
        for b in -4..=4 {
            for c in -2..=2 {
                for (da, db, dc) in [(0, 0, 0), (1, -2, 3), (-3, 2, -1)] {
                    let [a, b, c, da, db, dc] = [a, b, c, da, db, dc].map(f64::from);
                    let j = exact_fma_jet(
                        a.to_bits(),
                        b.to_bits(),
                        c.to_bits(),
                        da.to_bits(),
                        db.to_bits(),
                        dc.to_bits(),
                    )
                    .unwrap();
                    let actual = [
                        j.value,
                        j.tangent,
                        j.gradient_a,
                        j.gradient_b,
                        j.gradient_c,
                        j.hvp_a,
                        j.hvp_b,
                        j.hvp_c,
                    ]
                    .map(f64::from_bits);
                    assert_eq!(
                        actual,
                        [a * b + c, da * b + a * db + dc, b, a, 1.0, db, da, 0.0]
                    );
                }
            }
        }
    }
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for i in 0..6 {
            let mut w = [1.0_f64.to_bits(); 6];
            w[i] = bad.to_bits();
            assert!(exact_fma_jet(w[0], w[1], w[2], w[3], w[4], w[5]).is_none());
        }
    }
    // Unlike unrestricted wide_fma_words, the exact jet does not admit a
    // rounded product or an overflowing product followed by cancellation.
    let one = 1.0_f64.to_bits();
    let zero = 0.0_f64.to_bits();
    let next = one + 1;
    assert!(exact_fma_jet(next, next, zero, one, one, one).is_none());
    assert!(exact_fma_jet(
        f64::MAX.to_bits(),
        2.0_f64.to_bits(),
        (-f64::MAX).to_bits(),
        zero,
        zero,
        zero
    )
    .is_none());
}
