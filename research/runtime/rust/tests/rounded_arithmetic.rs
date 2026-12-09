use axiomad_v2::rounded_arithmetic::*;

#[test]
fn midpoint_ties_and_overflow() {
    let inf = f64::INFINITY.to_bits();
    let max = f64::MAX.to_bits();
    let half = 0.5_f64.to_bits();
    assert_eq!(rounded_ratio_word(1, 0, 2, 0, false), Some(0));
    assert_eq!(rounded_ratio_word(1, 0, 2, 0, true), Some(1 << 63));
    assert_eq!(rounded_ratio_word(3, 0, 2, 0, false), Some(2));
    assert_eq!(rounded_ratio_word(5, 0, 2, 0, false), Some(2));
    // Virtual overflow successor is 2^1024, which is even. The exact
    // midpoint rounds to infinity, while a word below it rounds to MAX.
    let threshold = (1u128 << 54) - 1;
    assert_eq!(rounded_ratio_word(threshold, 2044, 1, 0, false), Some(inf));
    assert_eq!(
        rounded_ratio_word(threshold - 1, 2044, 1, 0, false),
        Some(max)
    );
    assert_eq!(rounded_mul_words(1, half), Some(0));
    assert_eq!(rounded_mul_words(1 | (1 << 63), half), Some(1 << 63));
    assert_eq!(rounded_mul_words(max, 2.0_f64.to_bits()), Some(inf));
    assert_eq!(
        rounded_div_words(1.0_f64.to_bits(), 3.0_f64.to_bits()),
        Some((1.0_f64 / 3.0).to_bits())
    );
    assert_eq!(rounded_sqrt_words((-0.0_f64).to_bits()), Some(1 << 63));
    assert_eq!(rounded_sqrt_words((-1.0_f64).to_bits()), None);
    assert_eq!(rounded_sqrt_words(inf), None);
    assert_eq!(rounded_div_words(0, 0), None);
    assert_eq!(rounded_add_words(1.0_f64.to_bits(), 1), None);
    assert_eq!(rounded_ratio_word(1, 4091, 1, 0, false), None);
    assert_eq!(round_midpoints(1, 1, 0, 0, false), None);
    let e = 2.0_f64.powi(-27);
    assert_eq!(
        rounded_fma_words(
            (1.0 + e).to_bits(),
            (1.0 - e).to_bits(),
            (-1.0_f64).to_bits()
        ),
        Some((-e * e).to_bits())
    );
}

#[test]
fn compare_machine_rounding_on_deterministic_words() {
    let mut seed = 0x94d049bb133111ebu64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed
    };
    for _ in 0..4096 {
        let a = next();
        let b = next();
        let c = next();
        let (x, y, z) = (f64::from_bits(a), f64::from_bits(b), f64::from_bits(c));
        if !x.is_finite() || !y.is_finite() || !z.is_finite() {
            continue;
        }
        assert_eq!(rounded_mul_words(a, b), Some((x * y).to_bits()));
        if y != 0.0 {
            assert_eq!(rounded_div_words(a, b), Some((x / y).to_bits()));
        }
        if x >= 0.0 {
            assert_eq!(rounded_sqrt_words(a), Some(x.sqrt().to_bits()));
        } else {
            assert_eq!(rounded_sqrt_words(a), None);
        }
        for (result, expected) in [
            (rounded_add_words(a, b), x + y),
            (rounded_sub_words(a, b), x - y),
            (rounded_fma_words(a, b, c), x.mul_add(y, z)),
        ] {
            if let Some(word) = result {
                assert_eq!(word, expected.to_bits());
            }
        }
    }
}
