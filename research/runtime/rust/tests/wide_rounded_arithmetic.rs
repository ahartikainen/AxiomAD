use axiomad_v2::wide_rounded_arithmetic::*;

#[test]
fn full_range_and_fused_boundaries() {
    let one = 1.0_f64.to_bits();
    let two = 2.0_f64.to_bits();
    let max = f64::MAX.to_bits();
    let inf = f64::INFINITY.to_bits();
    let sign = 1 << 63;
    assert_eq!(wide_add_words(one, 1), Some(one));
    assert_eq!(wide_sub_words(one, 1), Some(one));
    assert_eq!(wide_add_words(max, 1), Some(max));
    assert_eq!(wide_add_words(max, max), Some(inf));
    assert_eq!(wide_add_words(max, max | sign), Some(0));
    assert_eq!(wide_add_words(sign, sign), Some(sign));
    assert_eq!(wide_sub_words(sign, 0), Some(sign));
    assert_eq!(wide_sub_words(sign, sign), Some(0));
    assert_eq!(wide_fma_words(max, two, max | sign), Some(max));
    assert_eq!(wide_fma_words(1, 0.5_f64.to_bits(), 0), Some(0));
    assert_eq!(wide_fma_words(1 | sign, 0.5_f64.to_bits(), 0), Some(sign));
    assert_eq!(wide_fma_words(1, 0.5_f64.to_bits(), 1), Some(2));
    assert_eq!(wide_fma_words(sign, one, sign), Some(sign));
    assert_eq!(wide_fma_words(sign, one, 0), Some(0));
    let e = 2.0_f64.powi(-27);
    assert_eq!(
        wide_fma_words(
            (1.0 + e).to_bits(),
            (1.0 - e).to_bits(),
            (-1.0_f64).to_bits()
        ),
        Some((-e * e).to_bits())
    );
    for bad in [inf, inf | sign, inf + 1, inf | sign | 0x8000000000000] {
        assert_eq!(wide_add_words(bad, one), None);
        assert_eq!(wide_add_words(one, bad), None);
        assert_eq!(wide_sub_words(one, bad), None);
        assert_eq!(wide_fma_words(bad, one, one), None);
        assert_eq!(wide_fma_words(one, bad, one), None);
        assert_eq!(wide_fma_words(one, one, bad), None);
    }
}

#[test]
fn all_exponent_fields_and_random_finite_words() {
    let mut state = 0xc13fa9a902a6328fu64;
    let mut next = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        // Force a finite exponent, but preserve sign and the fraction.
        if (state >> 52) & 2047 == 2047 {
            state ^ (1 << 52)
        } else {
            state
        }
    };
    for e in 0..2047u64 {
        let a = (e << 52) | (next() & 0x800f_ffff_ffff_ffff);
        let b = next();
        let c = next();
        let (x, y, z) = (f64::from_bits(a), f64::from_bits(b), f64::from_bits(c));
        assert_eq!(wide_add_words(a, b), Some((x + y).to_bits()));
        assert_eq!(wide_sub_words(a, b), Some((x - y).to_bits()));
        assert_eq!(wide_fma_words(a, b, c), Some(x.mul_add(y, z).to_bits()));
    }
}
