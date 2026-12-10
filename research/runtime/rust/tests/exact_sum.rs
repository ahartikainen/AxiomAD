//! Independent oracles for the ordered exact sum jet. Small integer and
//! fixed-grid dyadic cases use integer arithmetic, not the kernel under test.
use axiomad_v2::exact_sum::{exact_sum_jet, exact_sum_words};

fn words(xs: &[f64]) -> Vec<u64> {
    xs.iter().map(|x| x.to_bits()).collect()
}

#[test]
fn empty_and_singleton() {
    let empty = exact_sum_jet(&[], &[]).unwrap();
    assert_eq!((empty.value, empty.tangent, empty.input_count), (0, 0, 0));
    assert_eq!(empty.gradient_word(0), None);
    assert_eq!(empty.hvp_word(0), None);
    let single = exact_sum_jet(&words(&[2.5]), &words(&[-3.0])).unwrap();
    assert_eq!(single.value, 2.5f64.to_bits());
    assert_eq!(single.tangent, (-3.0f64).to_bits());
    assert_eq!(single.gradient_word(0), Some(1.0f64.to_bits()));
    assert_eq!(single.hvp_word(0), Some(0));
    assert_eq!(single.gradient_word(1), None);
    assert_eq!(single.hvp_word(usize::MAX), None);
}

#[test]
fn rejects_invalid_and_inexact_prefixes() {
    assert!(exact_sum_jet(&words(&[1.0]), &[]).is_none());
    for bad in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN, f64::from_bits(0xfff0_0000_0000_0001)] {
        assert!(exact_sum_words(&words(&[1.0, bad])).is_none());
        assert!(exact_sum_jet(&words(&[1.0, 2.0]), &words(&[0.0, bad])).is_none());
    }
    let big = 2.0f64.powi(53);
    assert!(exact_sum_words(&words(&[big, 1.0, -big])).is_none());
    assert_eq!(exact_sum_words(&words(&[big, -big, 1.0])), Some(1.0f64.to_bits()));
    assert!(exact_sum_words(&words(&[f64::MAX, f64::MAX, -f64::MAX])).is_none());
    assert!(exact_sum_jet(&words(&[1.0, 1.0, 1.0]), &words(&[big, 1.0, -big])).is_none());
    // Two minimum positive subnormals add exactly.
    assert_eq!(exact_sum_words(&[1, 1]), Some(2));
    assert_eq!(exact_sum_words(&[0x8000_0000_0000_0001, 1]), Some(0));
    // +0 seed means the all-negative-zero fold returns +0.
    assert_eq!(exact_sum_words(&[(-0.0f64).to_bits(); 4]), Some(0));
}

#[test]
fn independent_fixed_grid_oracles() {
    let mut state = 0x72a0_20ac_a716_65cbu64;
    fn next(s: &mut u64) -> i64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((*s >> 32) % 2049) as i64 - 1024
    }
    for trial in 0..1024 {
        let n = trial % 65;
        let x: Vec<_> = (0..n).map(|_| next(&mut state)).collect();
        let d: Vec<_> = (0..n).map(|_| next(&mut state)).collect();
        let w: Vec<_> = x.iter().map(|&v| (v as f64 / 256.0).to_bits()).collect();
        let dw: Vec<_> = d.iter().map(|&v| (v as f64 / 256.0).to_bits()).collect();
        let r = exact_sum_jet(&w, &dw).unwrap();
        assert_eq!(f64::from_bits(r.value), x.iter().sum::<i64>() as f64 / 256.0);
        assert_eq!(f64::from_bits(r.tangent), d.iter().sum::<i64>() as f64 / 256.0);
        assert_eq!(r.input_count, n);
        for i in 0..n {
            assert_eq!(r.gradient_word(i), Some(1.0f64.to_bits()));
            assert_eq!(r.hvp_word(i), Some(0));
        }
        assert_eq!(r.gradient_word(n), None);
        assert_eq!(r.hvp_word(n), None);
    }
}
