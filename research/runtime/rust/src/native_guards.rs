//! Small pure guards shared by the native evaluator and Rust-to-Lean extraction.
//! Keep this module independent of allocation, parsing, and floating arithmetic.

pub(crate) const LIMIT: usize = 1_000_000;

pub(crate) fn bounded_mul(a: usize, b: usize) -> Option<usize> {
    match a.checked_mul(b) {
        Some(v) if v <= LIMIT => Some(v),
        _ => None,
    }
}

pub(crate) fn bounded_add(a: usize, b: usize) -> Option<usize> {
    match a.checked_add(b) {
        Some(v) if v <= LIMIT => Some(v),
        _ => None,
    }
}

/// Resolve a reverse-relative reference without an overflowing `r + 1`.
pub(crate) fn reverse_index(len: usize, r: usize) -> Option<usize> {
    if r < len {
        Some(len - r - 1)
    } else {
        None
    }
}

/// IEEE binary64: every all-ones exponent is nonfinite, regardless of sign
/// or payload. The division and remainder express constant bit extraction;
/// rustc can lower both to shifts/masks.
pub(crate) fn finite_word(word: u64) -> bool {
    word / 4_503_599_627_370_496 % 2048 != 2047
}

/// The exact-real logarithm domain, including positive subnormals.
pub(crate) fn positive_finite_word(word: u64) -> bool {
    word > 0 && word < 9_218_868_437_227_405_312
}

/// The exact-real reciprocal domain. Both signed zeros are rejected.
pub(crate) fn nonzero_finite_word(word: u64) -> bool {
    let magnitude = word % 9_223_372_036_854_775_808;
    magnitude > 0 && magnitude < 9_218_868_437_227_405_312
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounds_match_original_checked_arithmetic() {
        let values = [
            0,
            1,
            2,
            LIMIT - 1,
            LIMIT,
            LIMIT + 1,
            usize::MAX - 1,
            usize::MAX,
        ];
        for a in values {
            for b in values {
                assert_eq!(bounded_mul(a, b), a.checked_mul(b).filter(|v| *v <= LIMIT));
                assert_eq!(bounded_add(a, b), a.checked_add(b).filter(|v| *v <= LIMIT));
                assert_eq!(
                    reverse_index(a, b),
                    b.checked_add(1).and_then(|v| a.checked_sub(v))
                );
            }
        }
    }

    #[test]
    fn binary64_guards_match_standard_classification() {
        // Every exponent, both signs, and representative payload boundaries.
        for sign in [0u64, 1 << 63] {
            for exponent in 0..2048u64 {
                for fraction in [0, 1, 1 << 51, (1 << 52) - 1] {
                    let word = sign | (exponent << 52) | fraction;
                    let value = f64::from_bits(word);
                    assert_eq!(finite_word(word), value.is_finite());
                    assert_eq!(positive_finite_word(word), value.is_finite() && value > 0.0);
                    assert_eq!(nonzero_finite_word(word), value.is_finite() && value != 0.0);
                }
            }
        }
    }
}
