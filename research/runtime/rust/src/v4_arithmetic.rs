//! Word-level dispatch used by the integer candidate provider in shaped V4.
//! No floating-point instructions or external oracle occur in this module.
use crate::native_guards::{finite_word, negate_word};
use crate::rounded_arithmetic::{rounded_div_words, rounded_mul_words, rounded_sqrt_words};
use crate::wide_rounded_arithmetic::{wide_add_words, wide_fma_words, wide_sub_words};

/// The ABI is CheckedScalarOp's tags, not the public graph packet tags.
/// Invalid operations return None; the candidate adapter turns that into NaN.
/// Overflow to infinity is a primitive result, but the existing checked
/// workspace separately rejects nonfinite results.
pub(crate) fn integer_candidate_words(op: u8, a: u64, b: u64, c: u64) -> Option<u64> {
    match op {
        0 => {
            if finite_word(a) {
                Some(negate_word(a))
            } else {
                None
            }
        }
        1 => rounded_mul_words(a, a),
        2 => rounded_div_words(0x3ff0_0000_0000_0000, a),
        3 => wide_add_words(a, b),
        4 => wide_sub_words(a, b),
        5 => rounded_mul_words(a, b),
        6 => rounded_div_words(a, b),
        7 => rounded_sqrt_words(a),
        8 => wide_fma_words(a, b, c),
        _ => None,
    }
}

/// Exact local forward jet and reverse score for the negation node, in
/// the existing scalar schedule's order (value, tangent, score, score tangent).
/// Preserve its signed-zero convention: 0 * a negative direction is -0.
/// The absent-word carrier is poison and cannot be turned into a valid result.
pub(crate) fn negation_node_words(a: Option<u64>, d: Option<u64>) -> Option<(u64, u64, u64, u64)> {
    match (a, d) {
        (Some(a), Some(d)) => {
            if !finite_word(a) || !finite_word(d) {
                return None;
            }
            Some((
                negate_word(a),
                negate_word(d),
                0xbff0_0000_0000_0000,
                if d >= 0x8000_0000_0000_0000 {
                    0x8000_0000_0000_0000
                } else {
                    0
                },
            ))
        }
        _ => None,
    }
}

/// The two scalar coordinates of the reverse negation update. A successful
/// result is finite; overflow and poison cannot be published. Unlike the
/// generic product-plus-add schedule, this rounds old - incoming only once.
fn finite_sub_word(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(a), Some(b)) => match wide_sub_words(a, b) {
            Some(v) if finite_word(v) => Some(v),
            _ => None,
        },
        _ => None,
    }
}

/// Both output coordinates are computed before either is committed to the
/// adjoint arena. The caller checks that the two spans have one lane each.
#[allow(clippy::question_mark)]
pub(crate) fn negation_pull_words(
    old: Option<u64>,
    old_tangent: Option<u64>,
    incoming: Option<u64>,
    incoming_tangent: Option<u64>,
) -> Option<(u64, u64)> {
    let v = match finite_sub_word(old, incoming) {
        Some(v) => v,
        None => return None,
    };
    let d = match finite_sub_word(old_tangent, incoming_tangent) {
        Some(d) => d,
        None => return None,
    };
    Some((v, d))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_negation_node_and_pullback_boundaries() {
        let plus = 0x3ff0_0000_0000_0000;
        let minus = 0xbff0_0000_0000_0000;
        let sign = 0x8000_0000_0000_0000;
        let max = f64::MAX.to_bits();
        for a in [0, sign, 1, 1 | sign, max, max | sign, plus, minus] {
            for d in [0, sign, 1, 1 | sign, max, max | sign, plus, minus] {
                assert_eq!(
                    negation_node_words(Some(a), Some(d)),
                    Some((a ^ sign, d ^ sign, minus, d & sign))
                );
            }
        }
        assert_eq!(negation_node_words(None, Some(0)), None);
        assert_eq!(
            negation_node_words(Some(f64::INFINITY.to_bits()), Some(0)),
            None
        );
        // Exponent gaps that the old bounded subtraction cannot certify.
        assert_eq!(
            negation_pull_words(Some(plus), Some(max), Some(1), Some(1)),
            Some((plus, max))
        );
        assert_eq!(
            negation_pull_words(Some(0), Some(0), Some(plus), Some(minus)),
            Some((minus, plus))
        );
        assert_eq!(
            negation_pull_words(Some(max), Some(0), Some(max | sign), Some(0)),
            None
        );
        assert_eq!(negation_pull_words(Some(0), None, Some(0), Some(0)), None);
        assert_eq!(
            negation_pull_words(Some(0), Some(max), Some(plus), Some(max | sign)),
            None
        );
        for op in 9..=255 {
            assert_eq!(integer_candidate_words(op, plus, plus, plus), None);
        }
        assert_eq!(integer_candidate_words(3, plus, 1, 0), Some(plus));
        assert_eq!(integer_candidate_words(4, plus, 1, 0), Some(plus));
        assert_eq!(integer_candidate_words(8, plus, plus, 1), Some(plus));
    }
}
