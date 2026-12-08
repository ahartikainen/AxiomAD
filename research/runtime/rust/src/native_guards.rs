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

/// Absolute SSA references must name a previously admitted register.
pub(crate) fn prior_reference(count: usize, reference: usize) -> bool {
    reference < count
}

/// The resource cap and output-index check used after checked count addition.
pub(crate) fn register_count_valid(count: usize, output: usize) -> bool {
    count <= LIMIT && output < count
}

pub(crate) fn vector_width_valid(width: usize) -> bool {
    width > 0 && width <= LIMIT
}

pub(crate) fn category_valid(levels: u32) -> bool {
    levels > 0
}

pub(crate) fn category_member(value: u32, levels: u32) -> bool {
    value < levels
}

/// Only real-valued scalar inputs may carry an active derivative.
pub(crate) fn activity_valid(is_real: bool, active: bool) -> bool {
    !active || is_real
}

/// Chronological inclusive lifetime admission.
pub(crate) fn lifetime_valid(previous: usize, first: usize, last: usize) -> bool {
    previous <= first && first <= last
}

/// A read at the same event as a write is NOT reusable.
pub(crate) fn lifetime_reusable(last: usize, first: usize) -> bool {
    last < first
}

/// A chronological validator stores the last expiration of each occupied
/// cell. Lifetime ordering is checked separately, before this transition.
pub(crate) fn cell_advance(previous: Option<usize>, first: usize, last: usize) -> Option<usize> {
    match previous {
        Some(end) if !lifetime_reusable(end, first) => None,
        _ => Some(last),
    }
}

/// Reject empty, overflowing or out-of-arena spans before slicing.
pub(crate) fn layout_end(capacity: usize, offset: usize, len: usize) -> Option<usize> {
    match offset.checked_add(len) {
        Some(end) if len > 0 && end <= capacity => Some(end),
        _ => None,
    }
}

/// Matrix data must have a positive row count and a resource-bounded product.
pub(crate) fn matrix_extent(rows: usize, cols: usize) -> Option<usize> {
    if rows == 0 {
        None
    } else {
        bounded_mul(rows, cols)
    }
}

/// Checked event for an admitted reverse instruction, independent of host word size.
pub(crate) fn reverse_event(count: usize, register: usize) -> Option<usize> {
    if count <= LIMIT && register < count {
        Some(2 * count - register)
    } else {
        None
    }
}

/// Final gradient-export event, strictly later than every reverse instruction.
pub(crate) fn export_event(count: usize) -> Option<usize> {
    if count <= LIMIT {
        Some(2 * count + 1)
    } else {
        None
    }
}

/// The actual typed integer SSA addition, with overflow rejected.
pub(crate) fn signed_add(a: i64, b: i64) -> Option<i64> {
    a.checked_add(b)
}

/// Take a nonempty prefix of an admitted free span. Return the exact remainder
/// (next offset, remaining length); an empty remainder is permitted.
// Keep explicit matches in the Charon/Aeneas extraction fragment.
#[allow(clippy::manual_map)]
pub(crate) fn split_span(
    capacity: usize,
    offset: usize,
    len: usize,
    take: usize,
) -> Option<(usize, usize)> {
    match layout_end(capacity, offset, len) {
        Some(_) if take <= len => match layout_end(capacity, offset, take) {
            Some(next) => Some((next, len - take)),
            None => None,
        },
        _ => None,
    }
}

/// Coalesce two nonempty, adjacent admitted free spans, with no gaps or wrap.
// Keep explicit matches in the Charon/Aeneas extraction fragment.
#[allow(clippy::manual_map)]
pub(crate) fn coalesce_spans(
    capacity: usize,
    left: usize,
    left_len: usize,
    right: usize,
    right_len: usize,
) -> Option<usize> {
    match layout_end(capacity, left, left_len) {
        Some(end) if end == right => match layout_end(capacity, right, right_len) {
            Some(end) => Some(end - left),
            None => None,
        },
        _ => None,
    }
}

/// Activity propagation for an instruction with two differentiable inputs.
pub(crate) fn binary_activity(left: bool, right: bool) -> bool {
    left || right
}

/// Inclusive last-use event: retaining an operand never shortens its lifetime.
pub(crate) fn retain_until(current: usize, event: usize) -> usize {
    if current < event {
        event
    } else {
        current
    }
}

/// Dense adjoint storage: inactive registers use no slot. The next count is
/// bounded independently of the caller's register-count invariant.
// Keep explicit matches in the Charon/Aeneas extraction fragment.
#[allow(clippy::manual_map)]
pub(crate) fn next_adjoint(count: usize, active: bool) -> Option<(Option<usize>, usize)> {
    if active {
        match bounded_add(count, 1) {
            Some(next) => Some((Some(count), next)),
            None => None,
        }
    } else if count <= LIMIT {
        Some((None, count))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocator_span_contract_boundaries() {
        let values = [0, 1, 2, LIMIT - 1, LIMIT, usize::MAX - 1, usize::MAX];
        for capacity in values {
            for offset in values {
                for len in values {
                    for take in values {
                        let expected = if take > 0
                            && take <= len
                            && offset as u128 + len as u128 <= capacity as u128
                        {
                            Some((offset + take, len - take))
                        } else {
                            None
                        };
                        assert_eq!(split_span(capacity, offset, len, take), expected);
                    }
                    for right in values {
                        for right_len in values {
                            let expected = if len > 0
                                && right_len > 0
                                && offset as u128 + len as u128 == right as u128
                                && right as u128 + right_len as u128 <= capacity as u128
                            {
                                Some(len + right_len)
                            } else {
                                None
                            };
                            assert_eq!(
                                coalesce_spans(capacity, offset, len, right, right_len),
                                expected
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn activity_retention_and_dense_adjoint_contracts() {
        let values = [0, 1, LIMIT - 1, LIMIT, LIMIT + 1, usize::MAX];
        for count in values {
            for active in [false, true] {
                let expected = if count > LIMIT || (active && count == LIMIT) {
                    None
                } else if active {
                    Some((Some(count), count + 1))
                } else {
                    Some((None, count))
                };
                assert_eq!(next_adjoint(count, active), expected);
                for right in [false, true] {
                    assert_eq!(binary_activity(active, right), active || right);
                }
            }
            for event in values {
                assert_eq!(retain_until(count, event), count.max(event));
            }
        }
    }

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
    fn v4_admission_matches_original_predicates() {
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
            assert_eq!(vector_width_valid(a), (1..=LIMIT).contains(&a));
            assert_eq!(export_event(a), (a <= LIMIT).then(|| 2 * a + 1));
            for b in values {
                assert_eq!(prior_reference(a, b), b < a);
                assert_eq!(register_count_valid(a, b), a <= LIMIT && b < a);
                assert_eq!(lifetime_reusable(a, b), a < b);
                assert_eq!(
                    matrix_extent(a, b),
                    if a == 0 { None } else { bounded_mul(a, b) }
                );
                assert_eq!(
                    reverse_event(a, b),
                    (a <= LIMIT && b < a).then(|| 2 * a - b)
                );
                for c in values {
                    assert_eq!(lifetime_valid(a, b, c), a <= b && b <= c);
                    assert_eq!(
                        layout_end(a, b, c),
                        b.checked_add(c).filter(|&e| c > 0 && e <= a)
                    );
                    for prev in [None, Some(a)] {
                        assert_eq!(
                            cell_advance(prev, b, c),
                            (!prev.is_some_and(|e| e >= b)).then_some(c)
                        );
                    }
                }
            }
        }
        for real in [false, true] {
            for active in [false, true] {
                assert_eq!(activity_valid(real, active), !active || real);
            }
        }
        for levels in [0, 1, 2, u32::MAX] {
            assert_eq!(category_valid(levels), levels != 0);
            for value in [0, 1, 2, u32::MAX - 1, u32::MAX] {
                assert_eq!(category_member(value, levels), value < levels);
            }
        }
    }

    #[test]
    fn v4_signed_add_boundaries() {
        let values = [
            i64::MIN,
            i64::MIN + 1,
            -2,
            -1,
            0,
            1,
            2,
            i64::MAX - 1,
            i64::MAX,
        ];
        for a in values {
            for b in values {
                let exact = i128::from(a) + i128::from(b);
                assert_eq!(signed_add(a, b), i64::try_from(exact).ok());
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
