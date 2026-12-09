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

/// Advance every cell in an admitted half-open arena span. On rejection the
/// caller discards the scratch arena; the prefix already written may remain.
/// Bounds are checked here as well as by the layout admission code.
pub(crate) fn advance_span(
    cells: &mut [Option<usize>],
    start: usize,
    end: usize,
    first: usize,
    last: usize,
) -> bool {
    if start > end || end > cells.len() {
        return false;
    }
    let mut i = start;
    while i < end {
        match cell_advance(cells[i], first, last) {
            Some(expiration) => cells[i] = Some(expiration),
            None => return false,
        }
        i += 1;
    }
    true
}

/// The exact native bulk allocation record. The register identifies the
/// logical value; the validator checks its physical span and lifetime.
#[derive(Clone, Copy, Debug)]
pub struct LayoutEntry {
    pub register: usize,
    pub first: usize,
    /// Inclusive last event.
    pub last: usize,
    pub offset: usize,
    pub len: usize,
}

pub(crate) enum ArenaValidation {
    Valid,
    InvalidLayout,
    LiveOverlap,
    InvalidRegisterMapping,
}

/// Independently admit the actual planner's allocation sequence. The scratch
/// arena is discarded by the caller if admission fails. No heap/free-list
/// invariant is assumed by this validator.
pub(crate) fn validate_spans(cells: &mut [Option<usize>], xs: &[LayoutEntry]) -> ArenaValidation {
    let mut prev = 0;
    let mut i = 0;
    while i < xs.len() {
        let a = xs[i];
        let end = match layout_end(cells.len(), a.offset, a.len) {
            Some(e) => e,
            None => return ArenaValidation::InvalidLayout,
        };
        if !lifetime_valid(prev, a.first, a.last) {
            return ArenaValidation::InvalidLayout;
        }
        if !advance_span(cells, a.offset, end, a.first, a.last) {
            return ArenaValidation::LiveOverlap;
        }
        prev = a.first;
        i += 1;
    }
    ArenaValidation::Valid
}

/// The physical span consumed by the bulk executor, not a duplicate model.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Span {
    pub(crate) start: usize,
    pub(crate) len: usize,
}

/// Build the actual register-to-span table from admitted entries. Reject
/// duplicate and out-of-range register IDs rather than overwriting a slot.
/// The caller discards the table on rejection.
pub(crate) fn bind_layout_slots(slots: &mut [Option<Span>], xs: &[LayoutEntry]) -> bool {
    let mut i = 0;
    while i < xs.len() {
        let a = xs[i];
        if a.register >= slots.len() {
            return false;
        }
        if slots[a.register].is_some() {
            return false;
        }
        slots[a.register] = Some(Span {
            start: a.offset,
            len: a.len,
        });
        i += 1;
    }
    true
}

/// Combined certificate admission and construction of the actual execution
/// table. The scratch buffers are consumed only on success by the caller.
pub(crate) fn admit_layout(
    cells: &mut [Option<usize>],
    slots: &mut [Option<Span>],
    xs: &[LayoutEntry],
) -> ArenaValidation {
    match validate_spans(cells, xs) {
        ArenaValidation::Valid => {
            if bind_layout_slots(slots, xs) {
                ArenaValidation::Valid
            } else {
                ArenaValidation::InvalidRegisterMapping
            }
        }
        status => status,
    }
}

/// Required logical lifetime, independent of the allocator's physical choice.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LifetimeRequirement {
    pub(crate) first: usize,
    pub(crate) last: usize,
    pub(crate) len: usize,
}

/// The claimed inverse must point to an entry with exactly the requested
/// register, width and inclusive lifetime; absent requests must stay absent.
pub(crate) fn requirement_matches(
    register: usize,
    requirement: Option<LifetimeRequirement>,
    index: Option<usize>,
    xs: &[LayoutEntry],
) -> bool {
    match (requirement, index) {
        (None, None) => true,
        (Some(q), Some(i)) => {
            if i >= xs.len() {
                return false;
            }
            let a = xs[i];
            a.register == register && a.first == q.first && a.last == q.last && a.len == q.len
        }
        _ => false,
    }
}

/// Every actual entry must be named by the inverse: duplicates and extras
/// cannot hide behind an otherwise correct required-register lookup.
pub(crate) fn inverse_matches(index: usize, a: LayoutEntry, inverse: &[Option<usize>]) -> bool {
    if a.register >= inverse.len() {
        return false;
    }
    let claimed = inverse[a.register];
    match claimed {
        Some(i) => i == index,
        None => false,
    }
}

pub(crate) fn check_required_rows(
    required: &[Option<LifetimeRequirement>],
    xs: &[LayoutEntry],
    inverse: &[Option<usize>],
) -> bool {
    if required.len() != inverse.len() {
        return false;
    }
    let mut i = 0;
    while i < required.len() {
        if !requirement_matches(i, required[i], inverse[i], xs) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn check_inverse_rows(xs: &[LayoutEntry], inverse: &[Option<usize>]) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if !inverse_matches(i, xs[i], inverse) {
            return false;
        }
        i += 1;
    }
    true
}

/// Independently check both directions of the allocation bijection. The
/// inverse is untrusted allocator output. This performs no allocations.
pub(crate) fn check_layout_requirements(
    required: &[Option<LifetimeRequirement>],
    xs: &[LayoutEntry],
    inverse: &[Option<usize>],
) -> bool {
    check_required_rows(required, xs, inverse) && check_inverse_rows(xs, inverse)
}

/// Single admission boundary: accept only the complete requested logical
/// layout and an independently valid physical allocation/table. None denotes
/// a requirement mismatch, distinct from physical admission errors.
pub(crate) fn admit_required_layout(
    required: &[Option<LifetimeRequirement>],
    xs: &[LayoutEntry],
    inverse: &[Option<usize>],
    cells: &mut [Option<usize>],
    slots: &mut [Option<Span>],
) -> Option<ArenaValidation> {
    if slots.len() != required.len() || !check_layout_requirements(required, xs, inverse) {
        return None;
    }
    Some(admit_layout(cells, slots, xs))
}

#[cfg(test)]
mod requirement_tests {
    use super::*;

    // Independent lookup by register, without trusting the inverse or the
    // checker's traversal order. Physical validity is a separate predicate.
    fn oracle(
        required: &[Option<LifetimeRequirement>],
        xs: &[LayoutEntry],
        inverse: &[Option<usize>],
    ) -> bool {
        if required.len() != inverse.len() || xs.iter().any(|a| a.register >= required.len()) {
            return false;
        }
        for (reg, q) in required.iter().enumerate() {
            let mut matching = xs.iter().enumerate().filter(|(_, a)| a.register == reg);
            let first = matching.next();
            if matching.next().is_some() {
                return false;
            }
            match (q, first) {
                (None, None) if inverse[reg].is_none() => {}
                (Some(q), Some((index, a)))
                    if (a.first, a.last, a.len) == (q.first, q.last, q.len)
                        && inverse[reg] == Some(index) => {}
                _ => return false,
            }
        }
        true
    }

    #[test]
    fn required_layout_matches_independent_register_oracle() {
        let reqs = [
            None,
            Some(LifetimeRequirement {
                first: 0,
                last: 0,
                len: 1,
            }),
            Some(LifetimeRequirement {
                first: 0,
                last: 1,
                len: 1,
            }),
            Some(LifetimeRequirement {
                first: 1,
                last: 1,
                len: 2,
            }),
        ];
        let mut entries = Vec::new();
        for register in 0..=2 {
            for first in 0..=1 {
                for last in 0..=1 {
                    for len in 1..=2 {
                        entries.push(LayoutEntry {
                            register,
                            first,
                            last,
                            offset: 0,
                            len,
                        });
                    }
                }
            }
        }
        let indices = [None, Some(0), Some(1), Some(2), Some(usize::MAX)];
        for q in reqs {
            for t in reqs {
                let required = [q, t];
                for i in indices {
                    for j in indices {
                        let inverse = [i, j];
                        let check = |xs: &[LayoutEntry]| {
                            assert_eq!(
                                check_layout_requirements(&required, xs, &inverse),
                                oracle(&required, xs, &inverse)
                            );
                        };
                        check(&[]);
                        for &a in &entries {
                            check(&[a]);
                            for &b in &entries {
                                check(&[a, b]);
                            }
                        }
                    }
                }
            }
        }
        assert!(check_layout_requirements(&[], &[], &[]));
        assert!(!check_layout_requirements(&[None], &[], &[]));
        assert!(!check_layout_requirements(&[], &[], &[None]));
    }

    #[test]
    fn required_admission_separates_logical_and_physical_failures() {
        let q = LifetimeRequirement {
            first: 0,
            last: 2,
            len: 1,
        };
        let required = [Some(q), Some(q), None];
        let a = LayoutEntry {
            register: 0,
            first: 0,
            last: 2,
            offset: 0,
            len: 1,
        };
        let b = LayoutEntry {
            register: 1,
            first: 0,
            last: 2,
            offset: 1,
            len: 1,
        };
        let inverse = [Some(0), Some(1), None];
        let mut cells = [None; 2];
        let mut slots = [None; 3];
        let wrong_width = LayoutEntry { len: 2, ..b };
        assert!(admit_required_layout(
            &required,
            &[a, wrong_width],
            &inverse,
            &mut cells,
            &mut slots
        )
        .is_none());
        assert_eq!(cells, [None; 2]);
        assert_eq!(slots, [None; 3]);
        assert!(
            admit_required_layout(&required, &[a, b], &inverse, &mut cells, &mut slots[..2])
                .is_none()
        );
        assert_eq!(cells, [None; 2]);
        assert_eq!(slots, [None; 3]);
        let overlap = LayoutEntry { offset: 0, ..b };
        assert!(matches!(
            admit_required_layout(&required, &[a, overlap], &inverse, &mut cells, &mut slots),
            Some(ArenaValidation::LiveOverlap)
        ));
        assert_eq!(slots, [None; 3]);
        cells.fill(None);
        assert!(matches!(
            admit_required_layout(&required, &[a, b], &inverse, &mut cells, &mut slots),
            Some(ArenaValidation::Valid)
        ));
        assert_eq!(
            slots,
            [
                Some(Span { start: 0, len: 1 }),
                Some(Span { start: 1, len: 1 }),
                None
            ]
        );
    }
}

#[cfg(test)]
mod arena_loop_tests {
    use super::*;

    #[test]
    fn span_loop_matches_independent_cell_oracle() {
        let values = [None, Some(0), Some(1), Some(usize::MAX)];
        for a in values {
            for b in values {
                for start in [0, 1, 2, 3, usize::MAX] {
                    for end in [0, 1, 2, 3, usize::MAX] {
                        for first in [0, 1, 2, usize::MAX] {
                            let original = [a, b];
                            let mut actual = original;
                            let mut expected = original;
                            let accepted = if start <= end && end <= expected.len() {
                                let mut success = true;
                                for old in &mut expected[start..end] {
                                    if old.is_some_and(|e| e >= first) {
                                        success = false;
                                        break;
                                    }
                                    *old = Some(usize::MAX);
                                }
                                success
                            } else {
                                false
                            };
                            assert_eq!(
                                advance_span(&mut actual, start, end, first, usize::MAX),
                                accepted
                            );
                            assert_eq!(actual, expected);
                        }
                    }
                }
            }
        }
    }

    // Independent pairwise oracle, not the chronological expiration algorithm.
    fn global_admission(xs: &[LayoutEntry], capacity: usize, n: usize) -> bool {
        xs.iter().enumerate().all(|(k, a)| {
            a.register < n
                && a.first <= a.last
                && a.len != 0
                && a.offset as u128 + a.len as u128 <= capacity as u128
                && xs[..k].iter().all(|p| {
                    p.register != a.register
                        && p.first <= a.first
                        && (p.last < a.first
                            || p.offset as u128 + p.len as u128 <= a.offset as u128
                            || a.offset as u128 + a.len as u128 <= p.offset as u128)
                })
        })
    }

    fn check_certificate(xs: &[LayoutEntry]) {
        let mut cells = [None; 2];
        let mut slots = [None; 3];
        let actual = matches!(
            admit_layout(&mut cells, &mut slots, xs),
            ArenaValidation::Valid
        );
        assert_eq!(
            actual,
            global_admission(xs, cells.len(), slots.len()),
            "{xs:?}"
        );
        if actual {
            // Check the actual execution table and every physical cell using
            // the independent list of certificate entries.
            for (r, slot) in slots.iter().enumerate() {
                let expected = xs.iter().find(|a| a.register == r).map(|a| Span {
                    start: a.offset,
                    len: a.len,
                });
                assert_eq!(*slot, expected);
            }
            for (j, cell) in cells.iter().enumerate() {
                let expected = xs
                    .iter()
                    .filter(|a| a.offset <= j && j < a.offset + a.len)
                    .map(|a| a.last)
                    .max();
                assert_eq!(*cell, expected);
            }
        }
    }

    #[test]
    fn bulk_admission_and_mapping_match_global_pairwise_oracle() {
        let mut entries = Vec::new();
        for register in 0..=3 {
            for first in 0..=2 {
                for last in 0..=2 {
                    for offset in 0..=2 {
                        for len in 0..=2 {
                            entries.push(LayoutEntry {
                                register,
                                first,
                                last,
                                offset,
                                len,
                            });
                        }
                    }
                }
            }
        }
        check_certificate(&[]);
        for &a in &entries {
            check_certificate(&[a]);
            for &b in &entries {
                check_certificate(&[a, b]);
            }
        }
        let valid: Vec<_> = entries
            .into_iter()
            .filter(|a| global_admission(&[*a], 2, 3))
            .collect();
        for &a in &valid {
            for &b in &valid {
                for &c in &valid {
                    check_certificate(&[a, b, c]);
                }
            }
        }
    }

    #[test]
    fn combined_validator_rejects_bad_registers_and_honors_initial_state() {
        let a = LayoutEntry {
            register: 0,
            first: 1,
            last: 1,
            offset: 0,
            len: 1,
        };
        let b = LayoutEntry {
            register: 0,
            first: 2,
            last: 2,
            offset: 0,
            len: 1,
        };
        assert!(matches!(
            admit_layout(&mut [None], &mut [None], &[a, b]),
            ArenaValidation::InvalidRegisterMapping
        ));
        assert!(matches!(
            admit_layout(&mut [Some(1)], &mut [None], &[a]),
            ArenaValidation::LiveOverlap
        ));
        assert!(matches!(
            admit_layout(&mut [Some(0)], &mut [Some(Span { start: 0, len: 1 })], &[a]),
            ArenaValidation::InvalidRegisterMapping
        ));
        assert!(matches!(
            admit_layout(&mut [Some(0)], &mut [None], &[a]),
            ArenaValidation::Valid
        ));
        assert!(matches!(
            admit_layout(&mut [None], &mut [], &[a]),
            ArenaValidation::InvalidRegisterMapping
        ));
    }
}

/// One logical primal read and its inclusive schedule event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReadEvent {
    pub(crate) register: usize,
    pub(crate) event: usize,
}

/// Update one logical register, rejecting a missing register before indexing.
pub(crate) fn retain_read(last: &mut [usize], read: ReadEvent) -> bool {
    if read.register >= last.len() {
        return false;
    }
    last[read.register] = retain_until(last[read.register], read.event);
    true
}

/// Fold a stream of logical read events into inclusive last-use bounds.
/// Failure may leave the processed prefix applied; callers discard it.
pub(crate) fn retain_reads(last: &mut [usize], reads: &[ReadEvent]) -> bool {
    let mut i = 0;
    while i < reads.len() {
        if !retain_read(last, reads[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Earliest arrival of an adjoint, including the output seed.
pub(crate) fn first_arrival(old: Option<usize>, event: usize) -> usize {
    match old {
        Some(v) if v <= event => v,
        _ => event,
    }
}

/// Activity of a single optional operand. Invalid indices are rejected even
/// when the other operand is already active.
pub(crate) fn operand_activity(active: &[bool], operand: Option<usize>) -> Option<bool> {
    match operand {
        None => Some(false),
        Some(a) if a < active.len() => Some(active[a]),
        _ => None,
    }
}

// Explicit match is part of the extraction-friendly Rust fragment.
#[allow(clippy::manual_map)]
pub(crate) fn pair_activity(active: &[bool], a: Option<usize>, b: Option<usize>) -> Option<bool> {
    match operand_activity(active, a) {
        None => None,
        Some(x) => match operand_activity(active, b) {
            None => None,
            Some(y) => Some(binary_activity(x, y)),
        },
    }
}

/// Bulk graph activity descriptor, indexed by destination SSA register.
/// Inputs have no descriptor semantics; their activity is supplied externally.
#[derive(Clone, Copy)]
pub(crate) struct ActivityRow {
    pub(crate) a: Option<usize>,
    pub(crate) b: Option<usize>,
}

pub(crate) fn prior_optional(register: usize, operand: Option<usize>) -> bool {
    match operand {
        None => true,
        Some(a) => prior_reference(register, a),
    }
}

/// Evaluate a single row from the already computed SSA prefix.
pub(crate) fn activity_step(active: &mut [bool], row: ActivityRow, register: usize) -> bool {
    if register >= active.len()
        || !prior_optional(register, row.a)
        || !prior_optional(register, row.b)
    {
        return false;
    }
    match pair_activity(active, row.a, row.b) {
        Some(value) => {
            active[register] = value;
            true
        }
        None => false,
    }
}

/// Full oldest-first activity propagation on admitted bulk operand rows.
/// Input activity is preserved. Invalid descriptors are rejected.
pub(crate) fn propagate_activity(active: &mut [bool], rows: &[ActivityRow], inputs: usize) -> bool {
    if active.len() != rows.len() || inputs > active.len() {
        return false;
    }
    let mut i = inputs;
    while i < rows.len() {
        if !activity_step(active, rows[i], i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Extend exactly the input adjoint prefix to the gradient-export event.
pub(crate) fn export_prefix(last: &mut [usize], inputs: usize, event: usize) -> bool {
    if inputs > last.len() {
        return false;
    }
    let mut i = 0;
    while i < inputs {
        last[i] = event;
        i += 1;
    }
    true
}

/// A missing first-use event is an absent adjoint; present rows must be valid.
pub(crate) fn requirement_row(
    first: Option<usize>,
    last: usize,
    width: usize,
) -> Option<Option<LifetimeRequirement>> {
    match first {
        None => Some(None),
        Some(begin) if begin <= last && vector_width_valid(width) => {
            Some(Some(LifetimeRequirement {
                first: begin,
                last,
                len: width,
            }))
        }
        _ => None,
    }
}

/// Construct the exact logical requirement table from schedule bounds and widths.
/// Missing first-use events represent absent adjoints. Primal callers supply
/// each register's birth event. Rejection may leave the prefix initialized.
pub(crate) fn build_requirements(
    out: &mut [Option<LifetimeRequirement>],
    first: &[Option<usize>],
    last: &[usize],
    widths: &[usize],
) -> bool {
    if out.len() != first.len() || out.len() != last.len() || out.len() != widths.len() {
        return false;
    }
    let mut i = 0;
    while i < out.len() {
        match requirement_row(first[i], last[i], widths[i]) {
            None => return false,
            Some(row) => out[i] = row,
        }
        i += 1;
    }
    true
}

pub(crate) fn retain_optional(last: &mut [usize], operand: Option<usize>, event: usize) -> bool {
    match operand {
        None => true,
        Some(register) => retain_read(last, ReadEvent { register, event }),
    }
}

/// The forward event for a bulk SSA row is its destination register.
pub(crate) fn forward_step(last: &mut [usize], row: ActivityRow, register: usize) -> bool {
    if register >= last.len()
        || !prior_optional(register, row.a)
        || !prior_optional(register, row.b)
    {
        return false;
    }
    retain_optional(last, row.a, register) && retain_optional(last, row.b, register)
}

/// All forward reads and the output read, with no materialized edge list.
/// The caller initializes each last-use cell to the register's birth event.
pub(crate) fn forward_lifetimes(
    last: &mut [usize],
    rows: &[ActivityRow],
    inputs: usize,
    output: usize,
) -> bool {
    if last.len() != rows.len() || inputs > last.len() || output >= last.len() {
        return false;
    }
    let mut i = inputs;
    while i < rows.len() {
        if !forward_step(last, rows[i], i) {
            return false;
        }
        i += 1;
    }
    retain_read(
        last,
        ReadEvent {
            register: output,
            event: rows.len(),
        },
    )
}

/// Retain the earliest adjoint arrival of an active optional operand.
/// Missing operands and inactive operands do not receive adjoints.
pub(crate) fn mark_arrival(
    first: &mut [Option<usize>],
    active: &[bool],
    operand: Option<usize>,
    event: usize,
) -> bool {
    match operand {
        None => true,
        Some(a) => {
            if a >= first.len() || a >= active.len() {
                return false;
            }
            if active[a] {
                first[a] = Some(first_arrival(first[a], event));
            }
            true
        }
    }
}

/// One descending reverse-graph step. Validate references even for unreachable rows.
pub(crate) fn reverse_arrival_step(
    first: &mut [Option<usize>],
    active: &[bool],
    row: ActivityRow,
    register: usize,
    event: usize,
) -> bool {
    if first.len() != active.len()
        || register >= first.len()
        || !prior_optional(register, row.a)
        || !prior_optional(register, row.b)
    {
        return false;
    }
    match first[register] {
        None => true,
        Some(_) => {
            mark_arrival(first, active, row.a, event)
                && mark_arrival(first, active, row.b, event)
        }
    }
}

/// Checked reverse event and arrival update for an SSA row.
pub(crate) fn reverse_arrival_at(
    first: &mut [Option<usize>],
    active: &[bool],
    row: ActivityRow,
    count: usize,
    register: usize,
) -> bool {
    match reverse_event(count, register) {
        None => false,
        Some(event) => reverse_arrival_step(first, active, row, register, event),
    }
}

/// Complete descending traversal of normalized SSA rows. The caller supplies
/// the initial arrivals (normally only the active output seed). On rejection
/// scratch state may contain a processed suffix; it must not be used.
pub(crate) fn reverse_arrivals(
    first: &mut [Option<usize>],
    active: &[bool],
    rows: &[ActivityRow],
    inputs: usize,
) -> bool {
    let n = rows.len();
    if first.len() != n || active.len() != n || inputs > n || n > LIMIT {
        return false;
    }
    let mut i = n;
    while inputs < i {
        i -= 1;
        if !reverse_arrival_at(first, active, rows[i], n, i) {
            return false;
        }
    }
    true
}

/// Last use of an adjoint: input export, reached reverse instruction, or
/// zero for an absent noninput. The input prefix is assigned even if absent;
/// build_requirements excludes cells with no first arrival.
pub(crate) fn adjoint_end_at(
    count: usize,
    inputs: usize,
    register: usize,
    first: Option<usize>,
) -> Option<usize> {
    if inputs > count || !register_count_valid(count, register) {
        return None;
    }
    if register < inputs {
        export_event(count)
    } else {
        match first {
            None => Some(0),
            Some(_) => reverse_event(count, register),
        }
    }
}

/// Construct every adjoint endpoint from the admitted arrival table.
pub(crate) fn adjoint_ends(last: &mut [usize], first: &[Option<usize>], inputs: usize) -> bool {
    let n = first.len();
    if last.len() != n || inputs > n || n > LIMIT {
        return false;
    }
    let event = match export_event(n) {
        None => return false,
        Some(e) => e,
    };
    if !export_prefix(last, inputs, event) {
        return false;
    }
    let mut i = inputs;
    while i < n {
        match adjoint_end_at(n, inputs, i, first[i]) {
            Some(e) => last[i] = e,
            None => return false,
        }
        i += 1;
    }
    true
}

/// Read policy of a normalized bulk reverse operation. Fixed-data score
/// kernels read a separate score arena, not the primal operand arena.
#[derive(Clone, Copy)]
pub(crate) enum PrimalReadKind {
    None,
    Cross,
    First,
    Output,
}

/// Primal reads for one reached reverse row. For cross derivatives the
/// opposite operand is retained only when the destination is active.
pub(crate) fn reverse_primal_reads(
    kind: PrimalReadKind,
    row: ActivityRow,
    register: usize,
    active_a: bool,
    active_b: bool,
) -> ActivityRow {
    match kind {
        PrimalReadKind::None => ActivityRow { a: None, b: None },
        PrimalReadKind::Cross => ActivityRow {
            a: if active_b { row.a } else { None },
            b: if active_a { row.b } else { None },
        },
        PrimalReadKind::First => ActivityRow { a: row.a, b: None },
        PrimalReadKind::Output => ActivityRow { a: Some(register), b: None },
    }
}

/// Apply two optional reads at the same inclusive event. On failure the
/// first update may have happened; callers discard a rejected schedule.
pub(crate) fn retain_pair(last: &mut [usize], selected: ActivityRow, event: usize) -> bool {
    retain_optional(last, selected.a, event) && retain_optional(last, selected.b, event)
}

/// One reverse primal lifetime update. Validate the SSA operands even when
/// unreachable; activity and arrival are read from the admitted graph tables.
pub(crate) fn reverse_read_step(
    last: &mut [usize],
    first: &[Option<usize>],
    active: &[bool],
    row: ActivityRow,
    kind: PrimalReadKind,
    register: usize,
) -> bool {
    let n = last.len();
    if first.len() != n || active.len() != n || register >= n
        || !prior_optional(register, row.a) || !prior_optional(register, row.b)
    {
        return false;
    }
    let event = match reverse_event(n, register) {
        Some(e) => e,
        None => return false,
    };
    match first[register] {
        None => true,
        Some(_) => {
            let aa = match operand_activity(active, row.a) {
                Some(v) => v,
                None => return false,
            };
            let ab = match operand_activity(active, row.b) {
                Some(v) => v,
                None => return false,
            };
            let selected = reverse_primal_reads(kind, row, register, aa, ab);
            retain_pair(last, selected, event)
        }
    }
}

/// Complete reverse primal-read scan. Arrival and activity tables are fixed.
/// Max retention is independent of traversal order, so scan oldest first.
/// No per-edge buffer is allocated. Invalid normalized schedules are rejected.
pub(crate) fn reverse_lifetimes(
    last: &mut [usize],
    first: &[Option<usize>],
    active: &[bool],
    rows: &[ActivityRow],
    kinds: &[PrimalReadKind],
    inputs: usize,
) -> bool {
    let n = rows.len();
    if last.len() != n || first.len() != n || active.len() != n
        || kinds.len() != n || inputs > n || n > LIMIT
    {
        return false;
    }
    let mut i = inputs;
    while i < n {
        if !reverse_read_step(last, first, active, rows[i], kinds[i], i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Fill a nonempty admitted span with the supplied value. This is the actual
/// generic write loop used for floating and directional adjoint zeroing.
pub(crate) fn fill_span<T: Copy>(cells: &mut [T], span: Span, value: T) -> bool {
    let end = match layout_end(cells.len(), span.start, span.len) {
        Some(end) => end,
        None => return false,
    };
    let mut i = span.start;
    while i < end {
        cells[i] = value;
        i += 1;
    }
    true
}

/// The execution plan's actual adjoint initialization entry.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InitEvent {
    pub(crate) event: usize,
    pub(crate) span: Span,
}

/// Exact projection of an admitted chronological allocation entry.
pub(crate) fn init_event_from_entry(entry: LayoutEntry) -> InitEvent {
    InitEvent {
        event: entry.first,
        span: Span { start: entry.offset, len: entry.len },
    }
}

/// The admitted allocation certificate is already chronological and complete.
/// Preserve its order and spans rather than independently sorting a second list.
pub(crate) fn build_init_events(out: &mut [InitEvent], entries: &[LayoutEntry]) -> bool {
    if out.len() != entries.len() {
        return false;
    }
    let mut i = 0;
    while i < entries.len() {
        out[i] = init_event_from_entry(entries[i]);
        i += 1;
    }
    true
}

/// Seed the scalar output adjoint with the supplied unit value. An absent
/// output adjoint needs no write; other widths and invalid spans are rejected.
pub(crate) fn seed_adjoint<T: Copy>(cells: &mut [T], output: Option<Span>, one: T) -> bool {
    match output {
        None => true,
        Some(span) if span.len == 1 => fill_span(cells, span, one),
        _ => false,
    }
}

/// Initialize every due span from the cursor, stopping at the first future
/// event. Invalid cursors/spans are rejected. The workspace is not published
/// on rejection; the already processed prefix may have been zeroed.
pub(crate) fn initialize_due<T: Copy>(
    cells: &mut [T], init: &[InitEvent], cursor: usize, event: usize, zero: T,
) -> Option<usize> {
    if cursor > init.len() {
        return None;
    }
    let mut i = cursor;
    while i < init.len() {
        let entry = init[i];
        if entry.event > event {
            break;
        }
        if !fill_span(cells, entry.span, zero) {
            return None;
        }
        i += 1;
    }
    Some(i)
}

/// Translate an admitted source span into coordinates of the left or right
/// slice surrounding a distinct destination. The admission proof guarantees
/// bounded, disjoint spans; no new run-time branch/check is required here.
#[inline]
pub(crate) fn source_range(dst: Span, src: Span) -> (bool, usize, usize) {
    let end = src.start + src.len;
    if end <= dst.start {
        (true, src.start, end)
    } else {
        let dst_end = dst.start + dst.len;
        (false, src.start - dst_end, end - dst_end)
    }
}

/// Abstract accumulation arithmetic; its concrete floating-point instances
/// need a separate numerical refinement. The traversal below is shared.
pub(crate) trait AdjointValue: Copy {
    fn add_contribution(self, contribution: Self) -> Self;
    fn add_weighted(self, weight: Self, lane: Self) -> Self;
}

/// The sum pullback contributes the same cotangent to every input lane.
/// Apply each contribution exactly once, in increasing lane order.
#[inline]
pub(crate) fn accumulate_broadcast<T: AdjointValue>(dst: &mut [T], contribution: T) {
    let mut i = 0;
    while i < dst.len() {
        dst[i] = dst[i].add_contribution(contribution);
        i += 1;
    }
}

/// Ordered score accumulation with the original zip semantics. Every
/// common lane is updated once; a longer destination suffix is unchanged.
#[inline]
pub(crate) fn accumulate_weighted<T: AdjointValue>(dst: &mut [T], src: &[T], weight: T) {
    let mut i = 0;
    while i < dst.len() && i < src.len() {
        dst[i] = dst[i].add_weighted(weight, src[i]);
        i += 1;
    }
}

/// The actual input descriptor used by preparation, input loading and export.
#[derive(Clone, Copy)]
pub(crate) struct InputSlot {
    pub(crate) primal: Span,
    pub(crate) adj: Option<Span>,
    pub(crate) active: bool,
}

/// Copy a nonempty source span to a checked destination span of equal width.
/// Invalid bounds reject before any write.
#[inline]
pub(crate) fn copy_span<T: Copy>(dst: &mut [T], to: Span, src: &[T], from: Span) -> bool {
    if to.len != from.len || layout_end(dst.len(), to.start, to.len).is_none()
        || layout_end(src.len(), from.start, from.len).is_none() {
        return false;
    }
    let mut i = 0;
    while i < to.len {
        dst[to.start + i] = src[from.start + i];
        i += 1;
    }
    true
}

/// Export one active input, copying its live adjoint or filling its exact
/// width with the supplied zero. Inactive inputs consume no output cells.
#[inline]
#[allow(clippy::question_mark)] // explicit Option match for Rust-to-Lean extraction
pub(crate) fn export_input<T: Copy>(
    dst: &mut [T], src: &[T], input: InputSlot, cursor: usize, zero: T,
) -> Option<usize> {
    if !input.active {
        return Some(cursor);
    }
    let to = Span { start: cursor, len: input.primal.len };
    let end = match layout_end(dst.len(), to.start, to.len) {
        Some(end) => end,
        None => return None,
    };
    match input.adj {
        Some(from) => {
            if copy_span(dst, to, src, from) { Some(end) } else { None }
        }
        None => {
            if fill_span(dst, to, zero) { Some(end) } else { None }
        }
    }
}

/// Export the active input gradient in original input order. Reject a bad
/// descriptor or a gradient length mismatch, publishing no result on failure.
pub(crate) fn export_gradient<T: Copy>(
    dst: &mut [T], src: &[T], inputs: &[InputSlot], zero: T,
) -> bool {
    let mut cursor = 0;
    let mut i = 0;
    while i < inputs.len() {
        cursor = match export_input(dst, src, inputs[i], cursor, zero) {
            Some(next) => next,
            None => return false,
        };
        i += 1;
    }
    cursor == dst.len()
}

#[cfg(test)]
mod export_tests {
    use super::*;

    // Noncommutative updates distinguish missed, duplicated, reordered or
    // swapped arguments, without relying on real/float arithmetic identities.
    impl AdjointValue for i64 {
        fn add_contribution(self, contribution: Self) -> Self {
            self * 31 + contribution
        }
        fn add_weighted(self, weight: Self, lane: Self) -> Self {
            self * 31 + weight * 7 + lane
        }
    }

    #[test]
    fn ordered_accumulation_matches_independent_oracle() {
        let mut cases = 0;
        for n in 0..=8 {
            for m in 0..=8 {
                for w in -2..=2 {
                    for v in -2..=2 {
                        let initial: Vec<i64> = (0..n as i64).map(|i| i - 3).collect();
                        let src: Vec<i64> = (0..m as i64).map(|i| 2 - i).collect();
                        let mut actual = initial.clone();
                        accumulate_broadcast(&mut actual, w);
                        accumulate_broadcast(&mut actual, v);
                        let expected: Vec<_> = initial.iter().map(|x| (31 * x + w) * 31 + v).collect();
                        assert_eq!(actual, expected);
                        actual.clone_from(&initial);
                        accumulate_weighted(&mut actual, &src, w);
                        accumulate_weighted(&mut actual, &src, v);
                        let expected: Vec<_> = initial.iter().enumerate().map(|(i, x)| {
                            src.get(i).map_or(*x, |y| (31 * x + 7 * w + y) * 31 + 7 * v + y)
                        }).collect();
                        assert_eq!(actual, expected);
                        cases += 1;
                    }
                }
            }
        }
        println!("ordered accumulation oracle cases: {cases}");
    }

    #[test]
    fn checked_copy_and_gradient_export_against_oracle() {
        let src = [17i64, 23, 31, 47];
        let mut copy_cases = 0;
        for n in 0..=5 {
            for a in 0..=6 {
                for b in 0..=6 {
                    for w in 0..=6 {
                        for v in 0..=6 {
                            let mut dst = vec![-9; n];
                            let mut expected = dst.clone();
                            let valid = w > 0 && w == v && a + w <= n && b + v <= src.len();
                            if valid {
                                expected[a..a+w].copy_from_slice(&src[b..b+v]);
                            }
                            assert_eq!(copy_span(&mut dst, Span { start: a, len: w }, &src, Span { start: b, len: v }), valid);
                            assert_eq!(dst, expected);
                            copy_cases += 1;
                        }
                    }
                }
            }
        }
        // Independent concatenation oracle, including deliberately invalid
        // inactive rows, disconnected inputs, invalid widths and aliasing
        // sources (legal because the source arena is immutable).
        let mut rows = Vec::new();
        for active in [false, true] {
            for width in 0..=3 {
                rows.push(InputSlot { primal: Span { start: usize::MAX, len: width }, adj: None, active });
                for start in [0, 1, 3, 5, usize::MAX] {
                    for len in 0..=3 {
                        rows.push(InputSlot { primal: Span { start: 9, len: width }, adj: Some(Span { start, len }), active });
                    }
                }
            }
        }
        let mut export_cases = 0;
        for first in &rows {
            for second in &rows {
                let inputs = [*first, *second];
                let mut expected = Vec::new();
                let mut valid = true;
                for input in inputs.iter().filter(|x| x.active) {
                    let width = input.primal.len;
                    if width == 0 { valid = false; break; }
                    match input.adj {
                        None => expected.resize(expected.len()+width, 0),
                        Some(span) => {
                            let slice = span.start.checked_add(span.len).and_then(|end| src.get(span.start..end));
                            if let Some(slice) = slice.filter(|s| s.len() == width) {
                                expected.extend_from_slice(slice);
                            } else { valid = false; break; }
                        }
                    }
                }
                for n in 0..=6 {
                    let mut dst = vec![-9; n];
                    let admitted = valid && expected.len() == n;
                    assert_eq!(export_gradient(&mut dst, &src, &inputs, 0), admitted);
                    if admitted { assert_eq!(dst, expected); }
                    export_cases += 1;
                }
            }
        }
        let mut dst = [99i64; 1];
        assert!(!copy_span(&mut dst, Span { start: usize::MAX, len: 1 }, &src, Span { start: 0, len: 1 }));
        assert_eq!(dst, [99]);
        assert!(export_gradient::<i64>(&mut [], &src, &[], 0));
        assert!(!export_gradient(&mut dst, &src, &[], 0));
        println!("checked copy oracle cases: {copy_cases}");
        println!("gradient export oracle cases: {export_cases}");
    }
}

#[cfg(test)]
mod schedule_tests {
    use super::*;

    #[test]
    fn reverse_lifetimes_against_independent_oracle() {
        let policies = [PrimalReadKind::None, PrimalReadKind::Cross,
            PrimalReadKind::First, PrimalReadKind::Output];
        let mut cases = 0usize;
        for n in 0usize..=3 {
            for inputs in 0..=n {
                let combinations = (inputs..n).map(|r| (r+1).pow(2)).product::<usize>();
                for mut encoding in 0..combinations {
                    let mut rows = vec![ActivityRow { a: None, b: None }; n];
                    for (r, row) in rows.iter_mut().enumerate().skip(inputs) {
                        row.a = (encoding % (r+1)).checked_sub(1);
                        encoding /= r+1;
                        row.b = (encoding % (r+1)).checked_sub(1);
                        encoding /= r+1;
                    }
                    for mut policy_code in 0..4usize.pow((n-inputs) as u32) {
                        let mut kinds = vec![PrimalReadKind::None; n];
                        for kind in &mut kinds[inputs..] {
                            *kind = policies[policy_code % 4];
                            policy_code /= 4;
                        }
                        for mask in 0..(1usize << n) {
                            let active: Vec<_> = (0..n).map(|r| mask & (1<<r) != 0).collect();
                            for reached in 0..(1usize << n) {
                                let first: Vec<_> = (0..n).map(|r| (reached & (1<<r) != 0).then_some(n)).collect();
                                let initial: Vec<_> = (0..n).map(|r| if r%2==0 { r } else { 3*n }).collect();
                                let mut expected = initial.clone();
                                // Independent per-register maximum over the global read set.
                                for (j, e) in expected.iter_mut().enumerate() {
                                    for r in inputs..n {
                                        if first[r].is_none() { continue; }
                                        let a = rows[r].a;
                                        let b = rows[r].b;
                                        let aa = a.is_some_and(|x| active[x]);
                                        let ab = b.is_some_and(|x| active[x]);
                                        let read = match kinds[r] {
                                            PrimalReadKind::None => false,
                                            PrimalReadKind::Cross => (a==Some(j) && ab) || (b==Some(j) && aa),
                                            PrimalReadKind::First => a==Some(j),
                                            PrimalReadKind::Output => r==j,
                                        };
                                        if read { *e = (*e).max(2*n-r); }
                                    }
                                }
                                let mut actual = initial;
                                assert!(reverse_lifetimes(&mut actual, &first, &active, &rows, &kinds, inputs));
                                assert_eq!(actual, expected);
                                cases += 1;
                            }
                        }
                    }
                }
            }
        }
        println!("reverse lifetime oracle cases: {cases}");
        let rows = [ActivityRow { a: Some(0), b: None }];
        let kinds = [PrimalReadKind::None];
        assert!(!reverse_lifetimes(&mut [0], &[None], &[false], &rows, &kinds, 0));
        assert!(!reverse_lifetimes(&mut [0], &[None], &[false], &rows, &[], 1));
        assert!(!reverse_lifetimes(&mut [0], &[None], &[], &rows, &kinds, 1));
        assert!(!reverse_lifetimes(&mut [0], &[], &[false], &rows, &kinds, 1));
        assert!(!reverse_lifetimes(&mut [], &[None], &[false], &rows, &kinds, 1));
        assert!(!reverse_lifetimes(&mut [0], &[None], &[false], &rows, &kinds, 2));
    }

    #[test]
    fn initialization_against_independent_oracle() {
        let mut cases = 0usize;
        for cap in 0usize..=4 {
            let spans: Vec<_> = (0..=cap+1).flat_map(|start|
                (0..=cap+1).map(move |len| Span { start, len })).collect();
            for &a in &spans {
                for &b in &spans {
                    for ea in 0..=2 {
                        for eb in 0..=2 {
                            let init = [InitEvent { event: ea, span: a }, InitEvent { event: eb, span: b }];
                            for cursor in 0..=3 {
                                for event in 0..=3 {
                                    let mut expected: Vec<_> = (1..=cap).collect();
                                    let mut stop = cursor;
                                    let mut ok = cursor <= init.len();
                                    if ok {
                                        for row in &init[cursor..] {
                                            if row.event > event { break; }
                                            let s = row.span;
                                            if s.len == 0 || s.start+s.len > cap { ok=false; break; }
                                            for (j, v) in expected.iter_mut().enumerate() {
                                                if j>=s.start && j<s.start+s.len { *v=0; }
                                            }
                                            stop += 1;
                                        }
                                    }
                                    let mut actual: Vec<_> = (1..=cap).collect();
                                    assert_eq!(initialize_due(&mut actual, &init, cursor, event, 0), ok.then_some(stop));
                                    assert_eq!(actual, expected);
                                    cases += 1;
                                }
                            }
                        }
                    }
                }
                let mut actual: Vec<_> = (1..=cap).collect();
                let mut expected = actual.clone();
                let valid = a.len==1 && a.start<cap;
                if valid { expected[a.start]=99; }
                assert_eq!(seed_adjoint(&mut actual, Some(a), 99), valid);
                assert_eq!(actual, expected);
                assert!(seed_adjoint(&mut actual, None, 99));
                assert_eq!(actual, expected);
            }
        }
        println!("initialization oracle cases: {cases}");
        let entries = [LayoutEntry { register: 2, first: 3, last: 5, offset: 1, len: 2 },
            LayoutEntry { register: 0, first: 6, last: 7, offset: 1, len: 2 }];
        let mut init = [InitEvent { event: 0, span: Span::default() }; 2];
        assert!(!build_init_events(&mut init[..1], &entries));
        assert_eq!(init[0].event, 0);
        assert!(build_init_events(&mut init, &entries));
        for (i,e) in entries.iter().enumerate() {
            assert_eq!(init[i].event, e.first);
            assert_eq!(init[i].span, Span { start: e.offset, len: e.len });
        }
        let mut cells = [5,6,7,8];
        let cursor = initialize_due(&mut cells, &init, 0, 3, 0).unwrap();
        assert_eq!(cells,[5,0,0,8]);
        cells[1]=11; cells[2]=12;
        assert_eq!(initialize_due(&mut cells, &init, cursor, 5, 0), Some(cursor));
        assert_eq!(cells,[5,11,12,8]);
        assert_eq!(initialize_due(&mut cells, &init, cursor, 6, 0), Some(2));
        assert_eq!(cells,[5,0,0,8]);
    }

    #[test]
    fn relative_source_ranges_against_absolute_slices() {
        let mut cases = 0usize;
        for cap in 1usize..=8 {
            let arena: Vec<_> = (0..cap).collect();
            let spans: Vec<_> = (0..cap).flat_map(|start|
                (1..=cap-start).map(move |len| Span {start,len})).collect();
            for &dst in &spans {
                for &src in &spans {
                    if src.start+src.len>dst.start && dst.start+dst.len>src.start { continue; }
                    let (left,start,end)=source_range(dst,src);
                    let part=if left { &arena[..dst.start] } else { &arena[dst.start+dst.len..] };
                    assert_eq!(&part[start..end], &arena[src.start..src.start+src.len]);
                    cases += 1;
                }
            }
        }
        println!("relative range oracle cases: {cases}");
    }

    #[test]
    fn reverse_graph_against_fixed_point_oracle() {
        let mut cases = 0usize;
        for n in 1usize..=4 {
            for inputs in 0..=n {
                let combinations = (inputs..n).map(|r| (r + 1).pow(2)).product::<usize>();
                for mut encoding in 0..combinations {
                    let mut rows = vec![ActivityRow { a: None, b: None }; n];
                    for (r, row) in rows.iter_mut().enumerate().skip(inputs) {
                        row.a = (encoding % (r + 1)).checked_sub(1);
                        encoding /= r + 1;
                        row.b = (encoding % (r + 1)).checked_sub(1);
                        encoding /= r + 1;
                    }
                    for mask in 0..(1usize << n) {
                        let active: Vec<_> = (0..n).map(|r| mask & (1 << r) != 0).collect();
                        for output in 0..n {
                            // Order-independent fixed point over the full graph;
                            // unlike the implementation this scans oldest first.
                            let mut reached = vec![false; n];
                            reached[output] = active[output];
                            loop {
                                let before = reached.clone();
                                for (r, row) in rows.iter().enumerate().skip(inputs) {
                                    if before[r] {
                                        for j in [row.a, row.b].into_iter().flatten() {
                                            if active[j] { reached[j] = true; }
                                        }
                                    }
                                }
                                if before == reached { break; }
                            }
                            let mut expected = vec![None; n];
                            for j in 0..n {
                                if j == output && active[j] { expected[j] = Some(n); }
                                for k in inputs..n {
                                    if reached[k] && active[j] && [rows[k].a, rows[k].b].contains(&Some(j)) {
                                        let event = 2 * n - k;
                                        expected[j] = Some(expected[j].map_or(event, |old: usize| old.min(event)));
                                    }
                                }
                            }
                            let mut first = vec![None; n];
                            assert!(mark_arrival(&mut first, &active, Some(output), n));
                            assert!(reverse_arrivals(&mut first, &active, &rows, inputs));
                            assert_eq!(first, expected);
                            let mut last = vec![usize::MAX; n];
                            assert!(adjoint_ends(&mut last, &first, inputs));
                            for j in 0..n {
                                let end = if j < inputs { 2 * n + 1 } else if reached[j] { 2 * n - j } else { 0 };
                                assert_eq!(last[j], end);
                            }
                            cases += 1;
                        }
                    }
                }
            }
        }
        println!("reverse graph fixed-point cases: {cases}");
        let rows = [ActivityRow { a: Some(0), b: None }];
        assert!(!reverse_arrivals(&mut [None], &[false], &rows, 0));
        assert!(!reverse_arrivals(&mut [None], &[], &rows, 1));
        assert!(!reverse_arrivals(&mut [None], &[false], &rows, 2));
        assert!(!adjoint_ends(&mut [], &[None], 0));
        assert!(!adjoint_ends(&mut [0], &[None], 2));
        assert!(!mark_arrival(&mut [None], &[true], Some(1), 2));
        assert!(!mark_arrival(&mut [None], &[], Some(0), 2));
    }

    #[test]
    fn reverse_primal_policy_oracle() {
        let mut cases = 0;
        for r in 0usize..=4 {
            for a in 0..=r {
                for b in 0..=r {
                    let row = ActivityRow { a: a.checked_sub(1), b: b.checked_sub(1) };
                    for aa in [false, true] {
                        for ab in [false, true] {
                            for kind in [PrimalReadKind::None, PrimalReadKind::Cross, PrimalReadKind::First, PrimalReadKind::Output] {
                                let selected = reverse_primal_reads(kind, row, r, aa, ab);
                                for j in 0..=r {
                                    let expected = match kind {
                                        PrimalReadKind::None => false,
                                        PrimalReadKind::Cross => (aa && row.b == Some(j)) || (ab && row.a == Some(j)),
                                        PrimalReadKind::First => row.a == Some(j),
                                        PrimalReadKind::Output => r == j,
                                    };
                                    assert_eq!([selected.a, selected.b].contains(&Some(j)), expected);
                                }
                                cases += 1;
                            }
                        }
                    }
                }
            }
        }
        println!("reverse read policy cases: {cases}");
    }

    #[test]
    fn graph_activity_and_forward_schedule_against_oracle() {
        let mut cases = 0usize;
        let mut accepted = 0usize;
        let mut forward_cases = 0usize;
        for n in 0usize..=3 {
            let choices = n + 2; // None, 0..=n (including invalid references)
            let decode = |digit: usize| digit.checked_sub(1);
            for inputs in 0..=n {
                for mut code in 0..(choices * choices).pow((n - inputs) as u32) {
                    let mut rows = vec![ActivityRow { a: None, b: None }; n];
                    for row in &mut rows[inputs..] {
                        row.a = decode(code % choices);
                        code /= choices;
                        row.b = decode(code % choices);
                        code /= choices;
                    }
                    let valid = (inputs..n)
                        .all(|r| [rows[r].a, rows[r].b].into_iter().flatten().all(|a| a < r));
                    for mask in 0..(1usize << inputs) {
                        let mut flags: Vec<_> = (0..n)
                            .map(|r| r >= inputs || mask & (1 << r) != 0)
                            .collect();
                        assert_eq!(propagate_activity(&mut flags, &rows, inputs), valid);
                        cases += 1;
                        if valid {
                            accepted += 1;
                            // Independent transitive input-dependency masks, not a boolean fold.
                            let mut deps = vec![0usize; n];
                            for (r, dep) in deps.iter_mut().enumerate().take(inputs) {
                                *dep = 1 << r;
                            }
                            for r in inputs..n {
                                deps[r] = [rows[r].a, rows[r].b]
                                    .into_iter()
                                    .flatten()
                                    .map(|a| deps[a])
                                    .fold(0, |a, b| a | b);
                            }
                            assert_eq!(
                                flags,
                                deps.iter().map(|d| d & mask != 0).collect::<Vec<_>>()
                            );
                        }
                    }
                    for output in 0..=n {
                        let mut last: Vec<_> = (0..n).collect();
                        assert_eq!(
                            forward_lifetimes(&mut last, &rows, inputs, output),
                            valid && output < n
                        );
                        forward_cases += 1;
                        if valid && output < n {
                            // Global per-register oracle, independent of the chronological update loop.
                            let expected: Vec<_> = (0..n)
                                .map(|r| {
                                    (inputs..n)
                                        .filter(|&j| rows[j].a == Some(r) || rows[j].b == Some(r))
                                        .chain((r == output).then_some(n))
                                        .chain([r])
                                        .max()
                                        .unwrap()
                                })
                                .collect();
                            assert_eq!(last, expected);
                        }
                    }
                }
            }
        }
        assert!(!propagate_activity(&mut [true], &[], 0));
        assert!(!propagate_activity(
            &mut [true],
            &[ActivityRow { a: None, b: None }],
            2
        ));
        assert!(!forward_lifetimes(&mut [0], &[], 0, 0));
        println!("activity cases={cases}, accepted={accepted}, forward cases={forward_cases}");
    }

    #[test]
    fn read_events_against_global_maximum() {
        let mut cases = 0usize;
        let events = [0, 1, 7, usize::MAX];
        for n in 0usize..=3 {
            let choices = (n + 1) * events.len();
            for count in 0..=3 {
                for mut code in 0..choices.pow(count as u32) {
                    let mut reads = Vec::new();
                    for _ in 0..count {
                        reads.push(ReadEvent {
                            register: code % (n + 1),
                            event: events[(code / (n + 1)) % events.len()],
                        });
                        code /= choices;
                    }
                    let mut last: Vec<_> = (0..n).collect();
                    let valid = reads.iter().all(|read| read.register < n);
                    assert_eq!(retain_reads(&mut last, &reads), valid);
                    if valid {
                        for (r, value) in last.into_iter().enumerate() {
                            let expected = reads
                                .iter()
                                .filter(|x| x.register == r)
                                .map(|x| x.event)
                                .chain([r])
                                .max()
                                .unwrap();
                            assert_eq!(value, expected);
                        }
                        let mut split: Vec<_> = (0..n).collect();
                        for read in &reads {
                            assert!(retain_reads(&mut split, std::slice::from_ref(read)));
                        }
                        let mut whole: Vec<_> = (0..n).collect();
                        assert!(retain_reads(&mut whole, &reads));
                        assert_eq!(whole, split);
                    }
                    cases += 1;
                }
            }
        }
        println!("read event stream cases={cases}");
    }

    #[test]
    fn schedule_requirements_and_export_boundaries() {
        let events = [0, 1, LIMIT, usize::MAX];
        for first in [None, Some(0), Some(1), Some(usize::MAX)] {
            for last in events {
                for width in [0, 1, LIMIT, LIMIT + 1, usize::MAX] {
                    let mut out = [Some(LifetimeRequirement {
                        first: 5,
                        last: 6,
                        len: 7,
                    })];
                    let valid = first.is_none_or(|f| f <= last && width > 0 && width <= LIMIT);
                    assert_eq!(
                        build_requirements(&mut out, &[first], &[last], &[width]),
                        valid
                    );
                    if valid {
                        match (first, out[0]) {
                            (None, None) => {}
                            (Some(f), Some(row)) => {
                                assert_eq!((row.first, row.last, row.len), (f, last, width))
                            }
                            _ => panic!("incorrect requirement presence"),
                        }
                    }
                }
                assert_eq!(
                    first_arrival(first, last),
                    first.map_or(last, |f| f.min(last))
                );
            }
        }
        let mut out = [None];
        assert!(!build_requirements(&mut out, &[], &[0], &[1]));
        assert!(!build_requirements(&mut out, &[None], &[], &[1]));
        assert!(!build_requirements(&mut out, &[None], &[0], &[]));
        for count in 0..=5 {
            for event in events {
                let mut last = [1, 2, 3, 4];
                assert_eq!(export_prefix(&mut last, count, event), count <= 4);
                for (i, value) in last.into_iter().enumerate() {
                    assert_eq!(
                        value,
                        if count <= 4 && i < count {
                            event
                        } else {
                            i + 1
                        }
                    );
                }
            }
        }
    }
}

/// Abstract primitive operations. Concrete machine arithmetic is separately
/// trusted until each implementation is linked to its IEEE refinement.
pub(crate) trait ScalarArithmetic: Copy {
    fn plus(self, rhs: Self) -> Self;
    fn minus(self, rhs: Self) -> Self;
    fn times(self, rhs: Self) -> Self;
    fn quotient(self, rhs: Self) -> Self;
    fn opposite(self) -> Self;
}

pub(crate) const LANE_ADD: u8 = 0;
pub(crate) const LANE_SUB: u8 = 1;
pub(crate) const LANE_MUL: u8 = 2;
pub(crate) const LANE_SCALE: u8 = 3;
pub(crate) const LANE_AXPY: u8 = 4;
pub(crate) const LANE_ACC_MUL: u8 = 5;

/// The scalar lane dispatcher, with explicit order and no FMA or
/// reassociation. The same operation tags are used by the SIMD backends.
#[inline]
pub(crate) fn lane_value<T: ScalarArithmetic>(op: u8, previous: T, x: T, y: T, w: T) -> Option<T> {
    match op {
        LANE_ADD => Some(x.plus(y)),
        LANE_SUB => Some(x.minus(y)),
        LANE_MUL => Some(x.times(y)),
        LANE_SCALE => Some(w.times(x)),
        LANE_AXPY => Some(previous.plus(w.times(x))),
        LANE_ACC_MUL => Some(previous.plus(x.times(y))),
        _ => None,
    }
}

/// The directional value formulas used by both binary32 and binary64 jets.
/// The order of all rounded primitive calls is explicit.
#[inline]
pub(crate) fn jet_add<T: ScalarArithmetic>(a: (T, T), b: (T, T)) -> (T, T) {
    (a.0.plus(b.0), a.1.plus(b.1))
}
#[inline]
pub(crate) fn jet_sub<T: ScalarArithmetic>(a: (T, T), b: (T, T)) -> (T, T) {
    (a.0.minus(b.0), a.1.minus(b.1))
}
#[inline]
pub(crate) fn jet_mul<T: ScalarArithmetic>(a: (T, T), b: (T, T)) -> (T, T) {
    (a.0.times(b.0), a.1.times(b.0).plus(a.0.times(b.1)))
}
#[inline]
pub(crate) fn jet_div<T: ScalarArithmetic>(a: (T, T), b: (T, T)) -> (T, T) {
    let v = a.0.quotient(b.0);
    (v, a.1.minus(v.times(b.1)).quotient(b.0))
}
#[inline]
pub(crate) fn jet_neg<T: ScalarArithmetic>(a: (T, T)) -> (T, T) {
    (a.0.opposite(), a.1.opposite())
}

/// Flip only the binary64 sign bit, without floating arithmetic.
#[inline]
pub(crate) fn negate_word(word: u64) -> u64 {
    if word >= 9_223_372_036_854_775_808 {
        word - 9_223_372_036_854_775_808
    } else {
        word + 9_223_372_036_854_775_808
    }
}
#[inline]
pub(crate) fn square_parts<T: ScalarArithmetic>(x: T, two: T) -> (T, T, T) {
    (x.times(x), two.times(x), two)
}
#[inline]
pub(crate) fn reciprocal_parts<T: ScalarArithmetic>(x: T, one: T, two: T) -> (T, T, T) {
    let y = one.quotient(x);
    (y, y.opposite().times(y), two.times(y).times(y).times(y))
}
/// Concrete IEEE sqrt and fused rounding remain separate obligations.
pub(crate) trait RootFma: ScalarArithmetic {
    fn root(self) -> Self;
    fn fused(self, b: Self, c: Self) -> Self;
}
#[inline]
pub(crate) fn sqrt_parts<T: RootFma>(x: T, one: T, two: T) -> (T, T, T) {
    let y = x.root();
    let slope = one.quotient(two.times(y));
    (y, slope, slope.quotient(x).opposite().quotient(two))
}
#[inline]
pub(crate) fn fma_value<T: RootFma>(a: T, b: T, c: T) -> T {
    a.fused(b, c)
}
#[inline]
pub(crate) fn div_parts<T: ScalarArithmetic>(a: T, b: T, one: T, two: T) -> (T, T, T, T, T) {
    let y = a.quotient(b);
    let inv = one.quotient(b);
    let slope_b = y.opposite().quotient(b);
    let cross = inv.opposite().times(inv);
    let curvature = two.times(y).times(inv).times(inv);
    (y, inv, slope_b, cross, curvature)
}

#[cfg(test)]
#[test]
fn negation_word_preserves_every_sampled_payload() {
    let mut word = 0u64;
    let boundary = [0,1, (1u64<<52)-1, 1u64<<52, 0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000, u64::MAX];
    for w in boundary.into_iter().chain((0..100_000).map(|_| {word=word.wrapping_mul(6364136223846793005).wrapping_add(1);word})) {
        for w in [w,w^(1u64<<63)] {
            let v=negate_word(w);
            assert_eq!(v,w^(1u64<<63));
            assert_eq!(negate_word(v),w);
            assert_eq!(crate::negate_f64(f64::from_bits(w)).to_bits(),v);
        }
    }
}

/// Scale an unsigned coefficient by a power of two, rejecting exact overflow.
/// No wrapped shifts and no reliance on a floating-point rounding mode.
pub(crate) fn exact_scale(mut coefficient: u128, mut power: u32) -> Option<u128> {
    while power != 0 && coefficient != 0 {
        if coefficient > 170141183460469231731687303715884105727 {
            return None;
        }
        coefficient *= 2;
        power -= 1;
    }
    Some(coefficient)
}

/// Three-way comparison of a*2^p and b*2^q (0: less, 1: equal, 2: greater).
/// If alignment would overflow, that operand is strictly larger than the
/// other machine coefficient. Thus comparison never needs a big integer.
pub(crate) fn compare_scaled(a: u128, p: u32, b: u128, q: u32) -> u8 {
    let (a, b) = if p >= q {
        match exact_scale(a, p - q) {
            Some(v) => (v, b),
            None => return 2,
        }
    } else {
        match exact_scale(b, q - p) {
            Some(v) => (a, v),
            None => return 0,
        }
    };
    if a < b { 0 } else if a == b { 1 } else { 2 }
}

/// Finite binary64 word, interpreted as (-1)^negative * coefficient *
/// 2^power / 2^1074. Subnormals and signed zeros use power zero.
pub(crate) struct BinaryParts {
    pub(crate) negative: bool,
    pub(crate) coefficient: u128,
    pub(crate) power: u32,
}

pub(crate) fn binary_parts(word: u64) -> Option<BinaryParts> {
    let exponent = (word / 4_503_599_627_370_496 % 2048) as u32;
    if exponent == 2047 {
        return None;
    }
    let fraction = (word % 4_503_599_627_370_496) as u128;
    let negative = word >= 9_223_372_036_854_775_808;
    if exponent == 0 {
        Some(BinaryParts { negative, coefficient: fraction, power: 0 })
    } else {
        Some(BinaryParts { negative, coefficient: 4_503_599_627_370_496 + fraction, power: exponent - 1 })
    }
}

/// Rounding interval in units of 2^power / 2^1076, for a finite
/// nonnegative magnitude. The lower midpoint of a normal power of two
/// above the smallest binade is asymmetric. Zero has no negative lower bound.
/// The largest finite value uses the virtual successor 2^1024, whose
/// midpoint is excluded (odd significand, so ties overflow).
pub(crate) fn rounding_cell(coefficient: u128, power: u32) -> (u128, u128, bool) {
    let center = 4 * coefficient;
    let lower = if coefficient == 0 {
        0
    } else if power != 0 && coefficient == 4_503_599_627_370_496 {
        center - 1
    } else {
        center - 2
    };
    (lower, center + 2, coefficient % 2 == 0)
}

/// Exact inclusive/exclusive midpoint test. Both boundaries have exponent q.
/// No rounding oracle is involved, including when a scaled coefficient
/// exceeds the machine-word width.
pub(crate) fn check_scaled_interval(n: u128, p: u32, lo: u128, hi: u128, q: u32, even: bool) -> bool {
    let l = compare_scaled(n, p, lo, q);
    let h = compare_scaled(n, p, hi, q);
    (l == 2 || (even && l == 1)) && (h == 0 || (even && h == 1))
}

/// Check a nonnegative rational in a binary64 rounding cell. Exponents are
/// supplied in a common unit by the operation-specific checker.
pub(crate) fn check_ratio_cell(n: u128, p: u32, d: u128, m: u128, q: u32, power: u32) -> bool {
    if d == 0 || d > 9_007_199_254_740_991 || m > 9_007_199_254_740_991 {
        return false;
    }
    let (lo, hi, even) = rounding_cell(m, power);
    check_scaled_interval(n, p, lo * d, hi * d, q, even)
}

/// Squared midpoint test for a square root of a nonnegative dyadic input.
/// Squaring these <= 55-bit endpoints fits in u128 without rounding.
pub(crate) fn check_root_cell(n: u128, p: u32, m: u128, power: u32) -> bool {
    if m > 9_007_199_254_740_991 || power > 2045 {
        return false;
    }
    let (lo, hi, even) = rounding_cell(m, power);
    check_scaled_interval(n, p, lo * lo, hi * hi, 2 * power, even)
}

/// Exact signed sum at a common exponent. None means coefficient overflow,
/// not a rounded result. Exact cancellation rounds to +0 in RNE; -0 + -0
/// remains negative zero.
// Explicit branches keep the extraction and proof structure stable.
#[allow(clippy::manual_map)]
pub(crate) fn combine_coefficients(a: u128, an: bool, b: u128, bn: bool) -> Option<(bool, u128)> {
    if an == bn {
        match a.checked_add(b) {
            Some(v) => Some((an, v)),
            None => None,
        }
    } else if a < b {
        Some((bn, b - a))
    } else if b < a {
        Some((an, a - b))
    } else {
        Some((false, 0))
    }
}

/// Exact addition of two signed scaled coefficients. An exponent gap that
/// cannot be represented in 128 bits is rejected, not silently truncated.
// Explicit branches keep the extraction and proof structure stable.
#[allow(clippy::manual_map, clippy::question_mark)]
pub(crate) fn sum_binary_parts(a: BinaryParts, b: BinaryParts) -> Option<BinaryParts> {
    if a.coefficient == 0 {
        if b.coefficient == 0 {
            return Some(BinaryParts { negative: a.negative && b.negative, coefficient: 0, power: 0 });
        }
        return Some(b);
    }
    if b.coefficient == 0 {
        return Some(a);
    }
    let (a_coeff, b_coeff, power) = if a.power >= b.power {
        match exact_scale(a.coefficient, a.power - b.power) {
            Some(v) => (v, b.coefficient, b.power),
            None => return None,
        }
    } else {
        match exact_scale(b.coefficient, b.power - a.power) {
            Some(v) => (a.coefficient, v, a.power),
            None => return None,
        }
    };
    match combine_coefficients(a_coeff, a.negative, b_coeff, b.negative) {
        Some((negative, coefficient)) => Some(BinaryParts { negative, coefficient, power }),
        None => None,
    }
}

/// Check the finite hardware product, including sign of an underflowed zero.
pub(crate) fn certify_product(a: &BinaryParts, b: &BinaryParts, out: &BinaryParts) -> bool {
    if out.negative != (a.negative != b.negative) {
        return false;
    }
    check_ratio_cell(a.coefficient * b.coefficient, a.power + b.power, 1,
                     out.coefficient, out.power + 1072, out.power)
}

/// Check the finite quotient, rejecting both signs of a zero denominator.
pub(crate) fn certify_quotient(a: &BinaryParts, b: &BinaryParts, out: &BinaryParts) -> bool {
    if out.negative != (a.negative != b.negative) {
        return false;
    }
    check_ratio_cell(a.coefficient, a.power + 1076, b.coefficient,
                     out.coefficient, out.power + b.power, out.power)
}

/// Check the square root without executing floating point in the checker.
pub(crate) fn certify_root(a: &BinaryParts, out: &BinaryParts) -> bool {
    if (a.negative && a.coefficient != 0) || a.negative != out.negative {
        return false;
    }
    check_root_cell(a.coefficient, a.power + 1078, out.coefficient, out.power)
}

/// Check a sum in units of the smallest subnormal.
pub(crate) fn certify_sum(a: BinaryParts, b: BinaryParts, out: &BinaryParts) -> bool {
    match sum_binary_parts(a, b) {
        None => false,
        Some(v) => {
            if v.negative != out.negative { return false; }
            check_ratio_cell(v.coefficient, v.power + 2, 1, out.coefficient, out.power, out.power)
        }
    }
}

/// Check a single rounded fused multiply-add, not two rounded operations.
pub(crate) fn certify_fused(a: BinaryParts, b: BinaryParts, c: BinaryParts, out: &BinaryParts) -> bool {
    let ab = BinaryParts { negative: a.negative != b.negative, coefficient: a.coefficient * b.coefficient, power: a.power + b.power };
    let c = BinaryParts { negative: c.negative, coefficient: c.coefficient, power: c.power + 1074 };
    match sum_binary_parts(ab, c) {
        None => false,
        Some(v) => {
            if v.negative != out.negative { return false; }
            check_ratio_cell(v.coefficient, v.power, 1, out.coefficient, out.power + 1072, out.power)
        }
    }
}

/// The public checked API dispatches here on raw words; the verifier never
/// executes a floating-point operation. Tags 0..8 are the API's explicit ABI.
pub(crate) fn certify_scalar_word(op: u8, a: u64, b: u64, c: u64, out: u64) -> bool {
    let x = match binary_parts(a) { Some(v) => v, None => return false };
    let y = match binary_parts(out) { Some(v) => v, None => return false };
    if op == 0 { return negate_word(a) == out; }
    if op == 1 { return certify_product(&x, &x, &y); }
    if op == 2 {
        let one = BinaryParts { negative: false, coefficient: 4_503_599_627_370_496, power: 1022 };
        return certify_quotient(&one, &x, &y);
    }
    if op == 7 { return certify_root(&x, &y); }
    let b_word = if op == 4 { negate_word(b) } else { b };
    let z = match binary_parts(b_word) { Some(v) => v, None => return false };
    if op == 3 || op == 4 { return certify_sum(x, z, &y); }
    if op == 5 { return certify_product(&x, &z, &y); }
    if op == 6 { return certify_quotient(&x, &z, &y); }
    if op == 8 {
        return match binary_parts(c) {
            Some(v) => certify_fused(x, z, v, &y),
            None => false,
        };
    }
    false
}

/// The producer is untrusted with respect to numerical correctness. Its
/// returned word is checked before it becomes a usable arithmetic value.
pub(crate) trait WordCandidate: Copy {
    fn candidate(self, op: u8, a: u64, b: u64, c: u64) -> u64;
}

/// A failed certificate is contagious. In particular a later operation
/// cannot recover an uncertified value by multiplying it by zero.
pub(crate) struct CertifiedWord<P: WordCandidate> {
    pub(crate) word: Option<u64>,
    pub(crate) provider: P,
}

impl<P: WordCandidate> Copy for CertifiedWord<P> {}
impl<P: WordCandidate> Clone for CertifiedWord<P> {
    fn clone(&self) -> Self { *self }
}

pub(crate) fn certified_literal<P: WordCandidate>(provider: P, word: u64) -> CertifiedWord<P> {
    CertifiedWord { word: if finite_word(word) { Some(word) } else { None }, provider }
}

pub(crate) fn certified_step<P: WordCandidate>(provider: P, op: u8, a: Option<u64>, b: Option<u64>, c: Option<u64>) -> CertifiedWord<P> {
    let (a,b,c) = match (a,b,c) {
        (Some(a),Some(b),Some(c)) => (a,b,c),
        _ => return CertifiedWord { word: None, provider },
    };
    let out = provider.candidate(op,a,b,c);
    let word = if certify_scalar_word(op,a,b,c,out) { Some(out) } else { None };
    CertifiedWord { word, provider }
}

impl<P: WordCandidate> ScalarArithmetic for CertifiedWord<P> {
    fn plus(self, rhs: Self) -> Self {
        certified_step(self.provider,3,self.word,rhs.word,Some(0))
    }
    fn minus(self, rhs: Self) -> Self {
        certified_step(self.provider,4,self.word,rhs.word,Some(0))
    }
    fn times(self, rhs: Self) -> Self {
        certified_step(self.provider,5,self.word,rhs.word,Some(0))
    }
    fn quotient(self, rhs: Self) -> Self {
        certified_step(self.provider,6,self.word,rhs.word,Some(0))
    }
    fn opposite(self) -> Self {
        certified_step(self.provider,0,self.word,Some(0),Some(0))
    }
}
impl<P: WordCandidate> RootFma for CertifiedWord<P> {
    fn root(self) -> Self {
        certified_step(self.provider,7,self.word,Some(0),Some(0))
    }
    fn fused(self, b: Self, c: Self) -> Self {
        certified_step(self.provider,8,self.word,b.word,c.word)
    }
}

/// Normalized arithmetic value, local gradient and upper Hessian triangle.
/// Unused coordinates are zero. Constants are explicit so both the regular
/// and certificate-backed primitive types use the same formula kernels.
pub(crate) struct ScalarLocal<T> {
    pub(crate) value: T,
    pub(crate) gradient: (T,T,T),
    pub(crate) hessian: (T,T,T,T,T,T), // aa, ab, ac, bb, bc, cc
}

pub(crate) fn scalar_local_parts<T: RootFma>(op: u8, a: T, b: T, c: T, zero: T, one: T, two: T) -> Option<ScalarLocal<T>> {
    let (v,g,h) = match op {
        0 => (a.opposite(),(one.opposite(),zero,zero),(zero,zero,zero,zero,zero,zero)),
        1 => { let (v,g,h) = square_parts(a,two); (v,(g,zero,zero),(h,zero,zero,zero,zero,zero)) },
        2 => { let (v,g,h) = reciprocal_parts(a,one,two); (v,(g,zero,zero),(h,zero,zero,zero,zero,zero)) },
        3 => (a.plus(b),(one,one,zero),(zero,zero,zero,zero,zero,zero)),
        4 => (a.minus(b),(one,one.opposite(),zero),(zero,zero,zero,zero,zero,zero)),
        5 => (a.times(b),(b,a,zero),(zero,one,zero,zero,zero,zero)),
        6 => { let (v,ga,gb,hab,hbb) = div_parts(a,b,one,two); (v,(ga,gb,zero),(zero,hab,zero,hbb,zero,zero)) },
        7 => { let (v,g,h) = sqrt_parts(a,one,two); (v,(g,zero,zero),(h,zero,zero,zero,zero,zero)) },
        8 => (fma_value(a,b,c),(b,a,one),(zero,one,zero,zero,zero,zero)),
        _ => return None,
    };
    Some(ScalarLocal {value:v, gradient:g, hessian:h})
}

#[inline]
fn scalar_dot2<T: ScalarArithmetic>(zero:T, a:T, b:T, d0:T, d1:T) -> T {
    zero.plus(a.times(d0)).plus(b.times(d1))
}
#[inline]
fn scalar_dot3<T: ScalarArithmetic>(zero:T, a:T, b:T, c:T, d0:T, d1:T, d2:T) -> T {
    scalar_dot2(zero,a,b,d0,d1).plus(c.times(d2))
}
/// The exact ordered directional value and local score schedule used by the
/// certificate-backed shaped executor. No derivative of the rounded function
/// is intended: these evaluate the underlying real derivative formulas.
pub(crate) fn scalar_local_direction<T: ScalarArithmetic>(local:&ScalarLocal<T>, d:(T,T,T), zero:T, width:u8) -> Option<(T,(T,T,T))> {
    let (a,b,c)=local.gradient;
    let (haa,hab,hac,hbb,hbc,hcc)=local.hessian;
    let (d0,d1,d2)=d;
    match width {
        1 => Some((a.times(d0),(haa.times(d0),zero,zero))),
        2 => Some((scalar_dot2(zero,a,b,d0,d1),(scalar_dot2(zero,haa,hab,d0,d1),scalar_dot2(zero,hab,hbb,d0,d1),zero))),
        3 => Some((scalar_dot3(zero,a,b,c,d0,d1,d2),(scalar_dot3(zero,haa,hab,hac,d0,d1,d2),scalar_dot3(zero,hab,hbb,hbc,d0,d1,d2),scalar_dot3(zero,hac,hbc,hcc,d0,d1,d2)))),
        _ => None,
    }
}

/// One row of a raw binary64 arithmetic trace. Opcodes use CheckedScalarOp's
/// stable discriminants. Every operand (including unused padding) must refer
/// to a preceding word. The row's output is implicit in its position.
#[derive(Clone, Copy)]
pub struct ArithmeticTraceRow {
    pub op: u8,
    pub a: usize,
    pub b: usize,
    pub c: usize,
}

/// Verify one arithmetic row against the actual words in the trace.
pub(crate) fn certify_trace_row(words: &[u64], output: usize, row: ArithmeticTraceRow) -> bool {
    if output >= words.len() || row.a >= output || row.b >= output || row.c >= output {
        return false;
    }
    certify_scalar_word(row.op, words[row.a], words[row.b], words[row.c], words[output])
}

/// Validate the supplied input prefix of a raw trace.
pub(crate) fn trace_inputs_finite(words: &[u64], inputs: usize) -> bool {
    if inputs > words.len() { return false; }
    let mut i = 0;
    while i < inputs {
        if !finite_word(words[i]) { return false; }
        i += 1;
    }
    true
}

/// Check every ordered arithmetic row after a validated size calculation.
pub(crate) fn certify_trace_rows(words: &[u64], rows: &[ArithmeticTraceRow], inputs: usize) -> bool {
    if inputs > words.len() || rows.len() != words.len() - inputs { return false; }
    let mut j = 0;
    while j < rows.len() {
        if !certify_trace_row(words, inputs + j, rows[j]) { return false; }
        j += 1;
    }
    true
}

/// Validate a complete finite straight-line arithmetic trace. `words` contains
/// one or more supplied input words followed by exactly one result per row.
/// Each result is checked independently of its producer. A false result means
/// rejection (including conservative exponent-alignment refusal); no claim is
/// made that the trace implements a particular high-level AD graph.
pub fn verify_arithmetic_trace(words: &[u64], rows: &[ArithmeticTraceRow]) -> bool {
    if rows.len() >= words.len() || words.len() > LIMIT { return false; }
    let inputs = words.len() - rows.len();
    if !trace_inputs_finite(words, inputs) { return false; }
    certify_trace_rows(words, rows, inputs)
}

/// Bind all supplied input words to the prefix of the candidate trace.
/// Bitwise equality deliberately distinguishes the two signs of zero.
pub(crate) fn trace_prefix_matches(words: &[u64], expected: &[u64]) -> bool {
    if expected.len() > words.len() { return false; }
    let mut i = 0;
    while i < expected.len() {
        if words[i] != expected[i] { return false; }
        i += 1;
    }
    true
}

/// Bind every reported result, in its requested order, to a trace register.
/// Repeated register indices are allowed; unrequested trailing results are not.
pub(crate) fn trace_outputs_match(words: &[u64], indices: &[usize], outputs: &[u64]) -> bool {
    if indices.len() != outputs.len() { return false; }
    let mut i = 0;
    while i < indices.len() {
        let j = indices[i];
        if j >= words.len() || words[j] != outputs[i] { return false; }
        i += 1;
    }
    true
}

/// Verify a candidate for an externally fixed arithmetic program. The caller
/// supplies the required rows, input words and ordered result-register indices;
/// the candidate supplies only the trace words and reported output words.
/// This does not yet prove that the caller's program implements an AD graph.
#[allow(clippy::len_zero)] // Keep the extracted slice-length guard explicit.
pub fn verify_bound_arithmetic_trace(
    expected: &[u64], rows: &[ArithmeticTraceRow], indices: &[usize],
    words: &[u64], outputs: &[u64],
) -> bool {
    if rows.len() >= words.len() || expected.len() != words.len() - rows.len() {
        return false;
    }
    if indices.len() == 0 || indices.len() > LIMIT { return false; }
    if !trace_prefix_matches(words, expected) { return false; }
    if !trace_outputs_match(words, indices, outputs) { return false; }
    verify_arithmetic_trace(words, rows)
}

/// Bind an accepted receipt to every request word and the exact native
/// result words that will be released. The verifier's semantic acceptance
/// is a separate premise; this guard does not trust a radius count alone.
pub(crate) fn certificate_receipt_matches(
    packet: &[u64], echo: &[u64], observed: &[u64], radius_count: usize,
) -> bool {
    if packet.len() != echo.len() || observed.len() != radius_count
        || observed.is_empty() || observed.len() >= packet.len() {
        return false;
    }
    if !trace_prefix_matches(echo, packet) { return false; }
    let start = packet.len() - observed.len();
    let mut i = 0;
    while i < observed.len() {
        if packet[start + i] != observed[i] { return false; }
        i += 1;
    }
    true
}

/// The provider boundary is explicit: receipt authenticity and the rational
/// interpretation of R come from the trusted verifier, not the native AD.
pub(crate) struct CertificateReceipt<R> {
    pub echo: Vec<u64>,
    pub radii: Vec<R>,
}

pub(crate) trait ReceiptProvider<R> {
    fn certificate(&self, packet: &[u64]) -> Option<CertificateReceipt<R>>;
}

pub(crate) struct CertifiedWords<R> {
    pub observed: Vec<u64>,
    pub radii: Vec<R>,
}

/// The only release path. Call the provider first, reject absent or unbound
/// receipts, then move (not recompute) the exact checked observed words out.
#[allow(clippy::question_mark)] // Explicit Option match for Rust-to-Lean extraction.
pub(crate) fn release_certified_words<R, P: ReceiptProvider<R>>(
    provider: &P, packet: &[u64], observed: Vec<u64>,
) -> Option<CertifiedWords<R>> {
    let Some(receipt) = provider.certificate(packet) else { return None; };
    if !certificate_receipt_matches(packet, &receipt.echo, &observed, receipt.radii.len()) {
        return None;
    }
    Some(CertifiedWords { observed, radii: receipt.radii })
}
