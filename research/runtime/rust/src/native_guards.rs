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
