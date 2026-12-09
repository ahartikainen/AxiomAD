//! Unrestricted finite add/sub/FMA using sparse exact dyadic comparisons.
//!
//! No large integer allocation or hardware floating-point candidate is needed.
//! To compare x+y to z, order x>=y. If x<z<=2*x, the difference z-x
//! can be aligned in a small carrier; all other cases follow by ordering.
use crate::native_guards::{binary_parts, compare_scaled, exact_scale, negate_word, BinaryParts};

const INF: u64 = 0x7ff0_0000_0000_0000;
macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return None,
        }
    };
}

// Preconditions: A<=C<=2*A, coefficients <=2^110. Both alignment
// and subtraction fit u128, regardless of the original exponent gap.
#[allow(clippy::question_mark)]
fn close_difference(a: u128, p: u32, c: u128, r: u32) -> Option<(u128, u32)> {
    if p >= r {
        let x = take!(exact_scale(a, p - r));
        Some((c - x, r))
    } else {
        let z = take!(exact_scale(c, r - p));
        Some((z - a, p))
    }
}

#[allow(clippy::question_mark)]
fn compare_ordered_sum(a: u128, p: u32, b: u128, q: u32, c: u128, r: u32) -> Option<u8> {
    let cmp = compare_scaled(a, p, c, r);
    if cmp == 2 {
        return Some(2);
    }
    if cmp == 1 {
        return Some(if b == 0 { 1 } else { 2 });
    }
    if compare_scaled(a * 2, p, c, r) == 0 {
        return Some(0);
    }
    let (d, s) = take!(close_difference(a, p, c, r));
    Some(compare_scaled(b, q, d, s))
}

fn compare_sum(a: u128, p: u32, b: u128, q: u32, c: u128, r: u32) -> Option<u8> {
    if compare_scaled(a, p, b, q) == 0 {
        compare_ordered_sum(b, q, a, p, c, r)
    } else {
        compare_ordered_sum(a, p, b, q, c, r)
    }
}

// Compare twice the exact absolute sum to a positive dyadic boundary.
#[allow(clippy::question_mark)]
fn compare_twice_abs(x: &BinaryParts, y: &BinaryParts, c: u128, r: u32) -> Option<u8> {
    let a = x.coefficient * 2;
    let b = y.coefficient * 2;
    let p = x.power;
    let q = y.power;
    if x.negative == y.negative {
        compare_sum(a, p, b, q, c, r)
    } else if compare_scaled(a, p, b, q) == 0 {
        let cmp = take!(compare_sum(a, p, c, r, b, q));
        Some(2 - cmp)
    } else {
        let cmp = take!(compare_sum(b, q, c, r, a, p));
        Some(2 - cmp)
    }
}

fn sum_sign(x: &BinaryParts, y: &BinaryParts) -> bool {
    if x.negative == y.negative {
        return x.negative;
    }
    let cmp = compare_scaled(x.coefficient, x.power, y.coefficient, y.power);
    if cmp == 0 {
        y.negative
    } else if cmp == 2 {
        x.negative
    } else {
        false
    }
}

#[allow(clippy::question_mark)]
fn round_sum(x: &BinaryParts, y: &BinaryParts, shift: u32) -> Option<u64> {
    let mut lo = 0u64;
    let mut hi = INF;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let v = take!(binary_parts(mid));
        let c = 2 * v.coefficient + 1;
        let cmp = take!(compare_twice_abs(x, y, c, v.power + shift));
        if cmp == 2 || (cmp == 1 && mid % 2 == 1) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    Some(if sum_sign(x, y) { negate_word(lo) } else { lo })
}

/// One nearest-even rounding for every pair of finite binary64 words.
#[allow(clippy::question_mark)]
pub fn wide_add_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    round_sum(&x, &y, 0)
}

/// Subtraction with the same signed-zero policy as IEEE nearest-even.
pub fn wide_sub_words(a: u64, b: u64) -> Option<u64> {
    wide_add_words(a, negate_word(b))
}

/// One rounding of the exact product plus addend, for all finite words.
#[allow(clippy::question_mark)]
pub fn wide_fma_words(a: u64, b: u64, c: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    let z = take!(binary_parts(c));
    let product = BinaryParts {
        negative: x.negative != y.negative,
        coefficient: x.coefficient * y.coefficient,
        power: x.power + y.power,
    };
    let addend = BinaryParts {
        negative: z.negative,
        coefficient: z.coefficient,
        power: z.power + 1074,
    };
    round_sum(&product, &addend, 1074)
}
