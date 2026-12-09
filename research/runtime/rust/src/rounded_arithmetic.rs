//! Candidate-free nearest-even binary64 magnitude search.
//!
//! The search compares exact integers against adjacent midpoints. The virtual
//! successor of the largest finite value is 2^1024; rounding to it produces
//! the infinity word. NaNs, zero divisors and unsupported coefficient
//! alignment are rejected by the operation wrappers. No floating operations.
use crate::native_guards::{
    binary_parts, compare_scaled, negate_word, sum_binary_parts, BinaryParts,
};

const INFINITY: u64 = 0x7ff0_0000_0000_0000;

macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return None,
        }
    };
}

/// Lower-bound search over midpoint boundaries. In linear mode, compare
/// n*2^p against (M(k)+M(k+1))*d*2^shift. In squared mode, compare
/// n*2^p against (M(k)+M(k+1))^2 (d and shift are ignored).
/// M is the nonnegative magnitude lattice in min-subnormal units.
/// The result is a magnitude word, including the infinity sentinel.
#[allow(clippy::question_mark)]
pub fn round_midpoints(n: u128, p: u32, d: u128, shift: u32, squared: bool) -> Option<u64> {
    if d == 0 || d > 9_007_199_254_740_991 || shift > 2045 {
        return None;
    }
    let mut lo = 0u64;
    let mut hi = INFINITY;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let v = take!(binary_parts(mid));
        let c = 2 * v.coefficient + 1;
        let cmp = if squared {
            compare_scaled(n, p, c * c, 2 * v.power)
        } else {
            compare_scaled(n, p, c * d, v.power + shift)
        };
        if cmp == 2 || (cmp == 1 && mid % 2 == 1) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Round a bounded nonnegative rational n*2^p/(d*2^shift), in min-subnormal
/// units, and apply the requested sign. Infinity is an output, not failure.
/// p is bounded so that the doubled target exponent cannot overflow.
#[allow(clippy::question_mark)]
pub fn rounded_ratio_word(n: u128, p: u32, d: u128, shift: u32, negative: bool) -> Option<u64> {
    if p > 4090 {
        return None;
    }
    let w = take!(round_midpoints(n, p + 1, d, shift, false));
    Some(if negative { negate_word(w) } else { w })
}

/// Finite binary64 multiplication with one nearest-even rounding.
#[allow(clippy::question_mark)]
pub fn rounded_mul_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    rounded_ratio_word(
        x.coefficient * y.coefficient,
        x.power + y.power,
        1,
        1074,
        x.negative != y.negative,
    )
}

/// Finite numerator and nonzero finite denominator; nearest-even rounding.
#[allow(clippy::question_mark)]
pub fn rounded_div_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    rounded_ratio_word(
        x.coefficient,
        x.power + 1074,
        y.coefficient,
        y.power,
        x.negative != y.negative,
    )
}

/// Bounded exact coefficient alignment followed by one nearest-even rounding.
#[allow(clippy::question_mark)]
pub fn rounded_add_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    let z = take!(sum_binary_parts(x, y));
    rounded_ratio_word(z.coefficient, z.power, 1, 0, z.negative)
}

pub fn rounded_sub_words(a: u64, b: u64) -> Option<u64> {
    rounded_add_words(a, negate_word(b))
}

/// Correctly rounded square root of a finite nonnegative word; preserves -0.
#[allow(clippy::question_mark)]
pub fn rounded_sqrt_words(a: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    if x.negative && x.coefficient != 0 {
        return None;
    }
    let w = take!(round_midpoints(x.coefficient, x.power + 1076, 1, 0, true));
    Some(if x.negative { negate_word(w) } else { w })
}

/// One rounding of a*b+c, provided exact alignment fits the bounded
/// coefficient representation. In particular, never rounds the product first.
#[allow(clippy::question_mark)]
pub fn rounded_fma_words(a: u64, b: u64, c: u64) -> Option<u64> {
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
    let sum = take!(sum_binary_parts(product, addend));
    rounded_ratio_word(sum.coefficient, sum.power, 1, 1074, sum.negative)
}
