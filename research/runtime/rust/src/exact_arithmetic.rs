//! Candidate-free, exact-only binary64 arithmetic and local AD jets.
//!
//! Finite raw words are interpreted as dyadic rationals. A result is returned
//! only when every required intermediate is exactly representable. This is
//! intentionally NOT a general round-to-nearest evaluator. In addition,
//! the shared 128-bit sum alignment can conservatively reject wide gaps.
//! No floating-point instructions or external verifier are used here.
use crate::native_guards::{binary_parts, compare_scaled, negate_word, sum_binary_parts};

const ONE: u64 = 0x3ff0_0000_0000_0000;
const MINUS_ONE: u64 = 0xbff0_0000_0000_0000;
const TWO: u64 = 0x4000_0000_0000_0000;

// Explicit matches keep the Rust-to-Lean extraction free of Try residuals.
macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return None,
        }
    };
}

/// Find an exactly representable finite magnitude, in min-subnormal units.
/// The independent target is n * 2^p / (d * 2^shift). All comparisons are
/// integer-only, including exponent gaps wider than a machine word.
#[allow(clippy::manual_map)]
fn exact_ratio_word(n: u128, p: u32, d: u128, shift: u32, negative: bool) -> Option<u64> {
    if d == 0 || d > 9_007_199_254_740_991 || shift > 2045 {
        return None;
    }
    let mut lo = 0u64;
    let mut hi = 9_218_868_437_227_405_312u64; // first nonfinite positive word
    while lo < hi {
        let mid = (lo + hi) / 2;
        let m = take!(binary_parts(mid));
        let cmp = compare_scaled(n, p, m.coefficient * d, m.power + shift);
        if cmp == 1 {
            return Some(if negative { negate_word(mid) } else { mid });
        }
        if cmp == 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    None
}

/// Exact addition, or None if either word is nonfinite, coefficient
/// alignment is too wide, or the result is not exactly representable.
#[allow(clippy::question_mark)]
pub fn exact_add_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    let z = take!(sum_binary_parts(x, y));
    exact_ratio_word(z.coefficient, z.power, 1, 0, z.negative)
}

/// Exact subtraction, subject to the same admission policy as addition.
pub fn exact_sub_words(a: u64, b: u64) -> Option<u64> {
    exact_add_words(a, negate_word(b))
}

/// Exact multiplication. Nonfinite, overflowing and inexact results reject.
#[allow(clippy::question_mark)]
pub fn exact_mul_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    exact_ratio_word(
        x.coefficient * y.coefficient,
        x.power + y.power,
        1,
        1074,
        x.negative != y.negative,
    )
}

/// Exact division. Both signs of zero denominator reject.
#[allow(clippy::question_mark)]
pub fn exact_div_words(a: u64, b: u64) -> Option<u64> {
    let x = take!(binary_parts(a));
    let y = take!(binary_parts(b));
    exact_ratio_word(
        x.coefficient,
        x.power + 1074,
        y.coefficient,
        y.power,
        x.negative != y.negative,
    )
}

/// Local jet of a function of two active scalar inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinaryJet {
    pub value: u64,
    pub tangent: u64,
    pub gradient_a: u64,
    pub gradient_b: u64,
    pub hvp_a: u64,
    pub hvp_b: u64,
}

/// Local jet of a function of one active scalar input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnaryJet {
    pub value: u64,
    pub tangent: u64,
    pub gradient: u64,
    pub hvp: u64,
}

#[allow(clippy::question_mark)]
pub fn exact_add_jet(a: u64, b: u64, da: u64, db: u64) -> Option<BinaryJet> {
    let value = take!(exact_add_words(a, b));
    let tangent = take!(exact_add_words(da, db));
    Some(BinaryJet {
        value,
        tangent,
        gradient_a: ONE,
        gradient_b: ONE,
        hvp_a: 0,
        hvp_b: 0,
    })
}

#[allow(clippy::question_mark)]
pub fn exact_sub_jet(a: u64, b: u64, da: u64, db: u64) -> Option<BinaryJet> {
    let value = take!(exact_sub_words(a, b));
    let tangent = take!(exact_sub_words(da, db));
    Some(BinaryJet {
        value,
        tangent,
        gradient_a: ONE,
        gradient_b: MINUS_ONE,
        hvp_a: 0,
        hvp_b: 0,
    })
}

#[allow(clippy::question_mark)]
pub fn exact_mul_jet(a: u64, b: u64, da: u64, db: u64) -> Option<BinaryJet> {
    let value = take!(exact_mul_words(a, b));
    let u = take!(exact_mul_words(da, b));
    let v = take!(exact_mul_words(a, db));
    let tangent = take!(exact_add_words(u, v));
    Some(BinaryJet {
        value,
        tangent,
        gradient_a: b,
        gradient_b: a,
        hvp_a: db,
        hvp_b: da,
    })
}

#[allow(clippy::question_mark)]
pub fn exact_square_jet(a: u64, da: u64) -> Option<UnaryJet> {
    let value = take!(exact_mul_words(a, a));
    let gradient = take!(exact_mul_words(TWO, a));
    let tangent = take!(exact_mul_words(gradient, da));
    let hvp = take!(exact_mul_words(TWO, da));
    Some(UnaryJet {
        value,
        tangent,
        gradient,
        hvp,
    })
}

#[allow(clippy::question_mark)]
pub fn exact_reciprocal_jet(a: u64, da: u64) -> Option<UnaryJet> {
    let value = take!(exact_div_words(ONE, a));
    let square = take!(exact_mul_words(value, value));
    let gradient = negate_word(square);
    let tangent = take!(exact_mul_words(gradient, da));
    let twice = take!(exact_mul_words(TWO, square));
    let curvature = take!(exact_mul_words(twice, value));
    let hvp = take!(exact_mul_words(curvature, da));
    Some(UnaryJet {
        value,
        tangent,
        gradient,
        hvp,
    })
}

#[allow(clippy::question_mark)]
pub fn exact_div_jet(a: u64, b: u64, da: u64, db: u64) -> Option<BinaryJet> {
    let value = take!(exact_div_words(a, b));
    let inv = take!(exact_div_words(ONE, b));
    let gradient_b = negate_word(take!(exact_mul_words(value, inv)));
    let cross = negate_word(take!(exact_mul_words(inv, inv)));
    let u = take!(exact_mul_words(inv, da));
    let v = take!(exact_mul_words(gradient_b, db));
    let tangent = take!(exact_add_words(u, v));
    let hvp_a = take!(exact_mul_words(cross, db));
    let twice = take!(exact_mul_words(TWO, value));
    let temp = take!(exact_mul_words(twice, inv));
    let curvature = take!(exact_mul_words(temp, inv));
    let h = take!(exact_mul_words(cross, da));
    let k = take!(exact_mul_words(curvature, db));
    let hvp_b = take!(exact_add_words(h, k));
    Some(BinaryJet {
        value,
        tangent,
        gradient_a: inv,
        gradient_b,
        hvp_a,
        hvp_b,
    })
}
