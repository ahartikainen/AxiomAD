//! Candidate-free bounded exact-only local jets for sqrt and FMA.
//! Every intermediate must be exactly representable. FMA here requires an
//! exact product before addition; it is not the unrestricted rounded FMA API.
use crate::exact_arithmetic::{
    exact_add_words, exact_div_words, exact_mul_jet, exact_mul_words, UnaryJet,
};
use crate::native_guards::negate_word;
use crate::rounded_arithmetic::rounded_sqrt_words;

const ONE: u64 = 0x3ff0_0000_0000_0000;
const TWO: u64 = 0x4000_0000_0000_0000;
const SIGN: u64 = 0x8000_0000_0000_0000;

macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return None,
        }
    };
}

/// Positive exact square root with the square checked using exact arithmetic.
#[allow(clippy::question_mark)]
pub fn exact_positive_sqrt_words(a: u64) -> Option<u64> {
    let v = take!(rounded_sqrt_words(a));
    if v == 0 || v >= SIGN {
        return None;
    }
    let s = take!(exact_mul_words(v, v));
    if s != a {
        return None;
    }
    Some(v)
}

/// Square root local jet on the strictly positive differentiability domain.
/// Rejects unless every intermediate is representable by a finite word.
#[allow(clippy::question_mark)]
pub fn exact_sqrt_jet(a: u64, da: u64) -> Option<UnaryJet> {
    let v = take!(exact_positive_sqrt_words(a));
    let den = take!(exact_mul_words(TWO, v));
    let g = take!(exact_div_words(ONE, den));
    let t = take!(exact_mul_words(g, da));
    let twice = take!(exact_mul_words(TWO, a));
    let h = negate_word(take!(exact_div_words(t, twice)));
    Some(UnaryJet {
        value: v,
        tangent: t,
        gradient: g,
        hvp: h,
    })
}

/// Local jet of three active scalar inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TernaryJet {
    pub value: u64,
    pub tangent: u64,
    pub gradient_a: u64,
    pub gradient_b: u64,
    pub gradient_c: u64,
    pub hvp_a: u64,
    pub hvp_b: u64,
    pub hvp_c: u64,
}

/// Exact-only FMA jet, with a conservative sequential admission policy.
#[allow(clippy::question_mark)]
pub fn exact_fma_jet(a: u64, b: u64, c: u64, da: u64, db: u64, dc: u64) -> Option<TernaryJet> {
    let p = take!(exact_mul_jet(a, b, da, db));
    let value = take!(exact_add_words(p.value, c));
    let tangent = take!(exact_add_words(p.tangent, dc));
    Some(TernaryJet {
        value,
        tangent,
        gradient_a: p.gradient_a,
        gradient_b: p.gradient_b,
        gradient_c: ONE,
        hvp_a: p.hvp_a,
        hvp_b: p.hvp_b,
        hvp_c: 0,
    })
}
