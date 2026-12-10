//! Candidate-free ordered exact binary64 reduction and its local AD jet.
//! Every intermediate prefix must satisfy the exact-add admission policy.
//! This is not a correctly rounded or compensated general-purpose sum.
use crate::exact_arithmetic::exact_add_words;

/// The empty sum is +0. Nonfinite, overflowing, or inexact prefixes reject.
pub fn exact_sum_words(words: &[u64]) -> Option<u64> {
    let mut i = 0;
    let mut acc = 0;
    while i < words.len() {
        match exact_add_words(acc, words[i]) {
            Some(w) => acc = w,
            None => return None,
        }
        i += 1;
    }
    Some(acc)
}

/// All input lanes are independent active coordinates. A direction is
/// required for every lane; use zero words for a gradient-only query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SumJet {
    pub value: u64,
    pub tangent: u64,
    pub input_count: usize,
}

/// Evaluate the primal and tangent in the same fixed input order. Return
/// no partial result if either sum or the direction extent is inadmissible.
#[allow(clippy::question_mark)]
pub fn exact_sum_jet(values: &[u64], directions: &[u64]) -> Option<SumJet> {
    if values.len() != directions.len() {
        return None;
    }
    let value = match exact_sum_words(values) {
        Some(w) => w,
        None => return None,
    };
    let tangent = match exact_sum_words(directions) {
        Some(w) => w,
        None => return None,
    };
    Some(SumJet { value, tangent, input_count: values.len() })
}

impl SumJet {
    /// A valid coordinate has derivative one.
    pub fn gradient_word(&self, i: usize) -> Option<u64> {
        if i < self.input_count { Some(0x3ff0_0000_0000_0000) } else { None }
    }

    /// The sum is linear, so its HVP is identically zero.
    pub fn hvp_word(&self, i: usize) -> Option<u64> {
        if i < self.input_count { Some(0) } else { None }
    }
}
