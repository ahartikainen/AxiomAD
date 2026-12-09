//! Exact scalar binary64 negation, with a fully extractable public word API.
//!
//! The input and direction are raw IEEE-754 binary64 words, not floating
//! point values. Both must be finite. No allocation, external candidate,
//! floating-point intrinsic, receipt, process, or user-provided oracle is
//! involved. The results are exact (absolute error radius zero).

/// The four ordered coordinates of a one-input, one-output scalar function.
/// Each field contains a raw binary64 word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NegationJet {
    pub value: u64,
    pub tangent: u64,
    pub gradient: u64,
    pub hvp: u64,
}

fn finite(word: u64) -> bool {
    word / 4_503_599_627_370_496 % 2048 != 2047
}

fn flip(word: u64) -> u64 {
    if word >= 9_223_372_036_854_775_808 {
        word - 9_223_372_036_854_775_808
    } else {
        word + 9_223_372_036_854_775_808
    }
}

/// Evaluate `steps` successive negations of one active scalar input.
/// A zero-length chain is the identity. The tangent is the directional
/// derivative, the gradient is the scalar first derivative, and the HVP
/// is the scalar second derivative times the direction (always +0).
///
/// Returns `None` exactly when either input word is nonfinite. All finite
/// normal/subnormal words and both signed zeros are admitted. Odd parity
/// flips the sign of value and tangent; even parity preserves their bits.
/// The constant-time implementation supports every `u64` chain length.
pub fn exact_negation_chain_words(input: u64, direction: u64, steps: u64) -> Option<NegationJet> {
    if !finite(input) || !finite(direction) {
        return None;
    }
    if steps % 2 == 0 {
        Some(NegationJet {
            value: input,
            tangent: direction,
            gradient: 0x3ff0_0000_0000_0000,
            hvp: 0,
        })
    } else {
        Some(NegationJet {
            value: flip(input),
            tangent: flip(direction),
            gradient: 0xbff0_0000_0000_0000,
            hvp: 0,
        })
    }
}

/// Exact value, JVP, gradient and HVP of `f(x) = -x`.
pub fn exact_negation_words(input: u64, direction: u64) -> Option<NegationJet> {
    exact_negation_chain_words(input, direction, 1)
}
