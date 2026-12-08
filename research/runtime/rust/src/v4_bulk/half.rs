//! Portable finite binary16/bfloat16 storage. Direct binary64-to-target RNE
//! avoids double rounding through binary32. All admitted words widen exactly.
//! No dependence on host half-precision arithmetic or an optional ISA.

fn narrow(x: f64, fraction: u32, exponent: u32) -> Option<u16> {
    let word = x.to_bits();
    let sign = ((word >> 48) & 0x8000) as u16;
    let ef = ((word >> 52) & 2047) as i32;
    if ef == 2047 {
        return None;
    }
    let mut m = word & ((1u64 << 52) - 1);
    let e = if ef == 0 {
        -1074
    } else {
        m |= 1u64 << 52;
        ef - 1075
    };
    if m == 0 {
        return Some(sign);
    }
    let bias = (1i32 << (exponent - 1)) - 1;
    let mut top = (63 - m.leading_zeros() as i32 + e).max(1 - bias);
    // The target quantum is 2^(top-fraction). With a binary64 source and
    // these two narrower formats the shift is strictly positive.
    let shift = top - fraction as i32 - e;
    debug_assert!(shift > 0);
    let mut q = if shift >= 64 {
        0
    } else {
        let q = m >> shift;
        let r = m & ((1u64 << shift) - 1);
        let h = 1u64 << (shift - 1);
        q + u64::from(r > h || (r == h && q & 1 == 1))
    };
    if q == 1u64 << (fraction + 1) {
        top += 1;
        q >>= 1;
    }
    if top > bias {
        return None; // Rounded result would overflow to infinity.
    }
    let implicit = 1u64 << fraction;
    let bits = if q < implicit {
        q // subnormal or signed zero
    } else {
        (((top + bias) as u64) << fraction) | (q - implicit)
    };
    Some(sign | bits as u16)
}

fn widen(word: u16, fraction: u32, exponent: u32) -> f64 {
    let sign = word & 0x8000 != 0;
    let max_exp = (1u16 << exponent) - 1;
    let ef = (word >> fraction) & max_exp;
    let frac = word & ((1u16 << fraction) - 1);
    if ef == max_exp {
        return if frac == 0 {
            if sign {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            }
        } else {
            f64::NAN
        };
    }
    let bias = (1i32 << (exponent - 1)) - 1;
    let (m, e) = if ef == 0 {
        (frac, 1 - bias - fraction as i32)
    } else {
        (frac | (1 << fraction), ef as i32 - bias - fraction as i32)
    };
    // Both integer significand and power of two are exactly representable;
    // the product is finite and normal in binary64, or zero.
    let magnitude = f64::from(m) * f64::from_bits(((e + 1023) as u64) << 52);
    if sign {
        -magnitude
    } else {
        magnitude
    }
}

macro_rules! storage_type {
    ($name:ident, $fraction:expr, $exponent:expr) => {
        #[repr(transparent)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name(u16);
        impl $name {
            /// Decode a raw word, including special values; plan admission
            /// separately rejects nonfinite data.
            pub const fn from_bits(word: u16) -> Self {
                Self(word)
            }
            pub const fn to_bits(self) -> u16 {
                self.0
            }
            /// Direct nearest-even conversion. NaN, infinity and rounded
            /// overflow are rejected, while signed zeros are preserved.
            pub fn from_f64(value: f64) -> Option<Self> {
                narrow(value, $fraction, $exponent).map(Self)
            }
            pub(super) fn words(xs: &[Self]) -> &[u16] {
                // SAFETY: transparent wrapper around one initialized u16;
                // same alignment, element size, length and shared lifetime.
                unsafe { std::slice::from_raw_parts(xs.as_ptr().cast(), xs.len()) }
            }
            pub fn to_f64(self) -> f64 {
                widen(self.0, $fraction, $exponent)
            }
        }
        impl From<$name> for f64 {
            fn from(word: $name) -> Self {
                word.to_f64()
            }
        }
    };
}
storage_type!(Binary16, 10, 5);
storage_type!(BFloat16, 7, 8);

#[cfg(test)]
mod tests {
    use super::*;

    fn boundaries(frac: u32, exp: u32) {
        let stop = ((1u16 << exp) - 1) << frac;
        // Every finite encoding, both signed zeros, and all NaN/Inf words.
        for word in 0..=u16::MAX {
            let x = widen(word, frac, exp);
            let actual = narrow(x, frac, exp);
            if word & 0x7fff < stop {
                assert_eq!(actual, Some(word));
            } else {
                assert!(actual.is_none());
            }
        }
        // Every midpoint between consecutive nonnegative finite words,
        // with both adjacent binary64 words and both signs. The overflow
        // midpoint uses the next hypothetical power of two.
        for word in 0..stop {
            let lo = widen(word, frac, exp);
            let hi = if word + 1 == stop {
                lo + (lo - widen(word - 1, frac, exp))
            } else {
                widen(word + 1, frac, exp)
            };
            let mid = (lo + hi) * 0.5;
            let below = f64::from_bits(mid.to_bits() - 1);
            let above = f64::from_bits(mid.to_bits() + 1);
            let tie = if word & 1 == 0 { word } else { word + 1 };
            for (x, expected) in [(below, word), (mid, tie), (above, word + 1)] {
                for negative in [false, true] {
                    let sign = if negative { 0x8000 } else { 0 };
                    let target = (expected < stop).then_some(expected | sign);
                    assert_eq!(
                        narrow(if negative { -x } else { x }, frac, exp),
                        target,
                        "format {frac}/{exp} at {word:#06x} x={x}"
                    );
                }
            }
        }
    }
    #[test]
    fn exhaustive_half_words_and_rounding_boundaries() {
        boundaries(10, 5);
        boundaries(7, 8);
    }
    #[test]
    fn direct_narrowing_avoids_double_rounding() {
        for (f, e) in [(10, 5), (7, 8)] {
            // Exactly halfway between 1 and its successor, then move one
            // binary64 ulp above it. A binary32 intermediary loses the side.
            let mid = (widen(((1u16 << (e - 1)) - 1) << f, f, e)
                + widen((((1u16 << (e - 1)) - 1) << f) + 1, f, e))
                * 0.5;
            let x = f64::from_bits(mid.to_bits() + 1);
            assert_ne!(narrow(x, f, e), narrow(f64::from(x as f32), f, e));
        }
    }
}
