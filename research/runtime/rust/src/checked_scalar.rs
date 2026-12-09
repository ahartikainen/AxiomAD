//! Opt-in finite binary64 arithmetic certificates. Candidate production is
//! intentionally outside the integer-only checker. A rejection is an error,
//! including otherwise correct results with an unsupported alignment gap.
use crate::native_guards::{
    certified_literal, certify_scalar_word, finite_word, CertifiedWord, WordCandidate,
};

/// The machine is a candidate provider, not a trusted numerical oracle.
#[derive(Clone, Copy)]
pub(crate) struct HardwareCandidate;
impl WordCandidate for HardwareCandidate {
    fn candidate(self, op: u8, a: u64, b: u64, c: u64) -> u64 {
        let (a, b, c) = (f64::from_bits(a), f64::from_bits(b), f64::from_bits(c));
        match op {
            0 => crate::negate_f64(a),
            1 => a * a,
            2 => 1.0 / a,
            3 => a + b,
            4 => a - b,
            5 => a * b,
            6 => a / b,
            7 => a.sqrt(),
            8 => a.mul_add(b, c),
            _ => f64::NAN,
        }
        .to_bits()
    }
}
/// The optional integer provider never calls floating-point arithmetic.
/// A rejection is represented by a NaN sentinel, which the existing
/// independent finite certificate gate must reject.
#[derive(Clone, Copy)]
pub(crate) struct WorkspaceCandidate<const INTEGER: bool>;
impl<const INTEGER: bool> WordCandidate for WorkspaceCandidate<INTEGER> {
    fn candidate(self, op: u8, a: u64, b: u64, c: u64) -> u64 {
        if !INTEGER {
            return HardwareCandidate.candidate(op, a, b, c);
        }
        use crate::rounded_arithmetic::*;
        let result = match op {
            0 => Some(crate::native_guards::negate_word(a)),
            1 => rounded_mul_words(a, a),
            2 => rounded_div_words(0x3ff0_0000_0000_0000, a),
            3 => rounded_add_words(a, b),
            4 => rounded_sub_words(a, b),
            5 => rounded_mul_words(a, b),
            6 => rounded_div_words(a, b),
            7 => rounded_sqrt_words(a),
            8 => rounded_fma_words(a, b, c),
            _ => None,
        };
        result.unwrap_or(0x7ff8_0000_0000_0000)
    }
}
pub(crate) type CheckedWord<const INTEGER: bool> = CertifiedWord<WorkspaceCandidate<INTEGER>>;
pub(crate) fn checked_literal<const INTEGER: bool>(value: f64) -> CheckedWord<INTEGER> {
    certified_literal(WorkspaceCandidate::<INTEGER>, value.to_bits())
}
pub(crate) fn checked_value<const INTEGER: bool>(value: CheckedWord<INTEGER>) -> f64 {
    value.word.map_or(f64::NAN, f64::from_bits)
}

/// Operation in the opt-in checked scalar API.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedScalarOp {
    Neg = 0,
    Square = 1,
    Reciprocal = 2,
    Add = 3,
    Sub = 4,
    Mul = 5,
    Div = 6,
    Sqrt = 7,
    Fma = 8,
}

/// Why a candidate could not be certified. Rejection never exposes a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarCertificateError {
    NonfiniteInput,
    NonfiniteResult,
    Uncertified,
}

/// Verify an independently supplied result bit pattern. Unused operands are
/// ignored. NaNs/infinities are outside this finite-result contract. A false
/// negative is possible on large exponent gaps in add/sub/FMA; a caller must
/// not substitute its unverified candidate on error.
pub fn verify_scalar_candidate(
    op: CheckedScalarOp,
    a: u64,
    b: u64,
    c: u64,
    out: u64,
) -> Result<(), ScalarCertificateError> {
    if !finite_word(a)
        || (matches!(
            op,
            CheckedScalarOp::Add
                | CheckedScalarOp::Sub
                | CheckedScalarOp::Mul
                | CheckedScalarOp::Div
                | CheckedScalarOp::Fma
        ) && !finite_word(b))
        || (op == CheckedScalarOp::Fma && !finite_word(c))
    {
        return Err(ScalarCertificateError::NonfiniteInput);
    }
    if !finite_word(out) {
        return Err(ScalarCertificateError::NonfiniteResult);
    }
    let accepted = certify_scalar_word(op as u8, a, b, c, out);
    if accepted {
        Ok(())
    } else {
        Err(ScalarCertificateError::Uncertified)
    }
}

/// Produce a candidate with the native hardware/libm path and independently
/// check it before returning. This is not the default V4 primitive backend.
pub fn checked_scalar(
    op: CheckedScalarOp,
    a: f64,
    b: f64,
    c: f64,
) -> Result<f64, ScalarCertificateError> {
    let candidate = f64::from_bits(HardwareCandidate.candidate(
        op as u8,
        a.to_bits(),
        b.to_bits(),
        c.to_bits(),
    ));
    verify_scalar_candidate(
        op,
        a.to_bits(),
        b.to_bits(),
        c.to_bits(),
        candidate.to_bits(),
    )?;
    Ok(candidate)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_scalar_exact_and_boundary_results() {
        use CheckedScalarOp::*;
        let min = f64::from_bits(1);
        let cases = [
            (Neg, 0.0, 0.0, 0.0, -0.0),
            (Neg, -0.0, 0.0, 0.0, 0.0),
            (Square, -3.0, 0.0, 0.0, 9.0),
            (Reciprocal, -4.0, 0.0, 0.0, -0.25),
            (Add, 1.0, f64::EPSILON / 2.0, 0.0, 1.0),
            (Add, -0.0, -0.0, 0.0, -0.0),
            (Add, min, min, 0.0, 2.0 * min),
            (
                Add,
                f64::MIN_POSITIVE,
                -min,
                0.0,
                f64::from_bits((1 << 52) - 1),
            ),
            (Sub, -3.0, -3.0, 0.0, 0.0),
            (Mul, -min, 0.5, 0.0, -0.0),
            (Mul, min, 1.5, 0.0, 2.0 * min),
            (Div, 1.0, 3.0, 0.0, 1.0 / 3.0),
            (Div, f64::MAX, 1.0, 0.0, f64::MAX),
            (Sqrt, -0.0, 0.0, 0.0, -0.0),
            (Sqrt, min, 0.0, 0.0, min.sqrt()),
            (Sqrt, 2.0, 0.0, 0.0, 2.0_f64.sqrt()),
            (
                Fma,
                1.0 + f64::EPSILON,
                1.0 - f64::EPSILON,
                -1.0,
                -f64::EPSILON * f64::EPSILON,
            ),
        ];
        for (op, a, b, c, expected) in cases {
            let out = checked_scalar(op, a, b, c).unwrap();
            assert_eq!(out.to_bits(), expected.to_bits(), "{op:?}");
            for wrong in [expected.to_bits() ^ 1, expected.to_bits() ^ (1u64 << 63)] {
                assert!(
                    verify_scalar_candidate(op, a.to_bits(), b.to_bits(), c.to_bits(), wrong)
                        .is_err(),
                    "{op:?}"
                );
            }
        }
    }

    #[test]
    fn checked_scalar_rejects_nonfinite_and_unsupported_cases() {
        use CheckedScalarOp::*;
        use ScalarCertificateError::*;
        assert_eq!(checked_scalar(Add, 1.0, f64::NAN, 0.0), Err(NonfiniteInput));
        assert_eq!(checked_scalar(Div, 1.0, 0.0, 0.0), Err(NonfiniteResult));
        assert_eq!(checked_scalar(Sqrt, -1.0, 0.0, 0.0), Err(NonfiniteResult));
        assert_eq!(
            checked_scalar(Mul, f64::MAX, 2.0, 0.0),
            Err(NonfiniteResult)
        );
        assert_eq!(
            checked_scalar(Add, 1.0, f64::from_bits(1), 0.0),
            Err(Uncertified)
        );
        assert_eq!(checked_scalar(Neg, 1.0, f64::NAN, f64::NAN).unwrap(), -1.0);
        assert!(verify_scalar_candidate(Div, 1.0f64.to_bits(), 0, 0, 0).is_err());
        assert!(verify_scalar_candidate(Sqrt, (-1.0f64).to_bits(), 0, 0, 0).is_err());
    }
}
