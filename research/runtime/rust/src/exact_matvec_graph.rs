//! Composition of two matrix-vector row jets with a scalar arithmetic node.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet, exact_sub_jet};
use crate::exact_matvec::{exact_matvec_row, ActiveWord};

/// Evaluate add (0), subtract (1), or multiply (2) of two selected rows
/// of the same active matrix-vector product. The rows may be identical.
/// Every intermediate row jet and final arithmetic jet must be exact.
#[allow(clippy::question_mark, clippy::manual_map)]
pub fn exact_matvec_binary(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    rows: usize,
    left: usize,
    right: usize,
    op: u8,
) -> Option<(u64, u64)> {
    if op > 2 {
        return None;
    }
    let a = match exact_matvec_row(matrix, vector, rows, left) {
        Some(z) => z,
        None => return None,
    };
    let b = match exact_matvec_row(matrix, vector, rows, right) {
        Some(z) => z,
        None => return None,
    };
    let r = if op == 0 {
        exact_add_jet(a.0, b.0, a.1, b.1)
    } else if op == 1 {
        exact_sub_jet(a.0, b.0, a.1, b.1)
    } else {
        exact_mul_jet(a.0, b.0, a.1, b.1)
    };
    match r {
        Some(z) => Some((z.value, z.tangent)),
        None => None,
    }
}
