//! Exact row-major matrix-vector AD with shared active vector coordinates.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet};

/// One active coordinate and its direction, represented as binary64 words.
#[derive(Clone, Copy)]
pub struct ActiveWord {
    pub value: u64,
    pub direction: u64,
}

/// Validate the entire rectangular extent before computing a row offset.
fn row_offset(len: usize, rows: usize, cols: usize, row: usize) -> Option<usize> {
    if row >= rows {
        return None;
    }
    match rows.checked_mul(cols) {
        Some(n) if n == len => Some(row * cols),
        _ => None,
    }
}

#[allow(clippy::question_mark)]
fn row_step(a: ActiveWord, x: ActiveWord, acc: (u64, u64)) -> Option<(u64, u64)> {
    let p = match exact_mul_jet(a.value, x.value, a.direction, x.direction) {
        Some(p) => p,
        None => return None,
    };
    let z = match exact_add_jet(acc.0, p.value, acc.1, p.tangent) {
        Some(z) => z,
        None => return None,
    };
    Some((z.value, z.tangent))
}

/// Return one output coordinate (value, JVP) of A*x. `matrix` is row-major,
/// `vector` is shared across every row. Reject invalid rectangular extent,
/// row index or any inadmissible exact product/prefix in this row.
#[allow(clippy::question_mark)]
pub fn exact_matvec_row(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    rows: usize,
    row: usize,
) -> Option<(u64, u64)> {
    let offset = match row_offset(matrix.len(), rows, vector.len(), row) {
        Some(offset) => offset,
        None => return None,
    };
    let mut i = 0;
    let mut acc = (0, 0);
    while i < vector.len() {
        match row_step(matrix[offset + i], vector[i], acc) {
            Some(z) => acc = z,
            None => return None,
        }
        i += 1;
    }
    Some(acc)
}
