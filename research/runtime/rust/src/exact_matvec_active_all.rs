//! Atomic materialization of exact matrix-vector AD, with a bounded output size and active cotangents.
use crate::exact_matvec::{exact_matvec_row, ActiveWord};
use crate::exact_matvec_dynamic::{exact_matvec_dynamic_a, exact_matvec_dynamic_x};

fn output_count(len: usize, rows: usize, cols: usize) -> Option<usize> {
    // Guard before ordinary additions; bound output allocation, not arithmetic inputs.
    if len > 1_048_576 || rows > 1_048_576 || cols > 1_048_576 {
        return None;
    }
    match rows.checked_mul(cols) {
        Some(n) if n == len => (),
        _ => return None,
    }
    let count = rows + cols + len;
    if count > 1_048_576 {
        return None;
    }
    Some(count)
}

/// Coordinates are ordered as forward rows, shared-vector pullback,
/// then row-major matrix pullback. The latter two contain (VJP, directional VJP).
fn coordinate(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    seed: &[ActiveWord],
    i: usize,
) -> Option<(u64, u64)> {
    if i < seed.len() {
        exact_matvec_row(matrix, vector, seed.len(), i)
    } else {
        let j = i - seed.len();
        if j < vector.len() {
            exact_matvec_dynamic_x(matrix, seed, vector.len(), j)
        } else {
            let k = j - vector.len();
            // No matrix coordinate exists when the number of columns is zero.
            if vector.is_empty() || k >= matrix.len() {
                return None;
            }
            exact_matvec_dynamic_a(
                matrix.len(),
                vector,
                seed,
                k / vector.len(),
                k % vector.len(),
            )
        }
    }
}

/// Atomic result: None if the extent, output capacity, or any coordinate
/// rejects. Shape is (seed.len(), vector.len()); maximum output is 1,048,576
/// pairs. No caller-owned output is modified, and no partial Vec is returned.
/// Successful pairs are (value,JVP) for rows and (VJP,directional VJP) for input coordinates.
/// Allocation failure is outside the Rust/Aeneas modeled arithmetic contract.
#[allow(clippy::question_mark)]
pub fn exact_matvec_active_all(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    seed: &[ActiveWord],
) -> Option<Vec<(u64, u64)>> {
    let count = match output_count(matrix.len(), seed.len(), vector.len()) {
        Some(n) => n,
        None => return None,
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < count {
        match coordinate(matrix, vector, seed, i) {
            Some(p) => out.push(p),
            None => return None,
        }
        i += 1;
    }
    Some(out)
}
