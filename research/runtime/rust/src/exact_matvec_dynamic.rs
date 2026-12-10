//! Exact directional pullback of a matrix-vector product with active seed.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet};
use crate::exact_matvec::ActiveWord;

fn extent_valid(len: usize, rows: usize, cols: usize) -> bool {
    match rows.checked_mul(cols) {
        Some(n) => n == len,
        None => false,
    }
}

#[allow(clippy::question_mark)]
fn step(a: ActiveWord, seed: ActiveWord, acc: (u64, u64)) -> Option<(u64, u64)> {
    let p = match exact_mul_jet(a.value, seed.value, a.direction, seed.direction) {
        Some(z) => z,
        None => return None,
    };
    let z = match exact_add_jet(acc.0, p.value, acc.1, p.tangent) {
        Some(z) => z,
        None => return None,
    };
    Some((z.value, z.tangent))
}

/// (A^T v, dA^T v + A^T dv) coordinate, with active seed directions.
#[allow(clippy::question_mark)]
pub fn exact_matvec_dynamic_x(
    matrix: &[ActiveWord],
    seed: &[ActiveWord],
    cols: usize,
    col: usize,
) -> Option<(u64, u64)> {
    if col >= cols || !extent_valid(matrix.len(), seed.len(), cols) {
        return None;
    }
    let mut r = 0;
    let mut acc = (0, 0);
    while r < seed.len() {
        match step(matrix[r * cols + col], seed[r], acc) {
            Some(z) => acc = z,
            None => return None,
        }
        r += 1;
    }
    Some(acc)
}

/// (v x^T, dv x^T + v dx^T) coordinate for an active seed.
#[allow(clippy::question_mark, clippy::manual_map)]
pub fn exact_matvec_dynamic_a(
    matrix_len: usize,
    vector: &[ActiveWord],
    seed: &[ActiveWord],
    row: usize,
    col: usize,
) -> Option<(u64, u64)> {
    if row >= seed.len()
        || col >= vector.len()
        || !extent_valid(matrix_len, seed.len(), vector.len())
    {
        return None;
    }
    let x = vector[col];
    let v = seed[row];
    match exact_mul_jet(x.value, v.value, x.direction, v.direction) {
        Some(p) => Some((p.value, p.tangent)),
        None => None,
    }
}
