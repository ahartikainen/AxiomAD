//! Exact coordinate pullback and fixed-seed directional pullback of A*x.
//! No allocations; every local product and every column prefix is admitted
//! by the independently verified exact arithmetic policy.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet};
use crate::exact_matvec::ActiveWord;

fn extent_valid(len: usize, rows: usize, cols: usize) -> bool {
    match rows.checked_mul(cols) {
        Some(n) => n == len,
        None => false,
    }
}

#[allow(clippy::question_mark)]
fn pullback_step(a: ActiveWord, seed: u64, acc: (u64, u64)) -> Option<(u64, u64)> {
    let p = match exact_mul_jet(a.value, seed, a.direction, 0) {
        Some(p) => p,
        None => return None,
    };
    let z = match exact_add_jet(acc.0, p.value, acc.1, p.tangent) {
        Some(z) => z,
        None => return None,
    };
    Some((z.value, z.tangent))
}

/// Shared vector coordinate of (A^T seed, dA^T seed), in row order.
/// The seed is fixed; this is a local coordinate contract, not atomic
/// admission of the entire pullback. Columns are inferred by the caller.
#[allow(clippy::question_mark)]
pub fn exact_matvec_pullback_x(
    matrix: &[ActiveWord],
    seed: &[u64],
    cols: usize,
    col: usize,
) -> Option<(u64, u64)> {
    if col >= cols {
        return None;
    }
    if !extent_valid(matrix.len(), seed.len(), cols) {
        return None;
    }
    let mut r = 0;
    let mut acc = (0, 0);
    while r < seed.len() {
        match pullback_step(matrix[r * cols + col], seed[r], acc) {
            Some(z) => acc = z,
            None => return None,
        }
        r += 1;
    }
    Some(acc)
}

/// Matrix coordinate of (seed*x^T, seed*dx^T), with row-major shape
/// determined by seed.len() and vector.len(). matrix_len is the declared
/// matrix extent; actual matrix values/directions do not enter this result.
#[allow(clippy::question_mark)]
pub fn exact_matvec_pullback_a(
    matrix_len: usize,
    vector: &[ActiveWord],
    seed: &[u64],
    row: usize,
    col: usize,
) -> Option<(u64, u64)> {
    if row >= seed.len() {
        return None;
    }
    if col >= vector.len() {
        return None;
    }
    if !extent_valid(matrix_len, seed.len(), vector.len()) {
        return None;
    }
    let x = vector[col];
    let p = match exact_mul_jet(x.value, seed[row], x.direction, 0) {
        Some(p) => p,
        None => return None,
    };
    Some((p.value, p.tangent))
}
