//! Exact integrated nine-operator scalar SSA on the rows of an active A*x.
//! Experimental wrapper: local scalar and matrix paths are verified separately.
use crate::exact_matvec::{exact_matvec_row, ActiveWord};
use crate::exact_matvec_active_all::exact_matvec_active_all;
use crate::exact_ssa::MAX_NODES;
use crate::exact_ssa_extended::{exact_ssa_extended_ad, Instruction};

/// Output ordering: scalar (value,JVP), followed by vector and then row-major
/// matrix (gradient,HVP) pairs. The graph inputs are exactly the rows of A*x;
/// the last tape position is the scalar objective. No partial result escapes.
/// All three stages use their own exact ordered arithmetic admission policy.
#[allow(clippy::question_mark)]
pub fn exact_matvec_ssa_extended_ad(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    rows: usize,
    code: &[Instruction],
) -> Option<Vec<(u64, u64)>> {
    if rows > MAX_NODES
        || vector.len() > MAX_NODES
        || matrix.len() > MAX_NODES
        || code.len() > MAX_NODES
    {
        return None;
    }
    if rows + vector.len() + matrix.len() > MAX_NODES || rows + code.len() > MAX_NODES {
        return None;
    }
    match rows.checked_mul(vector.len()) {
        Some(n) if n == matrix.len() => (),
        _ => return None,
    }
    let leaves = match row_leaves(matrix, vector, rows) {
        Some(z) => z,
        None => return None,
    };
    let (trace, adj) = match exact_ssa_extended_ad(&leaves, code) {
        Some(r) => r,
        None => return None,
    };
    let seed = seed_leaves(&adj, rows);
    let all = match exact_matvec_active_all(matrix, vector, &seed) {
        Some(r) => r,
        None => return None,
    };
    Some(export(&trace, &all, rows))
}

#[allow(clippy::question_mark)]
fn row_leaves(
    matrix: &[ActiveWord],
    vector: &[ActiveWord],
    rows: usize,
) -> Option<Vec<ActiveWord>> {
    let mut leaves = Vec::new();
    let mut i = 0;
    while i < rows {
        match exact_matvec_row(matrix, vector, rows, i) {
            Some((value, direction)) => leaves.push(ActiveWord { value, direction }),
            None => return None,
        }
        i += 1;
    }
    Some(leaves)
}

fn seed_leaves(adj: &[(u64, u64)], rows: usize) -> Vec<ActiveWord> {
    let mut seed = Vec::new();
    let mut j = 0;
    while j < rows {
        let (value, direction) = adj[j];
        seed.push(ActiveWord { value, direction });
        j += 1;
    }
    seed
}

fn export(trace: &[(u64, u64)], all: &[(u64, u64)], rows: usize) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    out.push(trace[trace.len() - 1]);
    let mut k = rows;
    while k < all.len() {
        out.push(all[k]);
        k += 1;
    }
    out
}
