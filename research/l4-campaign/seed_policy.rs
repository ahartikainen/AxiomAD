//! Executable admission and activity primitives for staged rounded SSA.
//! Extract this exact source independently; no floating candidate arithmetic.

pub const LIMIT: usize = 1_048_576;

pub fn tape_len(inputs: usize, active: usize, code: usize, seeds: usize) -> Option<usize> {
    if inputs != active || inputs > LIMIT || code > LIMIT { return None; }
    let total = inputs + code;
    if total == 0 || total > LIMIT || seeds != total { None } else { Some(total) }
}

pub fn finite(w: u64) -> bool {
    w / 4_503_599_627_370_496 % 2048 != 2047
}

pub fn mask_direction(value: u64, direction: u64, active: bool) -> Option<u64> {
    if !finite(value) || !finite(direction) { return None; }
    Some(if active { direction } else { 0 })
}

fn bounded_mul(a: usize, b: usize) -> Option<usize> {
    match a.checked_mul(b) {
        Some(v) if v <= LIMIT => Some(v),
        _ => None,
    }
}

fn bounded_add(a: usize, b: usize) -> Option<usize> {
    match a.checked_add(b) {
        Some(v) if v <= LIMIT => Some(v),
        _ => None,
    }
}

/// The positive-length row-major dot/matmul layout. Use bounded checked
/// intermediates even on 32-bit targets. Return (left cells, right cells,
/// total inputs, operations per output, total tape length).
pub fn matmul_extent(rows: usize, inner: usize, cols: usize) -> Option<(usize, usize, usize, usize, usize)> {
    if rows == 0 || inner == 0 || cols == 0 || rows > LIMIT || inner > LIMIT || cols > LIMIT { return None; }
    let left = match bounded_mul(rows, inner) { Some(v) => v, None => return None };
    let right = match bounded_mul(inner, cols) { Some(v) => v, None => return None };
    let inputs = match bounded_add(left, right) { Some(v) => v, None => return None };
    let per = inner + (inner - 1);
    let outputs = match bounded_mul(rows, cols) { Some(v) => v, None => return None };
    let ops = match bounded_mul(outputs, per) { Some(v) => v, None => return None };
    let total = match bounded_add(inputs, ops) { Some(v) => v, None => return None };
    Some((left,right,inputs,per,total))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reduction { Sum, Product, CumulativeSum, Mean, SampleSd }

/// Shape policy for the staged nonempty reductions. Tuple is
/// (data + constant inputs, number of instructions, total tape length).
pub fn reduction_extent(n: usize, kind: Reduction) -> Option<(usize, usize, usize)> {
    if n == 0 || n > LIMIT { return None; }
    let (extra, ops) = match kind {
        Reduction::Sum | Reduction::Product | Reduction::CumulativeSum => (0, n - 1),
        Reduction::Mean => (1, n),
        Reduction::SampleSd => {
            if n < 2 { return None; }
            (2, 4 * n + 1)
        }
    };
    let inputs = n + extra;
    let total = inputs + ops;
    if total > LIMIT { None } else { Some((inputs,ops,total)) }
}
