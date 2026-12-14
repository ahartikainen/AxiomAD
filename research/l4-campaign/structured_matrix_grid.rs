//! Staged, independently extractable matrix operand schedule and finite key policy.
//! All intermediate shape arithmetic uses u64, independent of host pointer width.
//! The grid is a verification/reference lowering, not the production allocator.

pub const LIMIT: u64 = 1_048_576;
pub const KEY_LIMIT: usize = 1_048_576;
pub const SIGN: u64 = 0x8000000000000000;
pub const TOP: u64 = 0xffffffffffffffff;

pub fn finite_key(word: u64, maximum: bool) -> Option<u64> {
    if word / 4_503_599_627_370_496 % 2048 == 2047 { return None; }
    let normalized = if word == SIGN { 0 } else { word };
    let key = if normalized < SIGN { normalized + SIGN } else { TOP - normalized };
    Some(if maximum { TOP - key } else { key })
}

#[derive(Clone, Copy)]
pub struct GridOperand {
    pub left: u64,
    pub right: u64,
}

pub struct MatrixGrid {
    pub inputs: u64,
    pub per: u64,
    pub total: u64,
    pub operands: Vec<GridOperand>,
}

/// The exact cell-major, contraction-minor operand schedule for a bounded
/// row-major matrix product. Empty shapes and oversized tapes reject.
/// Each cell's contiguous inner operands feed the previously proved dot block.
pub fn matrix_grid(rows: u64, inner: u64, cols: u64) -> Option<MatrixGrid> {
    if rows == 0 || inner == 0 || cols == 0 || rows > LIMIT || inner > LIMIT || cols > LIMIT {
        return None;
    }
    let left = rows * inner;
    let right = inner * cols;
    let inputs = left + right;
    let per = 2 * inner - 1;
    let cells = rows * cols;
    let total = inputs + cells * per;
    if total > LIMIT { return None; }
    let count = cells * inner;
    let stride = cols * inner;
    let mut operands = Vec::new();
    let mut q = 0;
    while q < count {
        let row = q / stride;
        let col = (q / inner) % cols;
        let k = q % inner;
        operands.push(GridOperand { left: row * inner + k, right: left + k * cols + col });
        q += 1;
    }
    Some(MatrixGrid { inputs, per, total, operands })
}

#[derive(Clone, Copy)]
pub struct KeyInput {
    pub value: u64,
    pub direction: u64,
}

pub fn finite_pair_key(x: KeyInput, maximum: bool) -> Option<u64> {
    if x.direction / 4_503_599_627_370_496 % 2048 == 2047 { return None; }
    finite_key(x.value, maximum)
}

/// The full bounded key conversion loop. Invalid pairs cause whole-array
/// rejection, never a partial key array. Direction admission is independent
/// of activity and agrees with the existing seeded AD input policy.
pub fn finite_keys(inputs: &[KeyInput], maximum: bool) -> Option<Vec<u64>> {
    let n = inputs.len();
    if n == 0 || n > KEY_LIMIT { return None; }
    let mut keys = Vec::new();
    let mut valid = true;
    let mut i = 0;
    while i < n {
        match finite_pair_key(inputs[i], maximum) {
            Some(key) => keys.push(key),
            None => { keys.push(0); valid = false; }
        }
        i += 1;
    }
    if valid { Some(keys) } else { None }
}
