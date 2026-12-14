//! Staged strict-extremum selection on ordered keys. The caller supplies
//! finite, normalized binary64 keys (or any totally ordered u64 keys).
//! Keep the previously certified scalar and workspace sources unchanged.

pub const LIMIT: usize = 1_048_576;

/// Unique minimum of a nonempty bounded slice. Ties at the minimum reject;
/// ties at nonminimal keys do not. Maximum is obtained by reversing keys.
pub fn unique_min_key(keys: &[u64]) -> Option<usize> {
    if keys.is_empty() || keys.len() > LIMIT { return None; }
    let mut best = 0;
    let mut value = keys[0];
    let mut tied = false;
    let mut i = 1;
    while i < keys.len() {
        let key = keys[i];
        if key < value {
            best = i;
            value = key;
            tied = false;
        } else if key == value {
            tied = true;
        }
        i += 1;
    }
    if tied { None } else { Some(best) }
}

/// Dot-product instruction block, with absolute operand/target positions.
pub enum DotOp {
    Mul(usize, usize),
    Add(usize, usize),
}

#[derive(Clone, Copy)]
pub struct Operand {
    pub left: usize,
    pub right: usize,
}

/// Emit one complete left-to-right dot product. All source operands must
/// precede base. Reject an empty dot product, bad operands or excess extent.
/// The result contains the exact block and its absolute final output index.
pub fn dot_block(operands: &[Operand], base: usize) -> Option<(Vec<DotOp>, usize)> {
    let n = operands.len();
    if n == 0 || n > LIMIT || base > LIMIT { return None; }
    if 2*n-1 > LIMIT-base { return None; }
    let mut code = Vec::new();
    let mut target = base;
    let mut valid = true;
    let mut i = 0;
    while i < n {
        let a = operands[i].left;
        let b = operands[i].right;
        valid = valid && a < base && b < base;
        code.push(DotOp::Mul(a,b));
        if i != 0 {
            code.push(DotOp::Add(target-1,target));
            target += 1;
        }
        target += 1;
        i += 1;
    }
    if valid { Some((code,target-1)) } else { None }
}
