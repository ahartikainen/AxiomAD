//! Checked indices used by the staged matrix and reduction builders.
pub const LIMIT: usize = 1_048_576;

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

/// The exact row-major offset, restricted to an admitted span. This checks
/// the linear span, rather than assuming the span is a multiple of stride.
pub fn row_major(row: usize, stride: usize, col: usize, span: usize) -> Option<usize> {
    if col >= stride || span > LIMIT { return None; }
    let base = match bounded_mul(row, stride) { Some(v) => v, None => return None };
    let idx = match bounded_add(base, col) { Some(v) => v, None => return None };
    if idx >= span { None } else { Some(idx) }
}

/// Place a relative index in an enclosing arena, without integer overflow.
pub fn offset_index(base: usize, idx: usize, span: usize) -> Option<usize> {
    if span > LIMIT { return None; }
    let pos = match bounded_add(base, idx) { Some(v) => v, None => return None };
    if pos >= span { None } else { Some(pos) }
}

/// Return the unique next tape target only when both operands are earlier.
/// A unary instruction passes its single operand twice.
pub fn step_target(inputs: usize, emitted: usize, a: usize, b: usize) -> Option<usize> {
    let target = match bounded_add(inputs, emitted) { Some(v) => v, None => return None };
    if target >= LIMIT || a >= target || b >= target { None } else { Some(target) }
}
