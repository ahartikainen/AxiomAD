//! Candidate native outer-block assembly, separate from registered production code.
//! Each append is atomic at the Option boundary: a rejected owned plan is dropped.
pub const LIMIT: usize = 1_048_576;

pub struct Assembly<T> {
    pub code: Vec<T>,
    pub outputs: Vec<usize>,
}

/// Checked append of a complete already-emitted dot block. Ownership is moved
/// rather than cloning the existing instruction arena. The caller must pass
/// blocks in grid order; the prior dot proof establishes the block contents.
pub fn append_block<T: Copy>(inputs: usize, per: usize, total: usize, cells: usize,
                             plan: Assembly<T>, block: &[T], output: usize) -> Option<Assembly<T>> {
    if inputs > LIMIT || per == 0 || per > LIMIT || total > LIMIT || cells > LIMIT {
        return None;
    }
    if plan.code.len() > LIMIT || plan.outputs.len() >= cells || block.len() != per {
        return None;
    }
    let end = inputs + plan.code.len() + per;
    if end > total || output != end - 1 { return None; }
    let mut code = plan.code;
    let mut outputs = plan.outputs;
    let mut i = 0;
    while i < block.len() {
        code.push(block[i]);
        i += 1;
    }
    outputs.push(output);
    Some(Assembly { code, outputs })
}

/// Final extent check before the candidate plan is exposed.
pub fn finish<T>(inputs: usize, total: usize, cells: usize,
                 plan: Assembly<T>) -> Option<Assembly<T>> {
    if inputs > LIMIT || plan.code.len() > LIMIT || total > LIMIT || cells > LIMIT {
        return None;
    }
    if inputs + plan.code.len() != total || plan.outputs.len() != cells { return None; }
    Some(plan)
}
