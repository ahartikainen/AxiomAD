//! Verification/reference adapters. The flat operand grid deliberately
//! materializes a schedule; it is not the memory-optimized production path.
use super::*;
#[path = "structured_matrix_grid.rs"]
mod grid;
#[path = "structured_selection.rs"]
mod selection;

pub fn extrema_grid_ad(inputs: &[ActiveWord], active: &[bool], maximum: bool,
                       weight: ActiveWord) -> Option<(usize, RoundedResult)> {
    if inputs.len() != active.len() || inputs.is_empty() || inputs.len() > MAX_NODES { return None; }
    let words: Vec<_> = inputs.iter().map(|x| grid::KeyInput { value: x.value, direction: x.direction }).collect();
    let keys = grid::finite_keys(&words, maximum)?;
    let best = selection::unique_min_key(&keys)?;
    Some((best, structured_next::selected_ad(inputs, active, &[], best, weight)?))
}

pub fn matmul_grid_plan(rows: usize, inner: usize, cols: usize) -> Option<MatmulPlan> {
    let g = grid::matrix_grid(rows.try_into().ok()?, inner.try_into().ok()?, cols.try_into().ok()?)?;
    let inputs = usize::try_from(g.inputs).ok()?;
    let total = usize::try_from(g.total).ok()?;
    let per = usize::try_from(g.per).ok()?;
    let cells = rows.checked_mul(cols)?;
    let mut code = Vec::with_capacity(total.checked_sub(inputs)?);
    let mut outputs = Vec::with_capacity(cells);
    let mut operands = Vec::with_capacity(inner);
    let chunks = g.operands.chunks_exact(inner);
    if !chunks.remainder().is_empty() { return None; }
    for chunk in chunks {
        operands.clear();
        for p in chunk {
            operands.push(selection::Operand { left: p.left.try_into().ok()?, right: p.right.try_into().ok()? });
        }
        let base = inputs.checked_add(code.len())?;
        let (block, output) = selection::dot_block(&operands, base)?;
        if block.len() != per || output.checked_add(1)? != base.checked_add(per)? { return None; }
        code.extend(block.into_iter().map(|op| match op {
            selection::DotOp::Mul(a,b) => Instruction::Mul(a,b),
            selection::DotOp::Add(a,b) => Instruction::Add(a,b),
        }));
        outputs.push(output);
    }
    if inputs.checked_add(code.len())? != total || outputs.len() != cells { return None; }
    Some(MatmulPlan { inputs,code,outputs })
}

#[cfg(test)]
#[path = "structured_closure04_tests.rs"]
mod tests;
