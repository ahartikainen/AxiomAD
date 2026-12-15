//! Staged matrix plan using the previously proved grid and dot emitter and
//! the new verified append/finalization helper. Not a production entry point.
#[path = "matrix_assembly.rs"]
mod assembly;
#[path = "structured_matrix_grid.rs"]
mod grid;
#[path = "structured_selection.rs"]
mod selection;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op { Mul(usize, usize), Add(usize, usize) }

#[derive(Debug, PartialEq, Eq)]
pub struct Plan { pub inputs: usize, pub code: Vec<Op>, pub outputs: Vec<usize> }

pub fn matmul_assembly_plan(rows: usize, inner: usize, cols: usize) -> Option<Plan> {
    let g = grid::matrix_grid(rows.try_into().ok()?, inner.try_into().ok()?, cols.try_into().ok()?)?;
    let inputs = usize::try_from(g.inputs).ok()?;
    let total = usize::try_from(g.total).ok()?;
    let per = usize::try_from(g.per).ok()?;
    let cells = rows.checked_mul(cols)?;
    let mut plan = assembly::Assembly { code: Vec::with_capacity(total.checked_sub(inputs)?),
                                        outputs: Vec::with_capacity(cells) };
    let chunks = g.operands.chunks_exact(inner);
    if !chunks.remainder().is_empty() { return None; }
    let mut operands = Vec::with_capacity(inner);
    let mut translated = Vec::with_capacity(per);
    for chunk in chunks {
        operands.clear();
        for p in chunk {
            operands.push(selection::Operand { left: p.left.try_into().ok()?, right: p.right.try_into().ok()? });
        }
        let base = inputs.checked_add(plan.code.len())?;
        let (block, output) = selection::dot_block(&operands, base)?;
        translated.clear();
        translated.extend(block.into_iter().map(|op| match op {
            selection::DotOp::Mul(a,b) => Op::Mul(a,b),
            selection::DotOp::Add(a,b) => Op::Add(a,b),
        }));
        plan = assembly::append_block(inputs, per, total, cells, plan, &translated, output)?;
    }
    let plan = assembly::finish(inputs, total, cells, plan)?;
    Some(Plan { inputs, code: plan.code, outputs: plan.outputs })
}

#[cfg(test)]
#[path = "matrix_assembly_tests.rs"]
mod tests;
