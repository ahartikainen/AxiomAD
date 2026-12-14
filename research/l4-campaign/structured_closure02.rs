//! Staged adapters for the independently extracted selection and dot emitter.
//! No production entry point or previous audit lock is modified.
use super::*;
#[path = "structured_selection.rs"]
mod selection;
const _: () = assert!(selection::LIMIT == MAX_NODES);

/// Select a unique finite extremum. Normalize both signed zeros before
/// ordering; invert keys for maximum. The native scan proof covers the key
/// array; normalization and this AD adapter are still regression-checked.
pub fn extrema_keys_ad(inputs: &[ActiveWord], active: &[bool], maximum: bool,
                      weight: ActiveWord) -> Option<(usize, RoundedResult)> {
    if inputs.is_empty() || inputs.len() > MAX_NODES || inputs.len() != active.len() { return None; }
    let mut keys = Vec::with_capacity(inputs.len());
    for x in inputs {
        if !seed_policy::finite(x.value) || !seed_policy::finite(x.direction) { return None; }
        let word = if x.value & !SIGN == 0 { 0 } else { x.value };
        let key = order_key(word);
        keys.push(if maximum { !key } else { key });
    }
    let best = selection::unique_min_key(&keys)?;
    Some((best, structured_next::selected_ad(inputs,active,&[],best,weight)?))
}

/// Row-major matrix plan using the proved dot emitter for every cell.
/// The construction of the operand arrays and final translation remain open
/// native proof obligations. Reuse operand storage across cells.
pub fn matmul_blocks(rows: usize, inner: usize, cols: usize) -> Option<MatmulPlan> {
    let (left,right,inputs,per,total) = seed_policy::matmul_extent(rows,inner,cols)?;
    let cells = rows.checked_mul(cols)?;
    let mut operands = Vec::with_capacity(inner);
    let mut code = Vec::with_capacity(total-inputs);
    let mut outputs = Vec::with_capacity(cells);
    for r in 0..rows {
        for c in 0..cols {
            operands.clear();
            for k in 0..inner {
                let a = layout_policy::row_major(r,inner,k,left)?;
                let b = layout_policy::offset_index(left,layout_policy::row_major(k,cols,c,right)?,inputs)?;
                operands.push(selection::Operand { left:a, right:b });
            }
            let base = inputs.checked_add(code.len())?;
            let (block,output) = selection::dot_block(&operands,base)?;
            if block.len() != per || output.checked_add(1)? != base.checked_add(per)? { return None; }
            for op in block {
                code.push(match op {
                    selection::DotOp::Mul(a,b) => Instruction::Mul(a,b),
                    selection::DotOp::Add(a,b) => Instruction::Add(a,b),
                });
            }
            outputs.push(output);
        }
    }
    if inputs.checked_add(code.len())? != total || outputs.len() != cells { return None; }
    Some(MatmulPlan { inputs,code,outputs })
}

#[cfg(test)]
#[path = "structured_closure02_tests.rs"]
mod tests;
