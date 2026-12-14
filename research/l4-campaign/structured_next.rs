//! Alternate staged integration of the newly verified workspace components.
//! The existing seeded module and all production code remain unchanged.
use super::*;
#[path = "structured_workspace.rs"]
mod workspace;
const _: () = assert!(workspace::LIMIT == MAX_NODES);

/// The selected output may be an input or any instruction result. The seed
/// initializer is independently verified; this wrapper remains a candidate.
pub fn selected_ad(inputs: &[ActiveWord], active: &[bool], code: &[Instruction],
                   selected: usize, weight: ActiveWord) -> Option<RoundedResult> {
    if inputs.len() != active.len() { return None; }
    let total = inputs.len().checked_add(code.len())?;
    let zero = ActiveWord { value: 0, direction: 0 };
    let seeds = workspace::selected_seed(total, selected, weight, zero)?;
    seeded_ad(inputs, active, code, &seeds)
}

/// Use the proved prefix and new proved suffix, and translate each suffix
/// opcode to the existing native Instruction type. This composition and the
/// adapter are regression-tested, not yet extracted end-to-end.
pub fn sample_sd_plan(n: usize) -> Option<ReductionPlan> {
    let (inputs, ops, total) = seed_policy::reduction_extent(n, Reduction::SampleSd)?;
    let (mut code, _, _) = reduction_prefix(n, inputs, false, false)?;
    let (tail, output) = workspace::sample_sd_tail(n)?;
    for op in tail {
        code.push(match op {
            workspace::SdOp::Div(a,b) => Instruction::Div(a,b),
            workspace::SdOp::Sub(a,b) => Instruction::Sub(a,b),
            workspace::SdOp::Square(a) => Instruction::Square(a),
            workspace::SdOp::Add(a,b) => Instruction::Add(a,b),
            workspace::SdOp::Sqrt(a) => Instruction::Sqrt(a),
        });
    }
    if code.len() != ops || output+1 != total { return None; }
    let constants = vec![ActiveWord { value: count_word(n)?, direction: 0 },
                         ActiveWord { value: count_word(n-1)?, direction: 0 }];
    Some(ReductionPlan { data_inputs:n, constants, code, outputs:vec![output] })
}

/// Complete alternative matrix builder using the exact contiguous arena
/// placement primitive. Check every emitted index against its region; the
/// per-cell emission and translation remain open native proof obligations.
pub fn matmul_regions(rows: usize, inner: usize, cols: usize) -> Option<MatmulPlan> {
    let (left, right, inputs, per, total) = seed_policy::matmul_extent(rows, inner, cols)?;
    let cells = rows.checked_mul(cols)?;
    let bounds = workspace::arena_boundaries(&vec![per; cells], inputs, total)?;
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    for cell in 0..cells {
        let r = cell / cols;
        let c = cell % cols;
        let base = bounds[cell];
        let mut acc = 0;
        for k in 0..inner {
            let a = layout_policy::row_major(r,inner,k,left)?;
            let b = layout_policy::offset_index(left,layout_policy::row_major(k,cols,c,right)?,inputs)?;
            let target = append(&mut code,inputs,Instruction::Mul(a,b))?;
            let expected = base + if k == 0 { 0 } else { 2*k-1 };
            if target != expected { return None; }
            acc = if k == 0 { target } else {
                let a = append(&mut code,inputs,Instruction::Add(acc,target))?;
                if a != base+2*k { return None; }
                a
            };
        }
        if acc+1 != bounds[cell+1] { return None; }
        outputs.push(acc);
    }
    if inputs+code.len() != total { return None; }
    Some(MatmulPlan { inputs,code,outputs })
}

#[cfg(test)]
#[path = "structured_next_tests.rs"]
mod tests;
