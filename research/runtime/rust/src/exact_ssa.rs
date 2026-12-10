//! Exact chronological scalar SSA. Inputs occupy the initial tape positions;
//! binary operations append positions and may reference only earlier positions.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet, exact_sub_jet};
use crate::exact_matvec::ActiveWord;

/// Maximum number of tape positions (including inputs).
pub const MAX_NODES: usize = 1_048_576;

/// 0 = add, 1 = subtract, 2 = multiply. Operands are absolute tape positions.
#[derive(Clone, Copy, Debug)]
pub struct Instruction {
    pub op: u8,
    pub left: usize,
    pub right: usize,
}

/// Execute a single independently specified arithmetic jet.
#[allow(clippy::manual_map)]
fn binary(op: u8, a: (u64, u64), b: (u64, u64)) -> Option<(u64, u64)> {
    let r = if op == 0 {
        exact_add_jet(a.0, b.0, a.1, b.1)
    } else if op == 1 {
        exact_sub_jet(a.0, b.0, a.1, b.1)
    } else if op == 2 {
        exact_mul_jet(a.0, b.0, a.1, b.1)
    } else {
        return None;
    };
    match r {
        Some(z) => Some((z.value, z.tangent)),
        None => None,
    }
}

/// Select the input or chronological operation at one tape position.
fn next(
    inputs: &[ActiveWord],
    code: &[Instruction],
    trace: &[(u64, u64)],
    i: usize,
) -> Option<(u64, u64)> {
    if i < inputs.len() {
        let x = inputs[i];
        binary(0, (x.value, x.direction), (0, 0))
    } else {
        let node = code[i - inputs.len()];
        if node.left >= i || node.right >= i {
            return None;
        }
        binary(node.op, trace[node.left], trace[node.right])
    }
}

/// Forward trace of all values and JVPs. Inputs are admitted by exact add-zero
/// (including its signed-zero convention). Invalid opcodes, nonchronological
/// references, nonfinite read words, inexact jets, and oversized tapes reject.
/// The final tape position is the scalar output. An empty tape is invalid.
#[allow(clippy::question_mark)]
pub fn exact_ssa_forward(inputs: &[ActiveWord], code: &[Instruction]) -> Option<Vec<(u64, u64)>> {
    if inputs.len() > MAX_NODES || code.len() > MAX_NODES {
        return None;
    }
    let total = inputs.len() + code.len();
    if total == 0 || total > MAX_NODES {
        return None;
    }
    let mut trace = Vec::new();
    let mut i = 0;
    while i < total {
        match next(inputs, code, &trace, i) {
            Some(p) => trace.push(p),
            None => return None,
        }
        i += 1;
    }
    Some(trace)
}

/// Local pullback jet for a binary node. The seed contains the cotangent and
/// its directional derivative. For multiplication the opposite operand's
/// value and tangent are included. Left and right edges are distinct even
/// when they reference the same tape position.
#[allow(clippy::question_mark)]
fn edge(op: u8, right: bool, a: (u64, u64), b: (u64, u64), seed: (u64, u64)) -> Option<(u64, u64)> {
    if op == 0 || (op == 1 && !right) {
        binary(0, seed, (0, 0))
    } else if op == 1 {
        binary(1, (0, 0), seed)
    } else if op == 2 {
        if right {
            binary(2, seed, a)
        } else {
            binary(2, seed, b)
        }
    } else {
        None
    }
}

/// Initialize the adjoint tape with a unit seed at the final position.
fn initial_adj(n: usize) -> Vec<(u64, u64)> {
    let mut adj = Vec::new();
    let mut k = 0;
    while k < n {
        adj.push((0, 0));
        k += 1;
    }
    if n > 0 {
        adj[n - 1] = (0x3ff0_0000_0000_0000, 0);
    }
    adj
}

/// One ordered reverse step. The two edges can have the same target.
#[allow(clippy::question_mark)]
fn reverse_step(
    trace: &[(u64, u64)],
    node: Instruction,
    k: usize,
    mut adj: Vec<(u64, u64)>,
) -> Option<Vec<(u64, u64)>> {
    if node.left >= k || node.right >= k {
        return None;
    }
    let a = trace[node.left];
    let b = trace[node.right];
    let seed = adj[k];
    let left = match edge(node.op, false, a, b, seed) {
        Some(z) => z,
        None => return None,
    };
    let right = match edge(node.op, true, a, b, seed) {
        Some(z) => z,
        None => return None,
    };
    let u = match binary(0, adj[node.left], left) {
        Some(z) => z,
        None => return None,
    };
    adj[node.left] = u;
    let v = match binary(0, adj[node.right], right) {
        Some(z) => z,
        None => return None,
    };
    adj[node.right] = v;
    Some(adj)
}

/// Internal reverse sweep over the validated forward tape. Accumulation is
/// ordered (left edge, then right edge; descending nodes).
#[allow(clippy::question_mark)]
fn reverse(trace: &[(u64, u64)], code: &[Instruction], inputs: usize) -> Option<Vec<(u64, u64)>> {
    if inputs > trace.len()
        || code.len() != trace.len() - inputs
        || trace.is_empty()
        || trace.len() > MAX_NODES
    {
        return None;
    }
    let mut adj = initial_adj(trace.len());
    let mut k = trace.len();
    while k > inputs {
        k -= 1;
        match reverse_step(trace, code[k - inputs], k, adj) {
            Some(z) => adj = z,
            None => return None,
        }
    }
    Some(adj)
}

/// Atomic result: (forward value/JVP trace, reverse gradient/HVP trace).
/// Reverse entries for inputs are derivatives of the scalar output with
/// respect to that input; entries for internal nodes are local adjoints.
/// Any inadmissible forward or reverse arithmetic rejects the entire result.
/// Allocation failure is not part of this exact numerical admission policy.
pub type SsaResult = (Vec<(u64, u64)>, Vec<(u64, u64)>);
#[allow(clippy::question_mark)]
pub fn exact_ssa_ad(inputs: &[ActiveWord], code: &[Instruction]) -> Option<SsaResult> {
    let trace = match exact_ssa_forward(inputs, code) {
        Some(t) => t,
        None => return None,
    };
    let adj = match reverse(&trace, code, inputs.len()) {
        Some(a) => a,
        None => return None,
    };
    Some((trace, adj))
}
