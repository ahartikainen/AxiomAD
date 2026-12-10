//! Experimental extended exact scalar SSA for unary, binary and ternary
//! local jets. The existing verified `exact_ssa` module is left unchanged.
//! Every required local jet, edge product and ordered accumulation must be
//! exactly admitted. This is not a general rounded evaluator.
use crate::exact_arithmetic::{
    exact_add_jet, exact_div_jet, exact_mul_jet, exact_reciprocal_jet, exact_square_jet,
    exact_sub_jet, BinaryJet, UnaryJet,
};
use crate::exact_extended_arithmetic::{exact_fma_jet, exact_sqrt_jet};
use crate::exact_matvec::ActiveWord;
use crate::exact_negation::exact_negation_words;
use crate::exact_ssa::{SsaResult, MAX_NODES};

type Pair = (u64, u64);

// Explicit matches and indexed loops are intentional: keep the extension
// suitable for subsequent Charon/Aeneas extraction.
macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return None,
        }
    };
}

/// Absolute chronological tape references. Only the operands of the selected
/// variant are read. The final tape position is the scalar objective.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Neg(usize),
    Square(usize),
    Reciprocal(usize),
    Div(usize, usize),
    Fma(usize, usize, usize),
    Sqrt(usize),
}

/// A local pullback coefficient and its directional derivative. Multiple
/// edges may target the same tape position; they are never deduplicated.
#[derive(Clone, Copy)]
struct Edge {
    target: usize,
    coefficient: Pair,
}

#[derive(Clone, Copy)]
struct Edges {
    first: Edge,
    second: Option<Edge>,
    third: Option<Edge>,
}

#[derive(Clone, Copy)]
struct NodeJet {
    pair: Pair,
    edges: Edges,
}

fn unary(index: usize, j: UnaryJet) -> NodeJet {
    NodeJet {
        pair: (j.value, j.tangent),
        edges: Edges {
            first: Edge {
                target: index,
                coefficient: (j.gradient, j.hvp),
            },
            second: None,
            third: None,
        },
    }
}

fn binary(left: usize, right: usize, j: BinaryJet) -> NodeJet {
    NodeJet {
        pair: (j.value, j.tangent),
        edges: Edges {
            first: Edge {
                target: left,
                coefficient: (j.gradient_a, j.hvp_a),
            },
            second: Some(Edge {
                target: right,
                coefficient: (j.gradient_b, j.hvp_b),
            }),
            third: None,
        },
    }
}

#[allow(clippy::question_mark)]
fn local(trace: &[Pair], node: Instruction) -> Option<NodeJet> {
    match node {
        Instruction::Neg(i) => {
            if i >= trace.len() {
                return None;
            }
            let (a, da) = trace[i];
            let j = take!(exact_negation_words(a, da));
            Some(unary(
                i,
                UnaryJet {
                    value: j.value,
                    tangent: j.tangent,
                    gradient: j.gradient,
                    hvp: j.hvp,
                },
            ))
        }
        Instruction::Square(i) | Instruction::Reciprocal(i) | Instruction::Sqrt(i) => {
            if i >= trace.len() {
                return None;
            }
            let (a, da) = trace[i];
            let j = take!(match node {
                Instruction::Square(_) => exact_square_jet(a, da),
                Instruction::Reciprocal(_) => exact_reciprocal_jet(a, da),
                Instruction::Sqrt(_) => exact_sqrt_jet(a, da),
                _ => return None,
            });
            Some(unary(i, j))
        }
        Instruction::Add(l, r)
        | Instruction::Sub(l, r)
        | Instruction::Mul(l, r)
        | Instruction::Div(l, r) => {
            if l >= trace.len() || r >= trace.len() {
                return None;
            }
            let (a, da) = trace[l];
            let (b, db) = trace[r];
            let j = take!(match node {
                Instruction::Add(_, _) => exact_add_jet(a, b, da, db),
                Instruction::Sub(_, _) => exact_sub_jet(a, b, da, db),
                Instruction::Mul(_, _) => exact_mul_jet(a, b, da, db),
                Instruction::Div(_, _) => exact_div_jet(a, b, da, db),
                _ => return None,
            });
            Some(binary(l, r, j))
        }
        Instruction::Fma(l, r, t) => {
            if l >= trace.len() || r >= trace.len() || t >= trace.len() {
                return None;
            }
            let (a, da) = trace[l];
            let (b, db) = trace[r];
            let (c, dc) = trace[t];
            let j = take!(exact_fma_jet(a, b, c, da, db, dc));
            Some(NodeJet {
                pair: (j.value, j.tangent),
                edges: Edges {
                    first: Edge {
                        target: l,
                        coefficient: (j.gradient_a, j.hvp_a),
                    },
                    second: Some(Edge {
                        target: r,
                        coefficient: (j.gradient_b, j.hvp_b),
                    }),
                    third: Some(Edge {
                        target: t,
                        coefficient: (j.gradient_c, j.hvp_c),
                    }),
                },
            })
        }
    }
}

/// Exact local jet propagation: multiply the coefficient curve by the seed
/// curve. The tangent is dseed * coefficient + seed * dcoefficient.
#[allow(clippy::question_mark)]
fn product(a: Pair, b: Pair) -> Option<Pair> {
    let j = take!(exact_mul_jet(a.0, b.0, a.1, b.1));
    Some((j.value, j.tangent))
}

#[allow(clippy::question_mark)]
fn sum(a: Pair, b: Pair) -> Option<Pair> {
    let j = take!(exact_add_jet(a.0, b.0, a.1, b.1));
    Some((j.value, j.tangent))
}

#[allow(clippy::question_mark)]
fn accumulate(mut adj: Vec<Pair>, edge: Edge, seed: Pair) -> Option<Vec<Pair>> {
    let contribution = take!(product(seed, edge.coefficient));
    // Target is chronological by construction. Recheck for a total local
    // contract, rather than asking future proofs to assume the index is valid.
    if edge.target >= adj.len() {
        return None;
    }
    adj[edge.target] = take!(sum(adj[edge.target], contribution));
    Some(adj)
}

#[allow(clippy::question_mark)]
fn reverse_node(mut adj: Vec<Pair>, edges: Edges, seed: Pair) -> Option<Vec<Pair>> {
    adj = take!(accumulate(adj, edges.first, seed));
    if let Some(edge) = edges.second {
        adj = take!(accumulate(adj, edge, seed));
    }
    if let Some(edge) = edges.third {
        adj = take!(accumulate(adj, edge, seed));
    }
    Some(adj)
}

// Keep each loop in a separate function to avoid nonlocal loop exits in
// the pinned native extraction toolchain.
#[allow(clippy::question_mark)]
fn input_trace(inputs: &[ActiveWord]) -> Option<Vec<Pair>> {
    let mut trace = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        let input = inputs[i];
        trace.push(take!(sum((input.value, input.direction), (0, 0))));
        i += 1;
    }
    Some(trace)
}

#[allow(clippy::question_mark)]
fn forward_nodes(mut trace: Vec<Pair>, code: &[Instruction]) -> Option<(Vec<Pair>, Vec<Edges>)> {
    let mut pullbacks = Vec::new();
    let mut j = 0;
    while j < code.len() {
        let local = take!(local(&trace, code[j]));
        trace.push(local.pair);
        pullbacks.push(local.edges);
        j += 1;
    }
    Some((trace, pullbacks))
}

fn initial_adj(total: usize) -> Vec<Pair> {
    let mut adj = Vec::new();
    let mut k = 0;
    while k < total {
        adj.push((0, 0));
        k += 1;
    }
    if total > 0 {
        adj[total - 1] = (0x3ff0_0000_0000_0000, 0);
    }
    adj
}

#[allow(clippy::question_mark)]
fn reverse(inputs: usize, pullbacks: &[Edges], mut adj: Vec<Pair>) -> Option<Vec<Pair>> {
    if inputs > adj.len() || pullbacks.len() != adj.len() - inputs {
        return None;
    }
    let mut k = pullbacks.len();
    while k > 0 {
        k -= 1;
        let seed = adj[inputs + k];
        adj = take!(reverse_node(adj, pullbacks[k], seed));
    }
    Some(adj)
}

/// Atomic forward (value, JVP) trace and reverse (gradient, HVP) trace.
/// All inputs are active. Local jets include the derivatives even for forward
/// execution, so admission is deliberately conservative. Reciprocal and
/// division reject zero denominators; sqrt requires a strictly positive exact
/// square root. FMA requires the product and addition separately exact.
///
/// This extension is experimental: local arithmetic kernels are reused from
/// scoped verified paths, but this dispatcher/traversal is not yet a locked
/// native refinement. The original verified SSA entry point is unchanged.
/// Allocation failure remains outside the numerical policy.
#[allow(clippy::question_mark)]
pub fn exact_ssa_extended_ad(inputs: &[ActiveWord], code: &[Instruction]) -> Option<SsaResult> {
    if inputs.len() > MAX_NODES || code.len() > MAX_NODES {
        return None;
    }
    let total = inputs.len() + code.len();
    if total == 0 || total > MAX_NODES {
        return None;
    }
    let trace = take!(input_trace(inputs));
    let (trace, pullbacks) = take!(forward_nodes(trace, code));
    let adj = take!(reverse(inputs.len(), &pullbacks, initial_adj(total)));
    Some((trace, adj))
}
