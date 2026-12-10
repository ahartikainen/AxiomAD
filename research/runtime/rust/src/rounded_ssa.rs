//! Experimental rounded scalar SSA with outward interval tracking.
//! Uses integer nearest-even binary64 kernels; no floating candidate arithmetic.
//! Returns no partial result if a domain, resource or enclosure check fails.
//! Bounds are experimental until the native interval/graph refinement is proved.
#![allow(clippy::question_mark)]
use crate::exact_matvec::ActiveWord;
use crate::exact_ssa::MAX_NODES;
use crate::exact_ssa_extended::Instruction;
use crate::native_guards::{finite_word, negate_word};
use crate::rounded_arithmetic::{rounded_div_words, rounded_mul_words, rounded_sqrt_words};
use crate::wide_rounded_arithmetic::{wide_add_words, wide_fma_words, wide_sub_words};

// Explicit Option matches and loops keep this implementation suitable for
// the pinned native extraction toolchain.
macro_rules! take {
    ($e:expr) => {
        match $e {
            Some(x) => x,
            None => return None,
        }
    };
}

const SIGN: u64 = 1 << 63;
const ONE: u64 = 0x3ff0_0000_0000_0000;
const TWO: u64 = 0x4000_0000_0000_0000;
const HALF: u64 = 0x3fe0_0000_0000_0000;

// Monotonic key for finite binary64 words, with -0 ordered before +0.
fn order_key(w: u64) -> u64 {
    if w & SIGN != 0 {
        !w
    } else {
        w | SIGN
    }
}
fn min_word(a: u64, b: u64) -> u64 {
    if order_key(a) <= order_key(b) {
        a
    } else {
        b
    }
}
fn max_word(a: u64, b: u64) -> u64 {
    if order_key(a) >= order_key(b) {
        a
    } else {
        b
    }
}
fn finite(w: u64) -> Option<u64> {
    if finite_word(w) {
        Some(w)
    } else {
        None
    }
}
fn down(w: u64) -> Option<u64> {
    take!(finite(w));
    if w & !SIGN == 0 {
        Some(SIGN | 1)
    } else if w & SIGN != 0 {
        finite(w + 1)
    } else {
        Some(w - 1)
    }
}
fn up(w: u64) -> Option<u64> {
    take!(finite(w));
    if w & !SIGN == 0 {
        Some(1)
    } else if w & SIGN != 0 {
        Some(w - 1)
    } else {
        finite(w + 1)
    }
}

/// One rounded estimate and an enclosing interval, represented as finite words.
/// Fields are private so only the checked constructors can create this type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundedWord {
    estimate: u64,
    lower: u64,
    upper: u64,
}
impl BoundedWord {
    pub fn estimate(self) -> u64 {
        self.estimate
    }
    pub fn lower(self) -> u64 {
        self.lower
    }
    pub fn upper(self) -> u64 {
        self.upper
    }

    fn point(w: u64) -> Option<Self> {
        take!(finite(w));
        Some(Self {
            estimate: w,
            lower: w,
            upper: w,
        })
    }
    fn bounds(estimate: u64, lo: u64, hi: u64) -> Option<Self> {
        take!(finite(estimate));
        // Both nearest rounding errors are covered by the adjacent words.
        // Also include the rounded nominal estimate (which may lie outside the
        // mathematical enclosure owing to a different intermediate evaluation).
        Some(Self {
            estimate,
            lower: min_word(take!(down(lo)), estimate),
            upper: max_word(take!(up(hi)), estimate),
        })
    }
    fn contains_zero(self) -> bool {
        order_key(self.lower) <= order_key(0) && order_key(self.upper) >= order_key(SIGN)
    }
    fn positive(self) -> bool {
        order_key(self.lower) > order_key(0)
    }
    fn neg(self) -> Self {
        Self {
            estimate: negate_word(self.estimate),
            lower: negate_word(self.upper),
            upper: negate_word(self.lower),
        }
    }
    fn add(self, b: Self) -> Option<Self> {
        Self::bounds(
            take!(wide_add_words(self.estimate, b.estimate)),
            take!(wide_add_words(self.lower, b.lower)),
            take!(wide_add_words(self.upper, b.upper)),
        )
    }
    fn sub(self, b: Self) -> Option<Self> {
        Self::bounds(
            take!(wide_sub_words(self.estimate, b.estimate)),
            take!(wide_sub_words(self.lower, b.upper)),
            take!(wide_sub_words(self.upper, b.lower)),
        )
    }
    fn binary_hull(self, b: Self, divide: bool) -> Option<Self> {
        let estimate = take!(endpoint(self.estimate, b.estimate, divide));
        let ll = take!(endpoint(self.lower, b.lower, divide));
        let lh = take!(endpoint(self.lower, b.upper, divide));
        let hl = take!(endpoint(self.upper, b.lower, divide));
        let hh = take!(endpoint(self.upper, b.upper, divide));
        let lo = min_word(min_word(ll, lh), min_word(hl, hh));
        let hi = max_word(max_word(ll, lh), max_word(hl, hh));
        Self::bounds(estimate, lo, hi)
    }
    fn mul(self, b: Self) -> Option<Self> {
        self.binary_hull(b, false)
    }
    fn div(self, b: Self) -> Option<Self> {
        if b.contains_zero() {
            return None;
        }
        self.binary_hull(b, true)
    }
    fn sqrt(self) -> Option<Self> {
        // Derivative formulas require strict positivity of the real input
        // enclosure, not merely a positive rounded estimate.
        if !self.positive() {
            return None;
        }
        Self::bounds(
            take!(rounded_sqrt_words(self.estimate)),
            take!(rounded_sqrt_words(self.lower)),
            take!(rounded_sqrt_words(self.upper)),
        )
    }
    fn fma(self, b: Self, c: Self) -> Option<Self> {
        let estimate = take!(fma_endpoint(self.estimate, b.estimate, c.estimate));
        let a = take!(fma_endpoint(self.lower, b.lower, c.lower));
        let d = take!(fma_endpoint(self.lower, b.lower, c.upper));
        let e = take!(fma_endpoint(self.lower, b.upper, c.lower));
        let f = take!(fma_endpoint(self.lower, b.upper, c.upper));
        let g = take!(fma_endpoint(self.upper, b.lower, c.lower));
        let h = take!(fma_endpoint(self.upper, b.lower, c.upper));
        let i = take!(fma_endpoint(self.upper, b.upper, c.lower));
        let j = take!(fma_endpoint(self.upper, b.upper, c.upper));
        let lo = min_word(
            min_word(min_word(a, d), min_word(e, f)),
            min_word(min_word(g, h), min_word(i, j)),
        );
        let hi = max_word(
            max_word(max_word(a, d), max_word(e, f)),
            max_word(max_word(g, h), max_word(i, j)),
        );
        Self::bounds(estimate, lo, hi)
    }
}
fn endpoint(a: u64, b: u64, divide: bool) -> Option<u64> {
    let w = take!(if divide {
        rounded_div_words(a, b)
    } else {
        rounded_mul_words(a, b)
    });
    finite(w)
}
fn fma_endpoint(a: u64, b: u64, c: u64) -> Option<u64> {
    finite(take!(wide_fma_words(a, b, c)))
}

/// Value and directional derivative, each with a finite outward enclosure.
pub type BoundedPair = (BoundedWord, BoundedWord);
/// All chronological value/JVP pairs, then all adjoint/directional adjoint pairs.
pub type RoundedResult = (Vec<BoundedPair>, Vec<BoundedPair>);
fn constant(w: u64) -> BoundedWord {
    // Only the three fixed finite encodings and zero are passed here.
    BoundedWord {
        estimate: w,
        lower: w,
        upper: w,
    }
}
fn pair_add(a: BoundedPair, b: BoundedPair) -> Option<BoundedPair> {
    Some((take!(a.0.add(b.0)), take!(a.1.add(b.1))))
}
fn pair_mul(a: BoundedPair, b: BoundedPair) -> Option<BoundedPair> {
    let v = take!(a.0.mul(b.0));
    let da = take!(a.1.mul(b.0));
    let db = take!(a.0.mul(b.1));
    Some((v, take!(da.add(db))))
}
#[derive(Clone, Copy)]
struct Edge {
    target: usize,
    coefficient: BoundedPair,
}
#[derive(Clone, Copy)]
struct Edges {
    first: Edge,
    second: Option<Edge>,
    third: Option<Edge>,
}
#[derive(Clone, Copy)]
struct Local {
    pair: BoundedPair,
    edges: Edges,
}
fn unary(i: usize, p: BoundedPair, g: BoundedPair) -> Option<Local> {
    Some(Local {
        pair: p,
        edges: Edges {
            first: Edge {
                target: i,
                coefficient: g,
            },
            second: None,
            third: None,
        },
    })
}
fn binary(l: usize, r: usize, p: BoundedPair, g: BoundedPair, h: BoundedPair) -> Option<Local> {
    Some(Local {
        pair: p,
        edges: Edges {
            first: Edge {
                target: l,
                coefficient: g,
            },
            second: Some(Edge {
                target: r,
                coefficient: h,
            }),
            third: None,
        },
    })
}
fn get(trace: &[BoundedPair], i: usize) -> Option<BoundedPair> {
    if i < trace.len() {
        Some(trace[i])
    } else {
        None
    }
}
fn local(trace: &[BoundedPair], n: Instruction) -> Option<Local> {
    use Instruction::*;
    let one = constant(ONE);
    let two = constant(TWO);
    let half = constant(HALF);
    let zero = constant(0);
    match n {
        Neg(i) => {
            let (a, da) = take!(get(trace, i));
            unary(i, (a.neg(), da.neg()), (one.neg(), zero))
        }
        Square(i) => {
            let (a, da) = take!(get(trace, i));
            let g = take!(two.mul(a));
            unary(
                i,
                (take!(a.mul(a)), take!(g.mul(da))),
                (g, take!(two.mul(da))),
            )
        }
        Reciprocal(i) => {
            let (a, da) = take!(get(trace, i));
            let q = take!(one.div(a));
            let g = take!(q.mul(q)).neg();
            let q2 = take!(two.mul(q));
            let q3 = take!(q2.mul(q));
            let q4 = take!(q3.mul(q));
            let dg = take!(q4.mul(da));
            unary(i, (q, take!(g.mul(da))), (g, dg))
        }
        Sqrt(i) => {
            let (a, da) = take!(get(trace, i));
            let q = take!(a.sqrt());
            let g = take!(half.div(q));
            let dq = take!(g.mul(da));
            let dg = take!(take!(g.mul(dq)).div(q)).neg();
            unary(i, (q, dq), (g, dg))
        }
        Add(l, r) | Sub(l, r) | Mul(l, r) | Div(l, r) => {
            let a = take!(get(trace, l));
            let b = take!(get(trace, r));
            match n {
                Add(_, _) => binary(l, r, take!(pair_add(a, b)), (one, zero), (one, zero)),
                Sub(_, _) => binary(
                    l,
                    r,
                    (take!(a.0.sub(b.0)), take!(a.1.sub(b.1))),
                    (one, zero),
                    (one.neg(), zero),
                ),
                Mul(_, _) => binary(l, r, take!(pair_mul(a, b)), b, a),
                Div(_, _) => {
                    let q = take!(a.0.div(b.0));
                    let ga = take!(one.div(b.0));
                    let gb = take!(q.mul(ga)).neg();
                    let dq = take!(take!(ga.mul(a.1)).add(take!(gb.mul(b.1))));
                    let dga = take!(take!(ga.mul(ga)).mul(b.1)).neg();
                    let dgb = take!(take!(dq.mul(ga)).add(take!(q.mul(dga)))).neg();
                    binary(l, r, (q, dq), (ga, dga), (gb, dgb))
                }
                _ => None,
            }
        }
        Fma(l, r, t) => {
            let a = take!(get(trace, l));
            let b = take!(get(trace, r));
            let c = take!(get(trace, t));
            let v = take!(a.0.fma(b.0, c.0));
            let d = take!(take!(take!(a.1.mul(b.0)).add(take!(a.0.mul(b.1)))).add(c.1));
            Some(Local {
                pair: (v, d),
                edges: Edges {
                    first: Edge {
                        target: l,
                        coefficient: b,
                    },
                    second: Some(Edge {
                        target: r,
                        coefficient: a,
                    }),
                    third: Some(Edge {
                        target: t,
                        coefficient: (one, zero),
                    }),
                },
            })
        }
    }
}
fn input_trace(inputs: &[ActiveWord]) -> Option<Vec<BoundedPair>> {
    let mut trace = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        let input = inputs[i];
        trace.push((
            take!(BoundedWord::point(input.value)),
            take!(BoundedWord::point(input.direction)),
        ));
        i += 1;
    }
    Some(trace)
}
fn forward_nodes(
    mut trace: Vec<BoundedPair>,
    code: &[Instruction],
) -> Option<(Vec<BoundedPair>, Vec<Edges>)> {
    let mut edges = Vec::new();
    let mut i = 0;
    while i < code.len() {
        let n = take!(local(&trace, code[i]));
        trace.push(n.pair);
        edges.push(n.edges);
        i += 1;
    }
    Some((trace, edges))
}
fn forward(inputs: &[ActiveWord], code: &[Instruction]) -> Option<(Vec<BoundedPair>, Vec<Edges>)> {
    if inputs.len() > MAX_NODES || code.len() > MAX_NODES {
        return None;
    }
    let total = inputs.len() + code.len();
    if total == 0 || total > MAX_NODES {
        return None;
    }
    forward_nodes(take!(input_trace(inputs)), code)
}
/// Experimental rounded forward mode. Local derivative coefficients and their
/// enclosures must also be admitted; this is intentionally conservative.
pub fn rounded_ssa_forward(
    inputs: &[ActiveWord],
    code: &[Instruction],
) -> Option<Vec<BoundedPair>> {
    Some(take!(forward(inputs, code)).0)
}
fn initial_adj(total: usize) -> Vec<BoundedPair> {
    let z = constant(0);
    let mut a = Vec::new();
    let mut i = 0;
    while i < total {
        a.push((z, z));
        i += 1;
    }
    if total > 0 {
        a[total - 1] = (constant(ONE), z);
    }
    a
}
fn accumulate(
    mut adj: Vec<BoundedPair>,
    edge: Edge,
    seed: BoundedPair,
) -> Option<Vec<BoundedPair>> {
    if edge.target >= adj.len() {
        return None;
    }
    let contribution = take!(pair_mul(seed, edge.coefficient));
    adj[edge.target] = take!(pair_add(adj[edge.target], contribution));
    Some(adj)
}
fn reverse_node(
    mut adj: Vec<BoundedPair>,
    edges: Edges,
    seed: BoundedPair,
) -> Option<Vec<BoundedPair>> {
    adj = take!(accumulate(adj, edges.first, seed));
    if let Some(e) = edges.second {
        adj = take!(accumulate(adj, e, seed));
    }
    if let Some(e) = edges.third {
        adj = take!(accumulate(adj, e, seed));
    }
    Some(adj)
}
fn reverse(inputs: usize, edges: &[Edges], mut adj: Vec<BoundedPair>) -> Option<Vec<BoundedPair>> {
    if inputs > adj.len() || edges.len() != adj.len() - inputs {
        return None;
    }
    let mut k = edges.len();
    while k > 0 {
        k -= 1;
        let seed = adj[inputs + k];
        adj = take!(reverse_node(adj, edges[k], seed));
    }
    Some(adj)
}
/// Experimental rounded reverse mode and HVP. All edge occurrences are visited
/// in order, even when they refer to the same target. Rejects any nonfinite or
/// unbounded intermediate interval, and any interval crossing a domain boundary.
pub fn rounded_ssa_ad(inputs: &[ActiveWord], code: &[Instruction]) -> Option<RoundedResult> {
    let (trace, edges) = take!(forward(inputs, code));
    let adj = take!(reverse(inputs.len(), &edges, initial_adj(trace.len())));
    Some((trace, adj))
}
