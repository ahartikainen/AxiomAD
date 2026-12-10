//! Experimental native scalar lowering of portable V2. No dependencies or JIT.
//! Exact-real Lean contracts do not establish correctness of these f64 operations.
use std::collections::HashMap;

mod native_guards;
mod checked_scalar;
mod v4_arithmetic;
// Explicit Option matches in the extracted core avoid unsupported Try lowering.
#[allow(clippy::question_mark)]
pub mod v4_negation_graph;
pub mod exact_negation;
pub mod exact_arithmetic;
#[allow(clippy::question_mark)]
pub mod exact_sum;
pub mod exact_dot;
pub mod exact_matvec;
pub mod exact_matvec_pullback;
pub mod exact_matvec_all;
pub mod exact_matvec_graph;
pub mod exact_matvec_dynamic;
pub mod exact_matvec_active_all;
pub mod exact_ssa;
pub mod exact_ssa_extended;
pub mod exact_matvec_ssa;
pub mod exact_matvec_ssa_extended;
pub mod rounded_ssa;
pub mod exact_extended_arithmetic;
pub mod rounded_arithmetic;
pub mod wide_rounded_arithmetic;
pub use checked_scalar::{checked_scalar, verify_scalar_candidate, CheckedScalarOp, ScalarCertificateError};
pub use native_guards::{verify_arithmetic_trace, verify_bound_arithmetic_trace, ArithmeticTraceRow};
use native_guards::LIMIT;
/// Rust bit reinterpretation is a trusted representation boundary; the
/// sign-word transformation itself is extracted and proved.
#[inline]
pub(crate) fn negate_f64(x: f64) -> f64 {
    f64::from_bits(native_guards::negate_word(x.to_bits()))
}
macro_rules! impl_scalar_arithmetic {
    ($t:ty, $neg:expr) => {
        impl crate::native_guards::ScalarArithmetic for $t {
            #[inline] fn plus(self, b: Self) -> Self { self + b }
            #[inline] fn minus(self, b: Self) -> Self { self - b }
            #[inline] fn times(self, b: Self) -> Self { self * b }
            #[inline] fn quotient(self, b: Self) -> Self { self / b }
            #[inline] fn opposite(self) -> Self { ($neg)(self) }
        }
    };
}
impl_scalar_arithmetic!(f64, negate_f64);
impl_scalar_arithmetic!(f32, |x: f32| -x);
impl native_guards::RootFma for f64 {
    #[inline] fn root(self) -> Self { self.sqrt() }
    #[inline] fn fused(self, b: Self, c: Self) -> Self { self.mul_add(b, c) }
}

const LITERAL_LIMIT: u64 = 9_007_199_254_740_991;
pub type EvalResult<T> = Result<T, String>;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Unary {
    Neg,
    Square,
    Exp,
    Log,
    Inv,
    Softplus,
    Sigmoid,
}

impl Unary {
    fn parse(s: &str) -> EvalResult<Self> {
        match s {
            "neg" => Ok(Self::Neg),
            "square" => Ok(Self::Square),
            "exp" => Ok(Self::Exp),
            "log" => Ok(Self::Log),
            "inv" => Ok(Self::Inv),
            "softplus" => Ok(Self::Softplus),
            "sigmoid" => Ok(Self::Sigmoid),
            _ => Err("unknown unary operation".into()),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
    Const(u64),
    Param(usize),
    Input(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Unary(Unary, usize),
}

fn integer(s: &str, limit: u64) -> EvalResult<u64> {
    if s.is_empty() || s.len() > 16 || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("invalid natural number".into());
    }
    let n: u64 = s.parse().map_err(|_| "integer overflow".to_string())?;
    if n > limit {
        return Err("resource limit".into());
    }
    Ok(n)
}
fn nat(s: &str) -> EvalResult<usize> {
    Ok(integer(s, LIMIT as u64)? as usize)
}
fn finite(v: f64) -> EvalResult<f64> {
    if native_guards::finite_word(v.to_bits()) {
        Ok(v)
    } else {
        Err("nonfinite value".into())
    }
}

#[derive(Default)]
struct Builder {
    nodes: Vec<Node>,
    memo: HashMap<Node, usize>,
}
impl Builder {
    fn emit(&mut self, n: Node) -> EvalResult<usize> {
        if let Some(&j) = self.memo.get(&n) {
            return Ok(j);
        }
        if self.nodes.len() >= LIMIT {
            return Err("scalar node limit".into());
        }
        let i = self.nodes.len();
        self.nodes.push(n);
        self.memo.insert(n, i);
        Ok(i)
    }
    fn constant(&mut self, v: f64) -> EvalResult<usize> {
        self.emit(Node::Const(finite(v)?.to_bits()))
    }
    fn sum(&mut self, v: &[usize]) -> EvalResult<usize> {
        let mut a = self.constant(0.0)?;
        for &j in v {
            a = self.emit(Node::Add(a, j))?;
        }
        Ok(a)
    }
    fn coeff(&mut self, text: &str, data: &[usize], params: &[usize]) -> EvalResult<usize> {
        let mut stack = Vec::new();
        for (i, tok) in text.split(',').enumerate() {
            if i >= 256 {
                return Err("coefficient token limit".into());
            }
            let fields: Vec<_> = tok.split(':').collect();
            let node = match fields.as_slice() {
                ["l", a, b] => {
                    let negative = a.starts_with('-');
                    let u = integer(a.strip_prefix('-').unwrap_or(*a), LITERAL_LIMIT)?;
                    let d = integer(b, LITERAL_LIMIT)?;
                    if d == 0 {
                        return Err("zero denominator".into());
                    }
                    self.constant((if negative { -(u as f64) } else { u as f64 }) / d as f64)?
                }
                ["d", a] => *data.get(nat(a)?).ok_or("invalid data address")?,
                ["p", a] => *params.get(nat(a)?).ok_or("invalid parameter address")?,
                ["+"] | ["*"] => {
                    let b = stack.pop().ok_or("coefficient stack underflow")?;
                    let a = stack.pop().ok_or("coefficient stack underflow")?;
                    self.emit(if tok == "+" {
                        Node::Add(a, b)
                    } else {
                        Node::Mul(a, b)
                    })?
                }
                ["~"] => {
                    let a = stack.pop().ok_or("coefficient stack underflow")?;
                    self.emit(Node::Unary(Unary::Neg, a))?
                }
                _ => return Err("invalid coefficient token".into()),
            };
            stack.push(node);
        }
        if stack.len() != 1 {
            return Err("invalid coefficient stack".into());
        }
        Ok(stack[0])
    }
}

fn reference<'a>(regs: &'a [Vec<usize>], s: &str) -> EvalResult<&'a [usize]> {
    let r = nat(s)?;
    if r >= regs.len() {
        return Err("invalid register reference".into());
    }
    Ok(&regs[regs.len() - 1 - r])
}

/// The prepared graph owns fixed data. Change fixed data by preparing again.
/// This backend deliberately does not enable approximate rank recognition,
/// rounded-zero elimination, or floating-point reassociation.
#[derive(Debug)]
pub struct Prepared {
    nodes: Vec<Node>,
    params: Vec<usize>,
    inputs: Vec<usize>,
    shapes: Vec<usize>,
    outputs: Vec<usize>,
}

impl Prepared {
    pub fn prepare(text: &str, data: &[f64]) -> EvalResult<Self> {
        let lines: Vec<_> = text.split('\n').filter(|s| !s.is_empty()).collect();
        if lines.len() < 3 || lines.len() > 100_002 || lines[0] != "AXIOMAD 2" {
            return Err("unsupported version or malformed header".into());
        }
        let h: Vec<_> = lines[1].split(' ').collect();
        if h.len() < 3 || h[0] != "inputs" {
            return Err("invalid input header".into());
        }
        let d = nat(h[1])?;
        let p = nat(h[2])?;
        let shapes: Vec<usize> = h[3..].iter().map(|s| nat(s)).collect::<EvalResult<_>>()?;
        let input_count = shapes
            .iter()
            .try_fold(0usize, |a, &b| a.checked_add(b))
            .ok_or("input size overflow")?;
        if data.len() != d || input_count > LIMIT - p {
            return Err("input/data limit".into());
        }
        let mut b = Builder::default();
        let params: Vec<_> = (0..p)
            .map(|i| b.emit(Node::Param(i)))
            .collect::<EvalResult<_>>()?;
        let inputs: Vec<_> = (0..input_count)
            .map(|i| b.emit(Node::Input(i)))
            .collect::<EvalResult<_>>()?;
        let fixed: Vec<_> = data
            .iter()
            .map(|&v| b.constant(v))
            .collect::<EvalResult<_>>()?;
        let mut regs = Vec::new();
        let mut k = 0;
        for &n in &shapes {
            regs.push(inputs[k..k + n].to_vec());
            k += n;
        }
        regs.reverse();
        let mut output = None;
        for line in &lines[2..] {
            if output.is_some() {
                return Err("instructions after output".into());
            }
            let ts: Vec<_> = line.split(' ').collect();
            let v = match ts.as_slice() {
                ["output", r] => {
                    output = Some(reference(&regs, r)?.to_vec());
                    continue;
                }
                ["copy", r] => reference(&regs, r)?.to_vec(),
                ["sum", r] => vec![b.sum(reference(&regs, r)?)?],
                ["unary", r, u] => {
                    let u = Unary::parse(u)?;
                    reference(&regs, r)?
                        .iter()
                        .map(|&a| b.emit(Node::Unary(u, a)))
                        .collect::<EvalResult<Vec<_>>>()?
                }
                ["add", r, s] => {
                    let a = reference(&regs, r)?;
                    let c = reference(&regs, s)?;
                    if a.len() != c.len() {
                        return Err("add shape mismatch".into());
                    }
                    a.iter()
                        .zip(c)
                        .map(|(&x, &y)| b.emit(Node::Add(x, y)))
                        .collect::<EvalResult<_>>()?
                }
                ["mat", r, m, n, cs @ ..] => {
                    let src = reference(&regs, r)?;
                    let m = nat(m)?;
                    let n = nat(n)?;
                    let count = m.checked_mul(n).ok_or("matrix size overflow")?;
                    if n != src.len() || count > LIMIT || cs.len() != count {
                        return Err("matrix shape mismatch".into());
                    }
                    let mut rows = Vec::with_capacity(m);
                    for i in 0..m {
                        let mut terms = Vec::with_capacity(n);
                        for (j, &a) in src.iter().enumerate() {
                            let c = b.coeff(cs[i * n + j], &fixed, &params)?;
                            terms.push(b.emit(Node::Mul(c, a))?);
                        }
                        rows.push(b.sum(&terms)?);
                    }
                    rows
                }
                _ => return Err("invalid instruction".into()),
            };
            regs.push(v);
        }
        Ok(Self {
            nodes: b.nodes,
            params,
            inputs,
            shapes,
            outputs: output.ok_or("missing output")?,
        })
    }

    pub fn input_shapes(&self) -> &[usize] {
        &self.shapes
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Forward dual values and reverse dual cotangents. `input_direction` and
    /// `seed_direction` allow a general derivative of the seeded pullback.
    /// All input and cotangent dimensions are checked before evaluation.
    pub fn run(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<Output> {
        if params.len() != self.params.len()
            || inputs.len() != self.inputs.len()
            || direction.len() != params.len()
            || seed.len() != self.outputs.len()
            || input_direction.len() != inputs.len()
            || seed_direction.len() != seed.len()
        {
            return Err("runtime shape mismatch".into());
        }
        let xp = duals(params, direction)?;
        let xv = duals(inputs, input_direction)?;
        let sw = duals(seed, seed_direction)?;
        let mut tape: Vec<Dual> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let v = match *node {
                Node::Const(x) => Dual {
                    v: f64::from_bits(x),
                    d: 0.0,
                },
                Node::Param(i) => xp[i],
                Node::Input(i) => xv[i],
                Node::Add(a, b) => tape[a].add(tape[b]),
                Node::Mul(a, b) => tape[a].mul(tape[b]),
                Node::Unary(u, a) => u.evaluate(tape[a])?.0,
            };
            tape.push(v.checked()?);
        }
        let mut adj = vec![Dual::default(); self.nodes.len()];
        let mut reachable = vec![false; self.nodes.len()];
        for (&r, &w) in self.outputs.iter().zip(&sw) {
            accumulate(&mut adj, &mut reachable, r, w)?;
        }
        for (i, node) in self.nodes.iter().enumerate().rev() {
            if !reachable[i] {
                continue;
            }
            let w = adj[i];
            match *node {
                Node::Add(a, b) => {
                    accumulate(&mut adj, &mut reachable, a, w)?;
                    accumulate(&mut adj, &mut reachable, b, w)?;
                }
                Node::Mul(a, b) => {
                    accumulate(&mut adj, &mut reachable, a, w.mul(tape[b]))?;
                    accumulate(&mut adj, &mut reachable, b, w.mul(tape[a]))?;
                }
                Node::Unary(u, a) => {
                    let (_, slope) = u.evaluate(tape[a])?;
                    accumulate(&mut adj, &mut reachable, a, w.mul(slope))?;
                }
                _ => {}
            }
        }
        Ok(Output {
            value: self.outputs.iter().map(|&i| tape[i].v).collect(),
            jvp: self.outputs.iter().map(|&i| tape[i].d).collect(),
            gradient: self.params.iter().map(|&i| adj[i].v).collect(),
            hvp: self.params.iter().map(|&i| adj[i].d).collect(),
            input_gradient: self.inputs.iter().map(|&i| adj[i].v).collect(),
            input_hvp: self.inputs.iter().map(|&i| adj[i].d).collect(),
        })
    }
}

#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
struct Dual {
    v: f64,
    d: f64,
}
impl Dual {
    fn add(self, b: Self) -> Self {
        let (v, d) = native_guards::jet_add((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
    fn mul(self, b: Self) -> Self {
        let (v, d) = native_guards::jet_mul((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
    fn checked(self) -> EvalResult<Self> {
        finite(self.v)?;
        finite(self.d)?;
        Ok(self)
    }
}
fn duals(a: &[f64], b: &[f64]) -> EvalResult<Vec<Dual>> {
    a.iter()
        .zip(b)
        .map(|(&v, &d)| Dual { v, d }.checked())
        .collect()
}
fn accumulate(adj: &mut [Dual], seen: &mut [bool], i: usize, w: Dual) -> EvalResult<()> {
    adj[i] = adj[i].add(w).checked()?;
    seen[i] = true;
    Ok(())
}
impl Unary {
    fn evaluate(self, x: Dual) -> EvalResult<(Dual, Dual)> {
        let a = x.v;
        let (y, s, c) = match self {
            Self::Neg => (negate_f64(a), -1.0, 0.0),
            Self::Square => native_guards::square_parts(a, 2.0),
            Self::Exp => {
                let y = a.exp();
                (y, y, y)
            }
            Self::Log => {
                if !native_guards::positive_finite_word(a.to_bits()) {
                    return Err("log requires positive argument".into());
                }
                let s = 1.0 / a;
                (a.ln(), s, -s * s)
            }
            Self::Softplus | Self::Sigmoid => {
                // Evaluate both tails without overflowing exp or subtracting a
                // saturated sigmoid from one. No fast-math reassociation.
                let e = (-a.abs()).exp();
                let den = 1.0 + e;
                let (p, q) = if a >= 0.0 {
                    (1.0 / den, e / den)
                } else {
                    (e / den, 1.0 / den)
                };
                let s = p * q;
                if self == Self::Softplus {
                    (a.max(0.0) + e.ln_1p(), p, s)
                } else {
                    (p, s, s * (q - p))
                }
            }
            Self::Inv => {
                if !native_guards::nonzero_finite_word(a.to_bits()) {
                    finite(a)?;
                    return Err("reciprocal of zero".into());
                }
                native_guards::reciprocal_parts(a, 1.0, 2.0)
            }
        };
        Ok((
            Dual { v: y, d: s * x.d }.checked()?,
            Dual { v: s, d: c * x.d }.checked()?,
        ))
    }
}

#[derive(Debug, PartialEq, Default)]
pub struct Output {
    pub value: Vec<f64>,
    pub jvp: Vec<f64>,
    pub gradient: Vec<f64>,
    pub hvp: Vec<f64>,
    pub input_gradient: Vec<f64>,
    pub input_hvp: Vec<f64>,
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lean_fixture() {
        let p = Prepared::prepare(include_str!("../../fixtures/mixed.axd"), &[1.0]).unwrap();
        let r = p
            .run(
                &[2.0, 3.0],
                &[1.0, 2.0],
                &[1.0, 1.0],
                &[1.0],
                &[0.0, 0.0],
                &[0.0],
            )
            .unwrap();
        assert_eq!(r.value, vec![130.0]);
        assert_eq!(r.jvp, vec![72.0]);
        assert_eq!(r.gradient, vec![16.0, 56.0]);
        assert_eq!(r.hvp, vec![4.0, 16.0]);
        assert_eq!(r.input_gradient, vec![60.0, 100.0]);
        assert_eq!(r.input_hvp, vec![32.0, 56.0]);
    }
    #[test]
    fn guards_and_shapes() {
        let bad = [
            "AXIOMAD 1\ninputs 0 0 1\noutput 0",
            "AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 p:0\noutput 0",
            "AXIOMAD 2\ninputs 0 0 1\nmat 0 1 1 l:1:0\noutput 0",
            "AXIOMAD 2\ninputs 0 0 1 2\nadd 0 1\noutput 0",
            "AXIOMAD 2\ninputs 0 0 1\noutput 1",
        ];
        for s in bad {
            assert!(Prepared::prepare(s, &[]).is_err());
        }
        let p = Prepared::prepare("AXIOMAD 2\ninputs 0 0 1\nunary 0 inv\noutput 1", &[]).unwrap();
        assert!(p.run(&[], &[0.0], &[], &[1.0], &[0.0], &[0.0]).is_err());
        assert!(p.run(&[], &[], &[], &[1.0], &[], &[0.0]).is_err());
    }
    #[test]
    fn empty_matrix() {
        let p =
            Prepared::prepare("AXIOMAD 2\ninputs 0 0 0\nmat 0 2 0\nsum 0\noutput 0", &[]).unwrap();
        assert_eq!(
            p.run(&[], &[], &[], &[1.0], &[], &[0.0]).unwrap().value,
            vec![0.0]
        );
    }
}

/// Vector-register runtime preserving mathematical matrix structure.
pub mod structured;

/// Explicit experimental fused likelihood kernels (not yet a portable IR rewrite).
pub mod fused_normal;

// Versioned, dependency-free native binding.
mod ffi;

// Experimental typed scalar SSA executor.
pub mod v4;
pub mod v4_bulk;

pub mod v4_probability;

pub mod v4_special;
