//! Portable V3: shape-checked vector DAG and structured linear operators.
//! Coefficient expressions are shared scalar DAGs; fixed coefficients are staged.
//! This is an independently tested f64 implementation, not verified machine code.
use super::{
    finite, integer, nat, Builder, Dual, EvalResult, Node, Output, Unary, LIMIT, LITERAL_LIMIT,
};
mod recognition;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Policy {
    /// No automatic algebraic rewrites. Explicit factorized instructions retain
    /// their specified evaluation order. Not bitwise equivalence to V2.
    #[default]
    Ordered,
    /// Discover exact structure in prepared coefficients. May reassociate f64
    /// operations, alter rounding, and change overflow behavior. No error bound.
    Reassociate,
}

#[derive(Clone, Copy, Debug)]
enum Coeff {
    Fixed(f64),
    Active(usize),
}
impl Coeff {
    fn value(self, tape: &[Dual]) -> Dual {
        match self {
            Self::Fixed(v) => Dual { v, d: 0.0 },
            Self::Active(i) => tape[i],
        }
    }
    fn node(self, b: &mut Builder) -> EvalResult<usize> {
        match self {
            Self::Fixed(v) => b.constant(v),
            Self::Active(i) => Ok(i),
        }
    }
    fn accumulate(self, adj: &mut [Dual], seen: &mut [bool], v: Dual) -> EvalResult<()> {
        if let Self::Active(i) = self {
            super::accumulate(adj, seen, i, v)?;
        }
        Ok(())
    }
    fn zero(self) -> bool {
        matches!(self, Self::Fixed(v) if v == 0.0)
    }
}

fn coefficient(b: &mut Builder, text: &str, data: &[f64], params: &[usize]) -> EvalResult<Coeff> {
    let mut stack: Vec<Coeff> = Vec::new();
    for (i, tok) in text.split(',').enumerate() {
        if i >= 256 {
            return Err("coefficient token limit".into());
        }
        let fields: Vec<_> = tok.split(':').collect();
        let v = match fields.as_slice() {
            ["l", a, c] => {
                let sign = if a.starts_with('-') { -1.0 } else { 1.0 };
                let n = integer(a.strip_prefix('-').unwrap_or(a), LITERAL_LIMIT)?;
                let d = integer(c, LITERAL_LIMIT)?;
                if d == 0 {
                    return Err("zero denominator".into());
                }
                Coeff::Fixed(sign * n as f64 / d as f64)
            }
            ["d", i] => Coeff::Fixed(*data.get(nat(i)?).ok_or("invalid data address")?),
            ["p", i] => Coeff::Active(*params.get(nat(i)?).ok_or("invalid parameter address")?),
            ["+"] | ["*"] => {
                let y = stack.pop().ok_or("coefficient stack underflow")?;
                let x = stack.pop().ok_or("coefficient stack underflow")?;
                match (x, y) {
                    (Coeff::Fixed(a), Coeff::Fixed(c)) => {
                        Coeff::Fixed(finite(if tok == "+" { a + c } else { a * c })?)
                    }
                    _ => {
                        let a = x.node(b)?;
                        let c = y.node(b)?;
                        Coeff::Active(b.emit(if tok == "+" {
                            Node::Add(a, c)
                        } else {
                            Node::Mul(a, c)
                        })?)
                    }
                }
            }
            ["~"] => match stack.pop().ok_or("coefficient stack underflow")? {
                Coeff::Fixed(v) => Coeff::Fixed(-v),
                Coeff::Active(i) => Coeff::Active(b.emit(Node::Unary(Unary::Neg, i))?),
            },
            _ => return Err("invalid coefficient token".into()),
        };
        stack.push(v);
    }
    if stack.len() != 1 {
        return Err("invalid coefficient stack".into());
    }
    Ok(stack[0])
}

fn size(a: usize, b: usize) -> EvalResult<usize> {
    a.checked_mul(b)
        .filter(|&v| v <= LIMIT)
        .ok_or_else(|| "size limit".into())
}
fn budget(total: &mut usize, n: usize) -> EvalResult<()> {
    *total = total
        .checked_add(n)
        .filter(|&v| v <= LIMIT)
        .ok_or("aggregate resource limit")?;
    Ok(())
}

#[derive(Debug)]
enum Matrix {
    Dense(Vec<Coeff>),
    Diag(Vec<Coeff>),
    Csr {
        offsets: Vec<usize>,
        entries: Vec<(usize, Coeff)>,
    },
}
impl Matrix {
    fn terms(&self) -> usize {
        match self {
            Self::Dense(c) | Self::Diag(c) => c.len(),
            Self::Csr { entries, .. } => entries.len(),
        }
    }
}

/// I_outer ⊗ A ⊗ I_inner, flattened in row-major order. Factorized operators
/// lower to two such actions, retaining the factors rather than a dense matrix.
#[derive(Debug)]
struct Linear {
    m: usize,
    n: usize,
    outer: usize,
    inner: usize,
    matrix: Matrix,
}
impl Linear {
    fn input_size(&self) -> EvalResult<usize> {
        size(size(self.outer, self.n)?, self.inner)
    }
    fn output_size(&self) -> EvalResult<usize> {
        size(size(self.outer, self.m)?, self.inner)
    }
    fn terms(&self) -> EvalResult<usize> {
        self.matrix
            .terms()
            .checked_mul(self.outer)
            .and_then(|v| v.checked_mul(self.inner))
            .ok_or_else(|| "matrix work overflow".into())
    }
    fn for_row(
        &self,
        i: usize,
        mut f: impl FnMut(usize, Coeff) -> EvalResult<()>,
    ) -> EvalResult<()> {
        match &self.matrix {
            Matrix::Dense(c) => {
                for (j, &a) in c[i * self.n..(i + 1) * self.n].iter().enumerate() {
                    f(j, a)?;
                }
            }
            Matrix::Diag(c) => f(i, c[i])?,
            Matrix::Csr { offsets, entries } => {
                for &(j, a) in &entries[offsets[i]..offsets[i + 1]] {
                    f(j, a)?;
                }
            }
        }
        Ok(())
    }
    fn forward(&self, x: &[Dual], c: &[Dual]) -> EvalResult<Vec<Dual>> {
        let mut y = vec![Dual::default(); self.output_size()?];
        for b in 0..self.outer {
            for i in 0..self.m {
                let dest = (b * self.m + i) * self.inner;
                self.for_row(i, |j, a| {
                    let src = (b * self.n + j) * self.inner;
                    let v = a.value(c);
                    for lane in 0..self.inner {
                        y[dest + lane] = y[dest + lane].add(v.mul(x[src + lane]));
                    }
                    Ok(())
                })?;
            }
        }
        for v in &y {
            v.checked()?;
        }
        Ok(y)
    }
    fn reverse(
        &self,
        x: &[Dual],
        w: &[Dual],
        c: &[Dual],
        ca: &mut [Dual],
        cs: &mut [bool],
    ) -> EvalResult<Vec<Dual>> {
        let mut dx = vec![Dual::default(); self.input_size()?];
        for b in 0..self.outer {
            for i in 0..self.m {
                let dest = (b * self.m + i) * self.inner;
                self.for_row(i, |j, a| {
                    let src = (b * self.n + j) * self.inner;
                    let v = a.value(c);
                    for lane in 0..self.inner {
                        let q = w[dest + lane];
                        dx[src + lane] = dx[src + lane].add(q.mul(v));
                        a.accumulate(ca, cs, q.mul(x[src + lane]))?;
                    }
                    Ok(())
                })?;
            }
        }
        for v in &dx {
            v.checked()?;
        }
        Ok(dx)
    }
}

#[derive(Debug)]
enum Instruction {
    Linear(usize, Linear),
    Unary(usize, Unary),
    Add(usize, usize),
    Mul(usize, usize),
    Sum(usize),
}

/// Logical plan metrics (not process memory or measured FLOPs).
#[derive(Debug, Default, Clone, Copy)]
pub struct Stats {
    pub dense: usize,
    pub diagonal: usize,
    pub sparse: usize,
    pub low_rank: usize,
    pub kronecker: usize,
    pub stored_coefficients: usize,
    pub matvec_terms: usize,
    pub vector_slots: usize,
    pub coefficient_nodes: usize,
    pub mixed_splits: usize,
}

struct Lower {
    shapes: Vec<usize>,
    registers: Vec<usize>,
    widths: Vec<usize>,
    ops: Vec<Instruction>,
    stats: Stats,
    coefficients: usize,
    wire_coefficients: usize,
}
impl Lower {
    fn new(shapes: Vec<usize>) -> EvalResult<Self> {
        let mut slots = 0;
        for &n in &shapes {
            budget(&mut slots, n)?;
        }
        let registers = (0..shapes.len()).rev().collect();
        let widths = shapes.clone();
        Ok(Self {
            shapes,
            registers,
            widths,
            ops: Vec::new(),
            stats: Stats {
                vector_slots: slots,
                ..Stats::default()
            },
            coefficients: 0,
            wire_coefficients: 0,
        })
    }
    fn reference(&self, s: &str) -> EvalResult<usize> {
        let r = nat(s)?;
        self.registers
            .len()
            .checked_sub(r + 1)
            .map(|i| self.registers[i])
            .ok_or_else(|| "invalid register reference".into())
    }
    fn emit(&mut self, op: Instruction, width: usize) -> EvalResult<usize> {
        budget(&mut self.stats.vector_slots, width)?;
        if self.ops.len() >= LIMIT {
            return Err("instruction limit".into());
        }
        let r = self.widths.len();
        self.widths.push(width);
        self.ops.push(op);
        Ok(r)
    }
    fn linear(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        outer: usize,
        inner: usize,
        matrix: Matrix,
    ) -> EvalResult<usize> {
        let l = Linear {
            m,
            n,
            outer,
            inner,
            matrix,
        };
        if l.input_size()? != self.widths[src] {
            return Err("matrix input shape mismatch".into());
        }
        let width = l.output_size()?;
        budget(&mut self.coefficients, l.matrix.terms())?;
        // Sizes are bounded individually; bound cumulative work too, including
        // factorized instructions whose dense expansion would be much larger.
        self.stats.matvec_terms = self
            .stats
            .matvec_terms
            .checked_add(l.terms()?)
            .filter(|&v| v <= 100_000_000)
            .ok_or("matrix work limit")?;
        self.stats.stored_coefficients = self.coefficients;
        self.emit(Instruction::Linear(src, l), width)
    }
    fn dense(&mut self, src: usize, m: usize, n: usize, c: Vec<Coeff>) -> EvalResult<usize> {
        self.stats.dense += 1;
        self.linear(src, m, n, 1, 1, Matrix::Dense(c))
    }
    fn diagonal(&mut self, src: usize, n: usize, c: Vec<Coeff>) -> EvalResult<usize> {
        self.stats.diagonal += 1;
        self.linear(src, n, n, 1, 1, Matrix::Diag(c))
    }
    fn sparse(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        offsets: Vec<usize>,
        entries: Vec<(usize, Coeff)>,
    ) -> EvalResult<usize> {
        self.stats.sparse += 1;
        self.linear(src, m, n, 1, 1, Matrix::Csr { offsets, entries })
    }
    fn lowrank(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        k: usize,
        u: Vec<Coeff>,
        v: Vec<Coeff>,
    ) -> EvalResult<usize> {
        self.stats.low_rank += 1;
        let t = self.linear(src, k, n, 1, 1, Matrix::Dense(v))?;
        self.linear(t, m, k, 1, 1, Matrix::Dense(u))
    }
    fn kron(
        &mut self,
        src: usize,
        shape: [usize; 4],
        a: Vec<Coeff>,
        b: Vec<Coeff>,
    ) -> EvalResult<usize> {
        let [ma, na, mb, nb] = shape;
        self.stats.kronecker += 1;
        let t = self.linear(src, mb, nb, na, 1, Matrix::Dense(b))?;
        self.linear(t, ma, na, 1, mb, Matrix::Dense(a))
    }
    fn fits(&self, m: usize, r: recognition::Resources) -> bool {
        self.stats
            .vector_slots
            .checked_add(m)
            .and_then(|v| v.checked_add(r.extra))
            .is_some_and(|v| v <= LIMIT)
            && self
                .coefficients
                .checked_add(r.storage)
                .is_some_and(|v| v <= LIMIT)
            && self
                .stats
                .matvec_terms
                .checked_add(r.work)
                .is_some_and(|v| v <= 100_000_000)
    }
    fn emit_choice(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        c: Vec<Coeff>,
        candidate: recognition::Choice,
    ) -> EvalResult<usize> {
        match candidate {
            recognition::Choice::Dense => self.dense(src, m, n, c),
            recognition::Choice::Diagonal(d) => self.diagonal(src, n, d),
            recognition::Choice::Sparse(o, e) => self.sparse(src, m, n, o, e),
            recognition::Choice::LowRank(k, u, v) => self.lowrank(src, m, n, k, u, v),
            recognition::Choice::Kron(shape, a, b) => self.kron(src, shape, a, b),
        }
    }
    fn matrix(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        c: Vec<Coeff>,
        policy: Policy,
    ) -> EvalResult<usize> {
        if self.widths[src] != n {
            return Err("matrix input shape mismatch".into());
        }
        if policy == Policy::Ordered {
            return self.dense(src, m, n, c);
        }
        let mut candidate = recognition::recognize(m, n, &c);
        if !self.fits(m, recognition::resources(m, n, &candidate)) {
            candidate = recognition::Choice::Dense;
        }
        let original = recognition::resources(m, n, &candidate);
        // Split only by syntactic fixed/active dependence, never by evaluating
        // parameters. Preserve active expressions, even if they happen to be zero.
        if c.iter().any(|a| matches!(a, Coeff::Active(_)))
            && c.iter().any(|a| matches!(a,Coeff::Fixed(v) if *v!=0.0))
        {
            let fixed: Vec<_> = c
                .iter()
                .map(|&a| {
                    if matches!(a, Coeff::Fixed(_)) {
                        a
                    } else {
                        Coeff::Fixed(0.)
                    }
                })
                .collect();
            let active: Vec<_> = c
                .iter()
                .map(|&a| {
                    if matches!(a, Coeff::Active(_)) {
                        a
                    } else {
                        Coeff::Fixed(0.)
                    }
                })
                .collect();
            let f = recognition::recognize(m, n, &fixed);
            let a = recognition::recognize(m, n, &active);
            let rf = recognition::resources(m, n, &f);
            let ra = recognition::resources(m, n, &a);
            let combined = recognition::Resources {
                work: rf.work + ra.work,
                storage: rf.storage + ra.storage,
                extra: rf.extra + ra.extra + 2 * m,
                score: rf.score + ra.score + 3 * m,
            };
            if combined.score < original.score && self.fits(m, combined) {
                let left = self.emit_choice(src, m, n, fixed, f)?;
                let right = self.emit_choice(src, m, n, active, a)?;
                self.stats.mixed_splits += 1;
                return self.emit(Instruction::Add(left, right), m);
            }
        }
        self.emit_choice(src, m, n, c, candidate)
    }
}

/// Prepared vector program. Fixed data and factor recognition are performed once.
/// Caller must prepare again when fixed data changes.
#[derive(Debug)]
pub struct Prepared {
    shapes: Vec<usize>,
    widths: Vec<usize>,
    ops: Vec<Instruction>,
    output: usize,
    nodes: Vec<Node>,
    params: Vec<usize>,
    stats: Stats,
}
impl Prepared {
    pub fn prepare(text: &str, data: &[f64], policy: Policy) -> EvalResult<Self> {
        if text.len() > 64 * 1024 * 1024 {
            return Err("wire byte limit".into());
        }
        let lines: Vec<_> = text
            .split('\n')
            .filter(|s| !s.is_empty())
            .take(100_003)
            .collect();
        if lines.len() < 3
            || lines.len() > 100_002
            || !matches!(lines[0], "AXIOMAD 2" | "AXIOMAD 3")
        {
            return Err("unsupported version or malformed header".into());
        }
        let v3 = lines[0] == "AXIOMAD 3";
        let h: Vec<_> = lines[1].split(' ').take(100_004).collect();
        if h.len() < 3 || h.len() > 100_003 || h[0] != "inputs" {
            return Err("invalid input header".into());
        }
        let d = nat(h[1])?;
        let p = nat(h[2])?;
        if d != data.len() {
            return Err("data shape mismatch".into());
        }
        for &v in data {
            finite(v)?;
        }
        let mut l = Lower::new(h[3..].iter().map(|s| nat(s)).collect::<EvalResult<_>>()?)?;
        let mut b = Builder::default();
        let params = (0..p)
            .map(|i| b.emit(Node::Param(i)))
            .collect::<EvalResult<Vec<_>>>()?;
        let mut output = None;
        for line in &lines[2..] {
            if output.is_some() {
                return Err("instructions after output".into());
            }
            let t: Vec<_> = line.split(' ').take(3 * LIMIT + 7).collect();
            if t.len() > 3 * LIMIT + 6 {
                return Err("instruction token limit".into());
            }
            let r = match t.as_slice() {
                ["output", s] => {
                    output = Some(l.reference(s)?);
                    continue;
                }
                ["copy", s] => l.reference(s)?,
                ["unary", s, u] => {
                    let r = l.reference(s)?;
                    l.emit(Instruction::Unary(r, Unary::parse(u)?), l.widths[r])?
                }
                ["sum", s] => {
                    let r = l.reference(s)?;
                    l.emit(Instruction::Sum(r), 1)?
                }
                [op @ ("add" | "mul"), s, t] if *op == "add" || v3 => {
                    let r = l.reference(s)?;
                    let q = l.reference(t)?;
                    if l.widths[r] != l.widths[q] {
                        return Err("elementwise shape mismatch".into());
                    }
                    l.emit(
                        if *op == "add" {
                            Instruction::Add(r, q)
                        } else {
                            Instruction::Mul(r, q)
                        },
                        l.widths[r],
                    )?
                }
                ["mat", s, m, n, cs @ ..] => {
                    let r = l.reference(s)?;
                    let m = nat(m)?;
                    let n = nat(n)?;
                    if cs.len() != size(m, n)? {
                        return Err("matrix coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, cs.len())?;
                    let c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.matrix(r, m, n, c, policy)?
                }
                ["diag", s, n, cs @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let n = nat(n)?;
                    if cs.len() != n {
                        return Err("diagonal coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, n)?;
                    let c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.diagonal(r, n, c)?
                }
                ["csr", s, m, n, k, ts @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let m = nat(m)?;
                    let n = nat(n)?;
                    let k = nat(k)?;
                    if ts.len() != 3 * k {
                        return Err("sparse coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, k)?;
                    let mut offsets = vec![0; m + 1];
                    let mut entries = Vec::with_capacity(k);
                    let mut prev = None;
                    for chunk in ts.chunks_exact(3) {
                        let i = nat(chunk[0])?;
                        let j = nat(chunk[1])?;
                        if i >= m || j >= n || prev.is_some_and(|p| p >= (i, j)) {
                            return Err("invalid sparse ordering or address".into());
                        }
                        prev = Some((i, j));
                        offsets[i + 1] += 1;
                        entries.push((j, coefficient(&mut b, chunk[2], data, &params)?));
                    }
                    for i in 0..m {
                        offsets[i + 1] += offsets[i];
                    }
                    l.sparse(r, m, n, offsets, entries)?
                }
                ["lowrank", s, m, n, k, cs @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let m = nat(m)?;
                    let n = nat(n)?;
                    let k = nat(k)?;
                    let u = size(m, k)?;
                    let v = size(k, n)?;
                    if cs.len() != u + v {
                        return Err("low-rank coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, cs.len())?;
                    let mut c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<Vec<_>>>()?;
                    let vv = c.split_off(u);
                    l.lowrank(r, m, n, k, c, vv)?
                }
                ["kron", s, ma, na, mb, nb, cs @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let ma = nat(ma)?;
                    let na = nat(na)?;
                    let mb = nat(mb)?;
                    let nb = nat(nb)?;
                    if [ma, na, mb, nb].contains(&0) {
                        return Err("Kronecker factors require positive dimensions".into());
                    }
                    let a = size(ma, na)?;
                    let bb = size(mb, nb)?;
                    if cs.len() != a + bb {
                        return Err("Kronecker coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, cs.len())?;
                    let mut c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<Vec<_>>>()?;
                    let vv = c.split_off(a);
                    l.kron(r, [ma, na, mb, nb], c, vv)?
                }
                _ => return Err("invalid instruction".into()),
            };
            l.registers.push(r);
        }
        l.stats.coefficient_nodes = b.nodes.len();
        Ok(Self {
            shapes: l.shapes,
            widths: l.widths,
            ops: l.ops,
            output: output.ok_or("missing output")?,
            nodes: b.nodes,
            params,
            stats: l.stats,
        })
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    pub fn input_shapes(&self) -> &[usize] {
        &self.shapes
    }
    pub fn output_size(&self) -> usize {
        self.widths[self.output]
    }

    fn forward_tape(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        input_direction: &[f64],
    ) -> EvalResult<(Vec<Dual>, Vec<Vec<Dual>>)> {
        if params.len() != self.params.len()
            || direction.len() != params.len()
            || inputs.len() != self.shapes.iter().sum::<usize>()
            || input_direction.len() != inputs.len()
        {
            return Err("runtime shape mismatch".into());
        }
        let p = super::duals(params, direction)?;
        let v = super::duals(inputs, input_direction)?;
        let mut ct: Vec<Dual> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let d = match *node {
                Node::Const(x) => Dual {
                    v: f64::from_bits(x),
                    d: 0.0,
                },
                Node::Param(i) => p[i],
                Node::Add(a, b) => ct[a].add(ct[b]),
                Node::Mul(a, b) => ct[a].mul(ct[b]),
                Node::Unary(Unary::Neg, a) => Dual {
                    v: -ct[a].v,
                    d: -ct[a].d,
                },
                _ => unreachable!("private polynomial coefficient graph"),
            };
            ct.push(d.checked()?);
        }
        let mut tape: Vec<Vec<Dual>> = Vec::with_capacity(self.widths.len());
        let mut off = 0;
        for &n in &self.shapes {
            tape.push(v[off..off + n].to_vec());
            off += n;
        }
        for op in &self.ops {
            let y = match op {
                Instruction::Linear(a, l) => l.forward(&tape[*a], &ct)?,
                Instruction::Unary(a, u) => tape[*a]
                    .iter()
                    .map(|&x| Ok(u.evaluate(x)?.0))
                    .collect::<EvalResult<_>>()?,
                Instruction::Add(a, b) => tape[*a]
                    .iter()
                    .zip(&tape[*b])
                    .map(|(&x, &y)| x.add(y).checked())
                    .collect::<EvalResult<_>>()?,
                Instruction::Mul(a, b) => tape[*a]
                    .iter()
                    .zip(&tape[*b])
                    .map(|(&x, &y)| x.mul(y).checked())
                    .collect::<EvalResult<_>>()?,
                Instruction::Sum(a) => vec![tape[*a]
                    .iter()
                    .fold(Dual::default(), |s, &x| s.add(x))
                    .checked()?],
            };
            tape.push(y);
        }
        Ok((ct, tape))
    }

    /// Forward-only value and JVP. The checked dual evaluation still executes
    /// every primal instruction, including guards in unused branches.
    pub fn value_and_jvp(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        input_direction: &[f64],
    ) -> EvalResult<(Vec<f64>, Vec<f64>)> {
        let (_, tape) = self.forward_tape(params, inputs, direction, input_direction)?;
        let y = &tape[self.output];
        Ok((
            y.iter().map(|d| d.v).collect(),
            y.iter().map(|d| d.d).collect(),
        ))
    }

    /// Seeded mixed-mode reverse: dual values + dual cotangents. A scalar
    /// output, fixed input, seed=1 and seed_direction=0 give a parameter HVP.
    pub fn run(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<Output> {
        if seed.len() != self.output_size() || seed_direction.len() != seed.len() {
            return Err("runtime shape mismatch".into());
        }
        let w = super::duals(seed, seed_direction)?;
        let (ct, tape) = self.forward_tape(params, inputs, direction, input_direction)?;
        let mut ca = vec![Dual::default(); ct.len()];
        let mut cs = vec![false; ct.len()];
        // Allocate cotangents lazily; drop each consumed vector after its pullback.
        let mut adj: Vec<Option<Vec<Dual>>> = vec![None; tape.len()];
        adj[self.output] = Some(w);
        for (i, op) in self.ops.iter().enumerate().rev() {
            let r = self.shapes.len() + i;
            let Some(w) = adj[r].take() else {
                continue;
            };
            match op {
                Instruction::Linear(a, l) => {
                    let dx = l.reverse(&tape[*a], &w, &ct, &mut ca, &mut cs)?;
                    accumulate_vec(&mut adj[*a], dx)?;
                }
                Instruction::Unary(a, u) => {
                    let dx = tape[*a]
                        .iter()
                        .zip(&w)
                        .map(|(&x, &q)| q.mul(u.evaluate(x)?.1).checked())
                        .collect::<EvalResult<_>>()?;
                    accumulate_vec(&mut adj[*a], dx)?;
                }
                Instruction::Add(a, b) => {
                    accumulate_vec(&mut adj[*a], w.clone())?;
                    accumulate_vec(&mut adj[*b], w)?;
                }
                Instruction::Mul(a, b) => {
                    let da = tape[*b]
                        .iter()
                        .zip(&w)
                        .map(|(&x, &q)| q.mul(x).checked())
                        .collect::<EvalResult<_>>()?;
                    let db = tape[*a]
                        .iter()
                        .zip(&w)
                        .map(|(&x, &q)| q.mul(x).checked())
                        .collect::<EvalResult<_>>()?;
                    accumulate_vec(&mut adj[*a], da)?;
                    accumulate_vec(&mut adj[*b], db)?;
                }
                Instruction::Sum(a) => accumulate_vec(&mut adj[*a], vec![w[0]; self.widths[*a]])?,
            }
        }
        for (i, node) in self.nodes.iter().enumerate().rev() {
            if !cs[i] {
                continue;
            }
            let w = ca[i];
            match *node {
                Node::Add(a, b) => {
                    super::accumulate(&mut ca, &mut cs, a, w)?;
                    super::accumulate(&mut ca, &mut cs, b, w)?;
                }
                Node::Mul(a, b) => {
                    super::accumulate(&mut ca, &mut cs, a, w.mul(ct[b]))?;
                    super::accumulate(&mut ca, &mut cs, b, w.mul(ct[a]))?;
                }
                Node::Unary(Unary::Neg, a) => {
                    super::accumulate(&mut ca, &mut cs, a, Dual { v: -w.v, d: -w.d })?
                }
                _ => {}
            }
        }
        let a = self.params.iter().map(|&i| ca[i]).collect::<Vec<_>>();
        let x = adj
            .into_iter()
            .zip(&self.shapes)
            .flat_map(|(v, &n)| v.unwrap_or_else(|| vec![Dual::default(); n]))
            .collect::<Vec<_>>();
        let y = &tape[self.output];
        Ok(Output {
            value: y.iter().map(|d| d.v).collect(),
            jvp: y.iter().map(|d| d.d).collect(),
            gradient: a.iter().map(|d| d.v).collect(),
            hvp: a.iter().map(|d| d.d).collect(),
            input_gradient: x.iter().map(|d| d.v).collect(),
            input_hvp: x.iter().map(|d| d.d).collect(),
        })
    }
}
fn accumulate_vec(dst: &mut Option<Vec<Dual>>, src: Vec<Dual>) -> EvalResult<()> {
    if let Some(v) = dst {
        for (a, b) in v.iter_mut().zip(src) {
            *a = a.add(b).checked()?;
        }
    } else {
        *dst = Some(src);
    }
    Ok(())
}
