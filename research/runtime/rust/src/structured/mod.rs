//! Portable V3: shape-checked vector DAG and structured linear operators.
//! Coefficient expressions are shared scalar DAGs; fixed coefficients are staged.
//! This is an independently tested f64 implementation, not verified machine code.
use super::{
    finite, integer, nat, Builder, Dual, EvalResult, Node, Output, Unary, LIMIT, LITERAL_LIMIT,
};
mod adaptive;
mod execution;
mod first_order;
pub use first_order::GradientWorkspace;
mod recognition;
pub use adaptive::{AdaptivePrepared, Backend, Measurement, Sample};
mod scalar_lower;
mod simd;
mod solve;
pub use execution::{CheckpointStats, Workspace};
pub use simd::Kernel;
use solve::Triangle;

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
    super::native_guards::bounded_mul(a, b).ok_or_else(|| "size limit".into())
}
fn budget(total: &mut usize, n: usize) -> EvalResult<()> {
    *total = super::native_guards::bounded_add(*total, n).ok_or("aggregate resource limit")?;
    Ok(())
}

#[derive(Debug)]
enum Matrix {
    Dense(Vec<Coeff>),
    Diag(Vec<Coeff>),
    Runs {
        starts: Vec<usize>,
        offsets: Vec<usize>,
        entries: Vec<Coeff>,
    },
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
            Self::Runs { entries, .. } => entries.len(),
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
    // Contiguous fixed coefficients for the parameter-gradient dense kernel.
    // This is a layout-only optimization, not a change to the reduction order.
    gradient_fixed: Option<Box<[f64]>>,
}
impl Linear {
    fn has_active(&self) -> bool {
        let active = |a: &Coeff| matches!(a, Coeff::Active(_));
        match &self.matrix {
            Matrix::Dense(c) | Matrix::Diag(c) => c.iter().any(active),
            Matrix::Runs { entries, .. } => entries.iter().any(active),
            Matrix::Csr { entries, .. } => entries.iter().any(|(_, a)| active(a)),
        }
    }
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
            Matrix::Runs {
                starts,
                offsets,
                entries,
            } => {
                for (j, &a) in entries[offsets[i]..offsets[i + 1]].iter().enumerate() {
                    f(starts[i] + j, a)?;
                }
            }
            Matrix::Csr { offsets, entries } => {
                for &(j, a) in &entries[offsets[i]..offsets[i + 1]] {
                    f(j, a)?;
                }
            }
        }
        Ok(())
    }
    fn forward_into(
        &self,
        x: &[Dual],
        c: &[Dual],
        y: &mut [Dual],
        kernel: Kernel,
    ) -> EvalResult<()> {
        y.fill(Dual::default());
        for b in 0..self.outer {
            for i in 0..self.m {
                let dest = (b * self.m + i) * self.inner;
                self.for_row(i, |j, a| {
                    let src = (b * self.n + j) * self.inner;
                    simd::axpy(
                        &mut y[dest..dest + self.inner],
                        &x[src..src + self.inner],
                        a.value(c),
                        kernel,
                    );
                    Ok(())
                })?;
            }
        }
        for &v in y.iter() {
            v.checked()?;
        }
        Ok(())
    }
    #[allow(clippy::too_many_arguments)] // Explicit nonaliasing primal, cotangent, and workspace buffers.
    fn reverse_into(
        &self,
        x: &[Dual],
        w: &[Dual],
        c: &[Dual],
        ca: &mut [Dual],
        cs: &mut [bool],
        dx: &mut [Dual],
        kernel: Kernel,
    ) -> EvalResult<()> {
        dx.fill(Dual::default());
        for b in 0..self.outer {
            for i in 0..self.m {
                let dest = (b * self.m + i) * self.inner;
                self.for_row(i, |j, a| {
                    let src = (b * self.n + j) * self.inner;
                    let v = a.value(c);
                    simd::axpy(
                        &mut dx[src..src + self.inner],
                        &w[dest..dest + self.inner],
                        v,
                        kernel,
                    );
                    if let Coeff::Active(_) = a {
                        for lane in 0..self.inner {
                            a.accumulate(ca, cs, w[dest + lane].mul(x[src + lane]))?;
                        }
                    }
                    Ok(())
                })?;
            }
        }
        for &v in dx.iter() {
            v.checked()?;
        }
        Ok(())
    }
}

#[derive(Debug)]
enum Instruction {
    Linear(usize, Linear),
    Unary(usize, Unary),
    Add(usize, usize),
    Mul(usize, usize),
    Sum(usize),
    Gather(usize, Vec<usize>),
    Scatter(usize, Vec<usize>),
    Solve(usize, Triangle),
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
    pub banded: usize,
    pub triangular: usize,
    pub blocks: usize,
    pub batched: usize,
    pub row_runs: usize,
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
        super::native_guards::reverse_index(self.registers.len(), r)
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
        let mut l = Linear {
            m,
            n,
            outer,
            inner,
            matrix,
            gradient_fixed: None,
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
        if outer == 1 && inner == 1 {
            if let Matrix::Dense(entries) = &l.matrix {
                // Bound the extra storage by the existing coefficient budget.
                if entries.iter().all(|c| matches!(c, Coeff::Fixed(_))) {
                    l.gradient_fixed = Some(entries.iter().map(|c| c.scalar(&[])).collect());
                }
            }
        }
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
    fn runs(
        &mut self,
        src: usize,
        m: usize,
        n: usize,
        rows: &[(usize, usize)],
        entries: Vec<Coeff>,
    ) -> EvalResult<usize> {
        let mut offsets = vec![0];
        let mut starts = Vec::with_capacity(m);
        for &(start, width) in rows {
            if start > n || width > n - start {
                return Err("invalid row run".into());
            }
            starts.push(start);
            offsets.push(offsets.last().copied().unwrap() + width);
        }
        if starts.len() != m || offsets.last().copied() != Some(entries.len()) {
            return Err("row run count".into());
        }
        self.stats.row_runs += 1;
        self.linear(
            src,
            m,
            n,
            1,
            1,
            Matrix::Runs {
                starts,
                offsets,
                entries,
            },
        )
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
            recognition::Choice::Runs(rows, entries) => self.runs(src, m, n, &rows, entries),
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
    param_active: Vec<bool>,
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
                ["gather", s, indices @ ..] if v3 => {
                    let r = l.reference(s)?;
                    budget(&mut l.wire_coefficients, indices.len())?;
                    let ix = indices
                        .iter()
                        .map(|v| nat(v))
                        .collect::<EvalResult<Vec<_>>>()?;
                    if ix.iter().any(|&i| i >= l.widths[r]) {
                        return Err("gather index".into());
                    }
                    l.emit(Instruction::Gather(r, ix), indices.len())?
                }
                ["broadcast", s, n] if v3 => {
                    let r = l.reference(s)?;
                    let n = nat(n)?;
                    if l.widths[r] != 1 {
                        return Err("broadcast input width".into());
                    }
                    budget(&mut l.wire_coefficients, n)?;
                    l.emit(Instruction::Gather(r, vec![0; n]), n)?
                }
                ["scatter", s, n, indices @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let n = nat(n)?;
                    if indices.len() != l.widths[r] {
                        return Err("scatter index count".into());
                    }
                    budget(&mut l.wire_coefficients, indices.len())?;
                    let ix = indices
                        .iter()
                        .map(|v| nat(v))
                        .collect::<EvalResult<Vec<_>>>()?;
                    if ix.iter().any(|&i| i >= n) {
                        return Err("scatter index".into());
                    }
                    l.emit(Instruction::Scatter(r, ix), n)?
                }
                ["trisolve", s, n, side, cs @ ..] if v3 => {
                    let r = l.reference(s)?;
                    let n = nat(n)?;
                    if n != l.widths[r] {
                        return Err("solve input width".into());
                    }
                    let count = n
                        .checked_mul(n + 1)
                        .map(|k| k / 2)
                        .ok_or("solve size overflow")?;
                    if count != cs.len() {
                        return Err("solve coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, count)?;
                    budget(&mut l.coefficients, count)?;
                    let lower = match *side {
                        "lower" => true,
                        "upper" => false,
                        _ => return Err("solve side".into()),
                    };
                    let entries = cs
                        .iter()
                        .map(|v| coefficient(&mut b, v, data, &params))
                        .collect::<EvalResult<Vec<_>>>()?;
                    let tri = Triangle::new(n, lower, entries)?;
                    l.stats.matvec_terms = l
                        .stats
                        .matvec_terms
                        .checked_add(count)
                        .filter(|&v| v <= 100_000_000)
                        .ok_or("solve work limit")?;
                    l.emit(Instruction::Solve(r, tri), n)?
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
                ["band", s, m, n, lo, hi, cs @ ..] if v3 => {
                    let (r, m, n, lo, hi) = (l.reference(s)?, nat(m)?, nat(n)?, nat(lo)?, nat(hi)?);
                    let rows = band_rows(m, n, lo, hi);
                    let count = rows
                        .iter()
                        .try_fold(0usize, |a, &(_, w)| a.checked_add(w))
                        .ok_or("band size overflow")?;
                    if cs.len() != count {
                        return Err("band coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, count)?;
                    let c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.stats.banded += 1;
                    l.runs(r, m, n, &rows, c)?
                }
                ["tri", s, n, side, cs @ ..] if v3 => {
                    let (r, n) = (l.reference(s)?, nat(n)?);
                    let (lo, hi) = match *side {
                        "lower" => (n, 0),
                        "upper" => (0, n),
                        _ => return Err("invalid triangular side".into()),
                    };
                    let rows = band_rows(n, n, lo, hi);
                    let count = n.checked_mul(n + 1).ok_or("triangle size overflow")? / 2;
                    if cs.len() != count {
                        return Err("triangle coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, count)?;
                    let c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.stats.triangular += 1;
                    l.runs(r, n, n, &rows, c)?
                }
                ["block", s, k, ts @ ..] if v3 => {
                    let (r, k) = (l.reference(s)?, nat(k)?);
                    if ts.len() < 2 * k {
                        return Err("block dimension count".into());
                    }
                    let (mut m, mut n, mut count) = (0, 0, 0);
                    let mut shapes = Vec::new();
                    for pair in ts[..2 * k].chunks_exact(2) {
                        let (a, c) = (nat(pair[0])?, nat(pair[1])?);
                        if a == 0 || c == 0 {
                            return Err("block dimensions must be positive".into());
                        }
                        shapes.push((a, c, n));
                        budget(&mut m, a)?;
                        budget(&mut n, c)?;
                        budget(&mut count, size(a, c)?)?;
                    }
                    if ts.len() != 2 * k + count {
                        return Err("block coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, count)?;
                    let rows = shapes
                        .into_iter()
                        .flat_map(|(a, c, start)| std::iter::repeat_n((start, c), a))
                        .collect::<Vec<_>>();
                    let c = ts[2 * k..]
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.stats.blocks += 1;
                    l.runs(r, m, n, &rows, c)?
                }
                ["batchmat", s, m, n, outer, inner, cs @ ..] if v3 => {
                    let (r, m, n, o, i) =
                        (l.reference(s)?, nat(m)?, nat(n)?, nat(outer)?, nat(inner)?);
                    if o == 0 || i == 0 {
                        return Err("batch dimensions must be positive".into());
                    }
                    if cs.len() != size(m, n)? {
                        return Err("batch coefficient count".into());
                    }
                    budget(&mut l.wire_coefficients, cs.len())?;
                    let c = cs
                        .iter()
                        .map(|s| coefficient(&mut b, s, data, &params))
                        .collect::<EvalResult<_>>()?;
                    l.stats.batched += 1;
                    l.linear(r, m, n, o, i, Matrix::Dense(c))?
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
        l.stats.stored_coefficients = l.coefficients;
        let param_active = first_order::activity(l.shapes.len(), &l.ops);
        Ok(Self {
            param_active,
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
    pub fn parameter_count(&self) -> usize {
        self.params.len()
    }
    pub fn output_size(&self) -> usize {
        self.widths[self.output]
    }
}

fn band_rows(m: usize, n: usize, lo: usize, hi: usize) -> Vec<(usize, usize)> {
    (0..m)
        .map(|i| {
            let start = i.saturating_sub(lo).min(n);
            let end = (i + hi + 1).min(n);
            (start, end - start)
        })
        .collect()
}
