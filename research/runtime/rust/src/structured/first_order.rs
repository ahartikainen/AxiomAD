//! Dedicated parameter-gradient execution. Reuses the checked V3 plan and
//! storage layouts. Inputs are held fixed; no input cotangents or HVPs.
//! Exact-real projection contracts and differential tests are not a machine proof.
use super::{finite, Coeff, EvalResult, Instruction, Node, Prepared, Unary};

#[derive(Default)]
pub struct GradientWorkspace {
    values: Vec<Vec<f64>>,
    slopes: Vec<Vec<f64>>,
    adj: Vec<Vec<f64>>,
    seen: Vec<bool>,
    coeff: Vec<f64>,
    coeff_adj: Vec<f64>,
    coeff_seen: Vec<bool>,
    scratch: Vec<f64>,
    gradient: Vec<f64>,
}

impl Coeff {
    pub(super) fn scalar(self, tape: &[f64]) -> f64 {
        match self {
            Self::Fixed(v) => v,
            Self::Active(i) => tape[i],
        }
    }
    pub(super) fn accum_scalar(self, adj: &mut [f64], seen: &mut [bool], v: f64) -> EvalResult<()> {
        if let Self::Active(i) = self {
            add_coeff(adj, seen, i, v)?;
        }
        Ok(())
    }
}
fn add_coeff(adj: &mut [f64], seen: &mut [bool], i: usize, v: f64) -> EvalResult<()> {
    adj[i] = finite(if seen[i] { adj[i] + v } else { v })?;
    seen[i] = true;
    Ok(())
}
fn accum(dst: &mut Vec<f64>, seen: &mut bool, src: &[f64]) -> EvalResult<()> {
    if *seen {
        for (x, &y) in dst.iter_mut().zip(src) {
            *x = finite(*x + y)?;
        }
    } else {
        dst.clear();
        dst.extend_from_slice(src);
        *seen = true;
    }
    Ok(())
}
fn scalar_unary(u: Unary, a: f64, need_slope: bool) -> EvalResult<(f64, f64)> {
    let (v, s) = match u {
        Unary::Neg => (-a, -1.),
        Unary::Square => (a * a, 2. * a),
        Unary::Exp => {
            let v = a.exp();
            (v, v)
        }
        Unary::Log => {
            if !crate::native_guards::positive_finite_word(a.to_bits()) {
                return Err("log requires positive argument".into());
            }
            (a.ln(), if need_slope { 1. / a } else { 0. })
        }
        Unary::Inv => {
            if !crate::native_guards::nonzero_finite_word(a.to_bits()) {
                finite(a)?;
                return Err("reciprocal of zero".into());
            }
            let v = 1. / a;
            (v, -v * v)
        }
        Unary::Softplus | Unary::Sigmoid => {
            let e = (-a.abs()).exp();
            let den = 1. + e;
            let (p, q) = if a >= 0. {
                (1. / den, e / den)
            } else {
                (e / den, 1. / den)
            };
            if u == Unary::Softplus {
                (a.max(0.) + e.ln_1p(), p)
            } else {
                (p, p * q)
            }
        }
    };
    Ok((finite(v)?, if need_slope { finite(s)? } else { 0. }))
}

/// Static parameter dependence; input registers are held fixed. This is a
/// conservative syntactic analysis, not a floating-point zero test.
pub(super) fn activity(n: usize, ops: &[Instruction]) -> Vec<bool> {
    let mut active = vec![false; n];
    for op in ops {
        let a = match op {
            Instruction::Linear(a, l) => active[*a] || l.has_active(),
            Instruction::Solve(a, t) => active[*a] || t.has_active(),
            Instruction::Unary(a, _)
            | Instruction::Sum(a)
            | Instruction::Gather(a, _)
            | Instruction::Scatter(a, _) => active[*a],
            Instruction::Add(a, b) | Instruction::Mul(a, b) => active[*a] || active[*b],
        };
        active.push(a);
    }
    active
}

impl Prepared {
    /// Value and parameter gradient for scalar outputs. Guard checks for all
    /// primal instructions remain enabled even when a register is inactive.
    /// Its finite domain can be wider than the full HVP domain (no curvature).
    pub fn gradient_with_workspace<'w>(
        &self,
        w: &'w mut GradientWorkspace,
        params: &[f64],
        inputs: &[f64],
    ) -> EvalResult<(f64, &'w [f64])> {
        if self.output_size() != 1
            || params.len() != self.params.len()
            || inputs.len() != self.shapes.iter().sum::<usize>()
        {
            return Err("gradient shape mismatch".into());
        }
        for &v in params.iter().chain(inputs) {
            finite(v)?;
        }
        w.values.resize_with(self.widths.len(), Vec::new);
        w.slopes.resize_with(self.widths.len(), Vec::new);
        w.adj.resize_with(self.widths.len(), Vec::new);
        w.seen.resize(self.widths.len(), false);
        w.seen.fill(false);
        w.coeff.clear();
        w.coeff_adj.resize(self.nodes.len(), 0.);
        w.coeff_adj.fill(0.);
        w.coeff_seen.resize(self.nodes.len(), false);
        w.coeff_seen.fill(false);
        for node in &self.nodes {
            let v = match *node {
                Node::Const(x) => f64::from_bits(x),
                Node::Param(i) => params[i],
                Node::Add(a, b) => w.coeff[a] + w.coeff[b],
                Node::Mul(a, b) => w.coeff[a] * w.coeff[b],
                Node::Unary(Unary::Neg, a) => -w.coeff[a],
                _ => unreachable!("private polynomial coefficient graph"),
            };
            w.coeff.push(finite(v)?);
        }
        let mut off = 0;
        for (x, &n) in w.values.iter_mut().zip(&self.shapes) {
            x.clear();
            x.extend_from_slice(&inputs[off..off + n]);
            off += n;
        }
        for (i, op) in self.ops.iter().enumerate() {
            let r = self.shapes.len() + i;
            let (before, after) = w.values.split_at_mut(r);
            let y = &mut after[0];
            y.resize(self.widths[r], 0.);
            match op {
                Instruction::Linear(a, l) => {
                    y.fill(0.);
                    for b in 0..l.outer {
                        for i in 0..l.m {
                            let dst = (b * l.m + i) * l.inner;
                            l.for_row(i, |j, c| {
                                let src = (b * l.n + j) * l.inner;
                                let v = c.scalar(&w.coeff);
                                for k in 0..l.inner {
                                    y[dst + k] += v * before[*a][src + k];
                                }
                                Ok(())
                            })?;
                        }
                    }
                    for &v in y.iter() {
                        finite(v)?;
                    }
                }
                Instruction::Unary(a, u) => {
                    let s = &mut w.slopes[r];
                    s.clear();
                    for (dst, &v) in y.iter_mut().zip(&before[*a]) {
                        let (v, d) = scalar_unary(*u, v, self.param_active[*a])?;
                        *dst = v;
                        s.push(d);
                    }
                }
                Instruction::Add(a, b) | Instruction::Mul(a, b) => {
                    let add = matches!(op, Instruction::Add(..));
                    for ((dst, &v), &z) in y.iter_mut().zip(&before[*a]).zip(&before[*b]) {
                        *dst = finite(if add { v + z } else { v * z })?;
                    }
                }
                Instruction::Gather(a, ix) => {
                    for (dst, &j) in y.iter_mut().zip(ix) {
                        *dst = before[*a][j];
                    }
                }
                Instruction::Scatter(a, ix) => {
                    y.fill(0.);
                    for (&v, &j) in before[*a].iter().zip(ix) {
                        y[j] = finite(y[j] + v)?;
                    }
                }
                Instruction::Sum(a) => {
                    y[0] = finite(before[*a].iter().fold(0., |s, &x| s + x))?;
                }
                Instruction::Solve(a, t) => t.forward_scalar(&before[*a], &w.coeff, y)?,
            }
        }
        let value = w.values[self.output][0];
        if self.param_active[self.output] {
            w.adj[self.output].clear();
            w.adj[self.output].push(1.);
            w.seen[self.output] = true;
        }
        for (i, op) in self.ops.iter().enumerate().rev() {
            let r = self.shapes.len() + i;
            if !w.seen[r] {
                continue;
            }
            let (before, after) = w.adj.split_at_mut(r);
            let seed = &after[0];
            let buf = &mut w.scratch;
            let x = &w.values;
            match op {
                Instruction::Linear(a, l) => {
                    let active = self.param_active[*a];
                    buf.resize(self.widths[*a], 0.);
                    buf.fill(0.);
                    for b in 0..l.outer {
                        for i in 0..l.m {
                            let dst = (b * l.m + i) * l.inner;
                            l.for_row(i, |j, c| {
                                let src = (b * l.n + j) * l.inner;
                                if active {
                                    let v = c.scalar(&w.coeff);
                                    for k in 0..l.inner {
                                        buf[src + k] += v * seed[dst + k];
                                    }
                                }
                                if let Coeff::Active(_) = c {
                                    for k in 0..l.inner {
                                        c.accum_scalar(
                                            &mut w.coeff_adj,
                                            &mut w.coeff_seen,
                                            seed[dst + k] * x[*a][src + k],
                                        )?;
                                    }
                                }
                                Ok(())
                            })?;
                        }
                    }
                    if active {
                        for &v in buf.iter() {
                            finite(v)?;
                        }
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
                Instruction::Unary(a, _) => {
                    if self.param_active[*a] {
                        buf.clear();
                        for (&v, &s) in w.slopes[r].iter().zip(seed) {
                            buf.push(finite(v * s)?);
                        }
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
                Instruction::Add(a, b) => {
                    for a in [*a, *b] {
                        if self.param_active[a] {
                            accum(&mut before[a], &mut w.seen[a], seed)?;
                        }
                    }
                }
                Instruction::Mul(a, b) => {
                    for (a, b) in [(*a, *b), (*b, *a)] {
                        if self.param_active[a] {
                            buf.clear();
                            for (&v, &s) in x[b].iter().zip(seed) {
                                buf.push(finite(v * s)?);
                            }
                            accum(&mut before[a], &mut w.seen[a], buf)?;
                        }
                    }
                }
                Instruction::Gather(a, ix) => {
                    if self.param_active[*a] {
                        buf.resize(self.widths[*a], 0.);
                        buf.fill(0.);
                        for (&v, &j) in seed.iter().zip(ix) {
                            buf[j] = finite(buf[j] + v)?;
                        }
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
                Instruction::Scatter(a, ix) => {
                    if self.param_active[*a] {
                        buf.clear();
                        buf.extend(ix.iter().map(|&j| seed[j]));
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
                Instruction::Sum(a) => {
                    if self.param_active[*a] {
                        buf.resize(self.widths[*a], 0.);
                        buf.fill(seed[0]);
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
                Instruction::Solve(a, t) => {
                    buf.clear();
                    buf.extend_from_slice(seed);
                    t.reverse_scalar(&x[r], &w.coeff, &mut w.coeff_adj, &mut w.coeff_seen, buf)?;
                    if self.param_active[*a] {
                        accum(&mut before[*a], &mut w.seen[*a], buf)?;
                    }
                }
            }
            w.seen[r] = false;
        }
        for (i, node) in self.nodes.iter().enumerate().rev() {
            if !w.coeff_seen[i] {
                continue;
            }
            let seed = w.coeff_adj[i];
            let mut add = |i: usize, v: f64| -> EvalResult<()> {
                if !matches!(self.nodes[i], Node::Const(_)) {
                    add_coeff(&mut w.coeff_adj, &mut w.coeff_seen, i, v)?;
                }
                Ok(())
            };
            match *node {
                Node::Add(a, b) => {
                    add(a, seed)?;
                    add(b, seed)?;
                }
                Node::Mul(a, b) => {
                    add(a, seed * w.coeff[b])?;
                    add(b, seed * w.coeff[a])?;
                }
                Node::Unary(Unary::Neg, a) => add(a, -seed)?,
                _ => {}
            }
        }
        w.gradient.clear();
        w.gradient
            .extend(self.params.iter().map(|&i| w.coeff_adj[i]));
        Ok((value, &w.gradient))
    }
}
