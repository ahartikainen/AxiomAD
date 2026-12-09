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

impl GradientWorkspace {
    /// Reserved element-buffer bytes for diagnostics. Excludes Vec headers,
    /// plan metadata, allocator overhead and any other process memory.
    pub fn allocated_buffer_bytes(&self) -> usize {
        let floats = self
            .values
            .iter()
            .chain(&self.slopes)
            .chain(&self.adj)
            .map(Vec::capacity)
            .sum::<usize>()
            + self.coeff.capacity()
            + self.coeff_adj.capacity()
            + self.scratch.capacity()
            + self.gradient.capacity();
        floats * std::mem::size_of::<f64>()
            + (self.seen.capacity() + self.coeff_seen.capacity()) * std::mem::size_of::<bool>()
    }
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
// Check a batch after independent lane arithmetic. No reduction is
// reassociated; failed calls cannot publish a partially written gradient.
fn finite_slice(xs: &[f64]) -> EvalResult<()> {
    let bad = xs.iter().fold(false, |bad, x| {
        bad | !crate::native_guards::finite_word(x.to_bits())
    });
    if bad {
        Err("nonfinite value".into())
    } else {
        Ok(())
    }
}

fn accum_product(dst: &mut Vec<f64>, seen: &mut bool, lhs: &[f64], rhs: &[f64]) -> EvalResult<()> {
    debug_assert_eq!(lhs.len(), rhs.len());
    if *seen {
        // Both existing cotangent and prior inputs are finite. A nonfinite
        // product cannot become finite by adding a finite cotangent.
        for ((d, &a), &b) in dst.iter_mut().zip(lhs).zip(rhs) {
            *d += a * b;
        }
    } else {
        dst.resize(lhs.len(), 0.);
        for ((d, &a), &b) in dst.iter_mut().zip(lhs).zip(rhs) {
            *d = a * b;
        }
        *seen = true;
    }
    finite_slice(dst)
}

fn accum(dst: &mut Vec<f64>, seen: &mut bool, src: &[f64]) -> EvalResult<()> {
    if *seen {
        for (x, &y) in dst.iter_mut().zip(src) {
            *x += y;
        }
        finite_slice(dst)?;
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
            (v, if need_slope { -v * v } else { 0. })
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
                (p, if need_slope { p * q } else { 0. })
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
    /// Shared primal evaluator. With slopes disabled it neither initializes
    /// adjoints nor evaluates local derivatives, even for active parameters.
    fn forward_scalar_values(
        &self,
        w: &mut GradientWorkspace,
        params: &[f64],
        inputs: &[f64],
        need_slopes: bool,
    ) -> EvalResult<()> {
        if params.len() != self.params.len()
            || inputs.len() != self.shapes.iter().sum::<usize>()
        {
            return Err("primal shape mismatch".into());
        }
        for &v in params.iter().chain(inputs) {
            finite(v)?;
        }
        w.values.resize_with(self.widths.len(), Vec::new);
        w.slopes.resize_with(self.widths.len(), Vec::new);
        if need_slopes {
            w.adj.resize_with(self.widths.len(), Vec::new);
            w.seen.resize(self.widths.len(), false);
            w.seen.fill(false);
            w.coeff_adj.resize(self.nodes.len(), 0.);
            w.coeff_adj.fill(0.);
            w.coeff_seen.resize(self.nodes.len(), false);
            w.coeff_seen.fill(false);
        }
        w.coeff.clear();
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
                    let input = &before[*a];
                    if let Some(c) = &l.gradient_fixed {
                        if l.n == 1 {
                            for (dst, &v) in y.iter_mut().zip(c.iter()) {
                                // Retain the original initial +0 (signed zeros).
                                *dst = 0. + v * input[0];
                            }
                        } else if l.n == 0 {
                            y.fill(0.);
                        } else {
                            for (dst, row) in y.iter_mut().zip(c.chunks_exact(l.n)) {
                                *dst = row.iter().zip(input).fold(0., |s, (&v, &x)| s + v * x);
                            }
                        }
                    } else {
                        y.fill(0.);
                        for b in 0..l.outer {
                            for i in 0..l.m {
                                let dst = (b * l.m + i) * l.inner;
                                l.for_row(i, |j, c| {
                                    let src = (b * l.n + j) * l.inner;
                                    let v = c.scalar(&w.coeff);
                                    for (d, &x) in y[dst..dst + l.inner]
                                        .iter_mut()
                                        .zip(&input[src..src + l.inner])
                                    {
                                        *d += v * x;
                                    }
                                    Ok(())
                                })?;
                            }
                        }
                    }
                    finite_slice(y)?;
                }
                Instruction::Unary(a, u) => {
                    let s = &mut w.slopes[r];
                    let input = &before[*a];
                    let active = need_slopes && self.param_active[*a];
                    s.clear();
                    match u {
                        Unary::Neg => {
                            for (dst, &v) in y.iter_mut().zip(input) {
                                *dst = -v;
                            }
                            if active {
                                s.resize(input.len(), -1.);
                            }
                        }
                        Unary::Square => {
                            for (dst, &v) in y.iter_mut().zip(input) {
                                *dst = v * v;
                            }
                            finite_slice(y)?;
                            if active {
                                s.extend(input.iter().map(|v| 2. * v));
                                finite_slice(s)?;
                            }
                        }
                        _ => {
                            for (dst, &v) in y.iter_mut().zip(input) {
                                let (v, d) = scalar_unary(*u, v, active)?;
                                *dst = v;
                                if active {
                                    s.push(d);
                                }
                            }
                        }
                    }
                }
                Instruction::Add(a, b) => {
                    for ((dst, &v), &z) in y.iter_mut().zip(&before[*a]).zip(&before[*b]) {
                        *dst = v + z;
                    }
                    finite_slice(y)?;
                }
                Instruction::Mul(a, b) => {
                    for ((dst, &v), &z) in y.iter_mut().zip(&before[*a]).zip(&before[*b]) {
                        *dst = v * z;
                    }
                    finite_slice(y)?;
                }
                Instruction::Gather(a, ix) => {
                    if before[*a].len() == 1 {
                        // Every validated index must be zero.
                        y.fill(before[*a][0]);
                    } else {
                        for (dst, &j) in y.iter_mut().zip(ix) {
                            *dst = before[*a][j];
                        }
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
        Ok(())
    }

    /// Primal-only evaluation of scalar or vector outputs using reusable
    /// scalar buffers. All instructions, including dead branches, are checked.
    pub fn value_with_workspace<'w>(
        &self,
        w: &'w mut GradientWorkspace,
        params: &[f64],
        inputs: &[f64],
    ) -> EvalResult<&'w [f64]> {
        self.forward_scalar_values(w, params, inputs, false)?;
        Ok(&w.values[self.output])
    }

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
        self.forward_scalar_values(w, params, inputs, true)?;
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
                    if let Some(c) = &l.gradient_fixed {
                        if active {
                            buf.resize(l.n, 0.);
                            buf.fill(0.);
                            if l.n == 1 {
                                buf[0] = c.iter().zip(seed).fold(0., |s, (&v, &g)| s + v * g);
                            } else if l.n != 0 {
                                for (row, &g) in c.chunks_exact(l.n).zip(seed) {
                                    for (d, &v) in buf.iter_mut().zip(row) {
                                        *d += v * g;
                                    }
                                }
                            }
                            finite_slice(buf)?;
                            accum(&mut before[*a], &mut w.seen[*a], buf)?;
                        }
                    } else {
                        if active {
                            buf.resize(self.widths[*a], 0.);
                            buf.fill(0.);
                        }
                        for b in 0..l.outer {
                            for i in 0..l.m {
                                let dst = (b * l.m + i) * l.inner;
                                l.for_row(i, |j, c| {
                                    let src = (b * l.n + j) * l.inner;
                                    if active {
                                        let v = c.scalar(&w.coeff);
                                        for (d, &g) in buf[src..src + l.inner]
                                            .iter_mut()
                                            .zip(&seed[dst..dst + l.inner])
                                        {
                                            *d += v * g;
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
                            finite_slice(buf)?;
                            accum(&mut before[*a], &mut w.seen[*a], buf)?;
                        }
                    }
                }
                Instruction::Unary(a, _) => {
                    if self.param_active[*a] {
                        accum_product(&mut before[*a], &mut w.seen[*a], &w.slopes[r], seed)?;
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
                            accum_product(&mut before[a], &mut w.seen[a], &x[b], seed)?;
                        }
                    }
                }
                Instruction::Gather(a, ix) => {
                    if self.param_active[*a] {
                        buf.resize(self.widths[*a], 0.);
                        buf.fill(0.);
                        if buf.len() == 1 {
                            buf[0] = finite(seed.iter().fold(0., |s, &v| s + v))?;
                        } else {
                            for (&v, &j) in seed.iter().zip(ix) {
                                buf[j] = finite(buf[j] + v)?;
                            }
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

#[cfg(test)]
mod lane_tests {
    use super::*;

    #[test]
    fn batched_guards_and_ordered_cotangent_products() {
        let values = [
            0.,
            -0.,
            1.,
            -1.,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
            f64::MAX,
            -f64::MAX,
        ];
        for &a in &values {
            for &b in &values {
                for &initial in &values {
                    for seen_initial in [false, true] {
                        let expected = finite(a * b)
                            .and_then(|v| finite(if seen_initial { initial + v } else { v }));
                        let mut dst = vec![initial];
                        let mut seen = seen_initial;
                        let got = accum_product(&mut dst, &mut seen, &[a], &[b]);
                        match expected {
                            Ok(want) => {
                                got.unwrap();
                                assert!(seen);
                                assert_eq!(dst[0].to_bits(), want.to_bits());
                            }
                            Err(_) => assert!(got.is_err()),
                        }
                    }
                }
            }
        }
        assert!(finite_slice(&values).is_ok());
        for v in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
            assert!(finite_slice(&[0., v, -0.]).is_err());
        }
        assert!(finite_slice(&[]).is_ok());
    }

    #[test]
    fn failed_vector_gradient_does_not_poison_workspace() {
        let wire = "AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\nbroadcast 0 4\nunary 0 square\nadd 0 0\nsum 0\noutput 0";
        let p = Prepared::prepare(wire, &[], super::super::Policy::Ordered).unwrap();
        let mut w = GradientWorkspace::default();
        assert!(p
            .gradient_with_workspace(&mut w, &[f64::MAX], &[1.])
            .is_err());
        let (v, g) = p.gradient_with_workspace(&mut w, &[2.], &[1.]).unwrap();
        assert_eq!((v, g), (32., &[32.][..]));
        assert!(p
            .gradient_with_workspace(&mut w, &[f64::NAN], &[1.])
            .is_err());
        let (v, g) = p.gradient_with_workspace(&mut w, &[-2.], &[1.]).unwrap();
        assert_eq!((v, g), (32., &[-32.][..]));
    }
}
