//! Shared evaluator for full reusable workspaces and guard-preserving block replay.
use super::{finite, Dual, EvalResult, Instruction, Kernel, Node, Output, Prepared, Unary, LIMIT};
use std::collections::BTreeSet;

/// Reusable buffers for full-tape execution. A workspace is owned by one caller;
/// it may be reused with another plan, and is reset even after an evaluation error.
#[derive(Default)]
pub struct Workspace {
    tape: Vec<Vec<Dual>>,
    adj: Vec<Vec<Dual>>,
    seen: Vec<bool>,
    ct: Vec<Dual>,
    ca: Vec<Dual>,
    cs: Vec<bool>,
    scratch: Vec<Dual>,
    output: Output,
}

/// Logical retained primal slots, including checkpoints and live replay tape.
/// Excludes coefficient tape, adjoints, buffer capacity and allocator overhead.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct CheckpointStats {
    pub peak_primal_slots: usize,
    pub checkpoint_slots: usize,
    pub replayed_instructions: usize,
}

impl Instruction {
    fn reads(&self) -> [Option<usize>; 2] {
        match *self {
            Self::Linear(a, _)
            | Self::Unary(a, _)
            | Self::Sum(a)
            | Self::Gather(a, _)
            | Self::Scatter(a, _)
            | Self::Solve(a, _) => [Some(a), None],
            Self::Add(a, b) | Self::Mul(a, b) => [Some(a), Some(b)],
        }
    }
}

fn accum(dst: &mut Vec<Dual>, seen: &mut bool, src: &[Dual]) -> EvalResult<()> {
    if *seen {
        debug_assert_eq!(dst.len(), src.len());
        for (x, &y) in dst.iter_mut().zip(src) {
            *x = x.add(y).checked()?;
        }
    } else {
        dst.clear();
        dst.extend_from_slice(src);
        *seen = true;
    }
    Ok(())
}
fn fill_dual(out: &mut Vec<Dual>, values: &[f64], dirs: &[f64]) -> EvalResult<()> {
    out.clear();
    for (&v, &d) in values.iter().zip(dirs) {
        out.push(Dual { v, d }.checked()?);
    }
    Ok(())
}
fn extract(out: &mut Vec<f64>, values: &[Dual], derivative: bool) {
    out.clear();
    out.extend(values.iter().map(|d| if derivative { d.d } else { d.v }));
}

impl Workspace {
    fn reset(&mut self, p: &Prepared) {
        self.tape.resize_with(p.widths.len(), Vec::new);
        self.adj.resize_with(p.widths.len(), Vec::new);
        self.seen.resize(p.widths.len(), false);
        self.seen.fill(false);
        self.ct.clear();
        self.ca.resize(p.nodes.len(), Dual::default());
        self.ca.fill(Dual::default());
        self.cs.resize(p.nodes.len(), false);
        self.cs.fill(false);
    }
    fn init(
        &mut self,
        p: &Prepared,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        input_direction: &[f64],
    ) -> EvalResult<()> {
        if params.len() != p.params.len()
            || direction.len() != params.len()
            || inputs.len() != p.shapes.iter().sum::<usize>()
            || input_direction.len() != inputs.len()
        {
            return Err("runtime shape mismatch".into());
        }
        self.reset(p);
        for (&v, &d) in params.iter().zip(direction) {
            finite(v)?;
            finite(d)?;
        }
        for node in &p.nodes {
            let x = match *node {
                Node::Const(x) => Dual {
                    v: f64::from_bits(x),
                    d: 0.,
                },
                Node::Param(i) => Dual {
                    v: params[i],
                    d: direction[i],
                },
                Node::Add(a, b) => self.ct[a].add(self.ct[b]),
                Node::Mul(a, b) => self.ct[a].mul(self.ct[b]),
                Node::Unary(Unary::Neg, a) => Dual {
                    v: -self.ct[a].v,
                    d: -self.ct[a].d,
                },
                _ => unreachable!("private polynomial coefficient graph"),
            };
            self.ct.push(x.checked()?);
        }
        let mut off = 0;
        for (slot, &n) in self.tape.iter_mut().zip(&p.shapes) {
            fill_dual(slot, &inputs[off..off + n], &input_direction[off..off + n])?;
            off += n;
        }
        Ok(())
    }
    fn eval(&mut self, p: &Prepared, i: usize, kernel: Kernel) -> EvalResult<()> {
        let r = p.shapes.len() + i;
        let (before, after) = self.tape.split_at_mut(r);
        let y = &mut after[0];
        y.resize(p.widths[r], Dual::default());
        match &p.ops[i] {
            Instruction::Linear(a, l) => l.forward_into(&before[*a], &self.ct, y, kernel)?,
            Instruction::Unary(a, u) => {
                for (v, &x) in y.iter_mut().zip(&before[*a]) {
                    *v = u.evaluate(x)?.0;
                }
            }
            Instruction::Add(a, b) => {
                for ((v, &x), &z) in y.iter_mut().zip(&before[*a]).zip(&before[*b]) {
                    *v = x.add(z).checked()?;
                }
            }
            Instruction::Mul(a, b) => {
                for ((v, &x), &z) in y.iter_mut().zip(&before[*a]).zip(&before[*b]) {
                    *v = x.mul(z).checked()?;
                }
            }
            Instruction::Gather(a, ix) => {
                for (v, &i) in y.iter_mut().zip(ix) {
                    *v = before[*a][i];
                }
            }
            Instruction::Scatter(a, ix) => {
                y.fill(Dual::default());
                for (&v, &i) in before[*a].iter().zip(ix) {
                    y[i] = y[i].add(v).checked()?;
                }
            }
            Instruction::Solve(a, tri) => tri.forward(&before[*a], &self.ct, y)?,
            Instruction::Sum(a) => {
                y[0] = before[*a]
                    .iter()
                    .fold(Dual::default(), |s, &x| s.add(x))
                    .checked()?
            }
        }
        Ok(())
    }
    fn seed(&mut self, p: &Prepared, seed: &[f64], sd: &[f64]) -> EvalResult<()> {
        if seed.len() != p.output_size() || sd.len() != seed.len() {
            return Err("runtime shape mismatch".into());
        }
        fill_dual(&mut self.adj[p.output], seed, sd)?;
        self.seen[p.output] = true;
        Ok(())
    }
    fn pullback(&mut self, p: &Prepared, i: usize, kernel: Kernel) -> EvalResult<()> {
        let r = p.shapes.len() + i;
        if !self.seen[r] {
            return Ok(());
        }
        let (before, after) = self.adj.split_at_mut(r);
        let w = &after[0];
        let buf = &mut self.scratch;
        let x = &self.tape;
        match &p.ops[i] {
            Instruction::Linear(a, l) => {
                buf.resize(p.widths[*a], Dual::default());
                l.reverse_into(&x[*a], w, &self.ct, &mut self.ca, &mut self.cs, buf, kernel)?;
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
            Instruction::Unary(a, u) => {
                buf.clear();
                for (&v, &q) in x[*a].iter().zip(w) {
                    buf.push(q.mul(u.evaluate(v)?.1).checked()?);
                }
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
            Instruction::Add(a, b) => {
                accum(&mut before[*a], &mut self.seen[*a], w)?;
                accum(&mut before[*b], &mut self.seen[*b], w)?;
            }
            Instruction::Mul(a, b) => {
                for (a, b) in [(*a, *b), (*b, *a)] {
                    buf.clear();
                    for (&v, &q) in x[b].iter().zip(w) {
                        buf.push(q.mul(v).checked()?);
                    }
                    accum(&mut before[a], &mut self.seen[a], buf)?;
                }
            }
            Instruction::Gather(a, ix) => {
                buf.resize(p.widths[*a], Dual::default());
                buf.fill(Dual::default());
                for (&v, &i) in w.iter().zip(ix) {
                    buf[i] = buf[i].add(v).checked()?;
                }
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
            Instruction::Scatter(a, ix) => {
                buf.clear();
                buf.extend(ix.iter().map(|&i| w[i]));
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
            Instruction::Solve(a, tri) => {
                buf.clear();
                buf.extend_from_slice(w);
                tri.reverse(&x[r], &self.ct, &mut self.ca, &mut self.cs, buf)?;
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
            Instruction::Sum(a) => {
                buf.resize(p.widths[*a], Dual::default());
                buf.fill(w[0]);
                accum(&mut before[*a], &mut self.seen[*a], buf)?;
            }
        }
        self.seen[r] = false;
        Ok(())
    }
    fn save_output(&mut self, p: &Prepared) {
        extract(&mut self.output.value, &self.tape[p.output], false);
        extract(&mut self.output.jvp, &self.tape[p.output], true);
    }
    fn finish(&mut self, p: &Prepared) -> EvalResult<()> {
        for (i, node) in p.nodes.iter().enumerate().rev() {
            if !self.cs[i] {
                continue;
            }
            let w = self.ca[i];
            match *node {
                Node::Add(a, b) => {
                    super::super::accumulate(&mut self.ca, &mut self.cs, a, w)?;
                    super::super::accumulate(&mut self.ca, &mut self.cs, b, w)?;
                }
                Node::Mul(a, b) => {
                    super::super::accumulate(&mut self.ca, &mut self.cs, a, w.mul(self.ct[b]))?;
                    super::super::accumulate(&mut self.ca, &mut self.cs, b, w.mul(self.ct[a]))?;
                }
                Node::Unary(Unary::Neg, a) => super::super::accumulate(
                    &mut self.ca,
                    &mut self.cs,
                    a,
                    Dual { v: -w.v, d: -w.d },
                )?,
                _ => {}
            }
        }
        let o = &mut self.output;
        o.gradient.clear();
        o.hvp.clear();
        for &i in &p.params {
            o.gradient.push(self.ca[i].v);
            o.hvp.push(self.ca[i].d);
        }
        o.input_gradient.clear();
        o.input_hvp.clear();
        for (i, &n) in p.shapes.iter().enumerate() {
            if self.seen[i] {
                o.input_gradient.extend(self.adj[i].iter().map(|x| x.v));
                o.input_hvp.extend(self.adj[i].iter().map(|x| x.d));
            } else {
                o.input_gradient.resize(o.input_gradient.len() + n, 0.);
                o.input_hvp.resize(o.input_hvp.len() + n, 0.);
            }
        }
        Ok(())
    }
    /// Total allocated element capacity of reusable dual buffers (not bytes or RSS).
    pub fn dual_capacity(&self) -> usize {
        self.tape
            .iter()
            .chain(&self.adj)
            .map(Vec::capacity)
            .sum::<usize>()
            + self.ct.capacity()
            + self.ca.capacity()
            + self.scratch.capacity()
    }
}

impl Prepared {
    /// Allocation-free inner execution after workspace and result buffers are warm.
    /// The caller can hold the borrowed result until the next use of the workspace.
    #[allow(clippy::too_many_arguments)]
    pub fn run_with_workspace<'w>(
        &self,
        ws: &'w mut Workspace,
        kernel: Kernel,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<&'w Output> {
        ws.init(self, params, inputs, direction, input_direction)?;
        ws.seed(self, seed, seed_direction)?;
        for i in 0..self.ops.len() {
            ws.eval(self, i, kernel)?;
        }
        ws.save_output(self);
        for i in (0..self.ops.len()).rev() {
            ws.pullback(self, i, kernel)?;
        }
        ws.finish(self)?;
        Ok(&ws.output)
    }
    /// Diagnostic-only phase timings (nanoseconds); timing calls are not
    /// present in the ordinary run_with_workspace path.
    #[allow(clippy::too_many_arguments)]
    pub fn profile_with_workspace<'w>(
        &self,
        ws: &'w mut Workspace,
        kernel: Kernel,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<(&'w Output, [u64; 4])> {
        use std::time::Instant;
        let t = Instant::now();
        ws.init(self, params, inputs, direction, input_direction)?;
        ws.seed(self, seed, seed_direction)?;
        let a = t.elapsed().as_nanos() as u64;
        let t = Instant::now();
        for i in 0..self.ops.len() {
            ws.eval(self, i, kernel)?;
        }
        ws.save_output(self);
        let b = t.elapsed().as_nanos() as u64;
        let t = Instant::now();
        for i in (0..self.ops.len()).rev() {
            ws.pullback(self, i, kernel)?;
        }
        let c = t.elapsed().as_nanos() as u64;
        let t = Instant::now();
        ws.finish(self)?;
        let d = t.elapsed().as_nanos() as u64;
        Ok((&ws.output, [a, b, c, d]))
    }
    pub fn run(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<Output> {
        let mut ws = Workspace::default();
        self.run_with_workspace(
            &mut ws,
            Kernel::Auto,
            params,
            inputs,
            direction,
            seed,
            input_direction,
            seed_direction,
        )?;
        Ok(ws.output)
    }
    /// Last use in the forward pass, in instruction counts (0 is before execution).
    /// The selected output stays live even when it is an earlier register.
    fn lifetimes(&self) -> Vec<usize> {
        let n = self.shapes.len();
        let mut last = (0..self.widths.len())
            .map(|r| if r < n { 0 } else { r - n + 1 })
            .collect::<Vec<_>>();
        for (i, op) in self.ops.iter().enumerate() {
            for r in op.reads().into_iter().flatten() {
                last[r] = i + 1;
            }
        }
        last[self.output] = self.ops.len() + 1;
        last
    }
    fn drop_dead(
        &self,
        ws: &mut Workspace,
        last: &[usize],
        live: &mut BTreeSet<usize>,
        slots: &mut usize,
        i: usize,
    ) {
        let r = self.shapes.len() + i;
        live.insert(r);
        *slots += self.widths[r];
        for r in self.ops[i]
            .reads()
            .into_iter()
            .flatten()
            .chain(std::iter::once(r))
        {
            if last[r] == i + 1 && live.remove(&r) {
                *slots -= self.widths[r];
                ws.tape[r] = Vec::new();
            }
        }
    }
    /// Forward dual evaluation retaining reusable tape buffers. Unlike the
    /// checkpoint-oriented convenience method, this keeps all tape slots warm.
    pub fn value_and_jvp_with_workspace<'w>(
        &self,
        ws: &'w mut Workspace,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        input_direction: &[f64],
    ) -> EvalResult<(&'w [f64], &'w [f64])> {
        ws.init(self, params, inputs, direction, input_direction)?;
        for i in 0..self.ops.len() {
            ws.eval(self, i, Kernel::Auto)?;
        }
        ws.save_output(self);
        Ok((&ws.output.value, &ws.output.jvp))
    }
    pub fn value_and_jvp(
        &self,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        input_direction: &[f64],
    ) -> EvalResult<(Vec<f64>, Vec<f64>)> {
        let mut ws = Workspace::default();
        ws.init(self, params, inputs, direction, input_direction)?;
        let last = self.lifetimes();
        let mut live = BTreeSet::new();
        let mut slots = 0;
        for (i, &n) in self.shapes.iter().enumerate() {
            if last[i] > 0 {
                live.insert(i);
                slots += n;
            } else {
                ws.tape[i] = Vec::new();
            }
        }
        for i in 0..self.ops.len() {
            ws.eval(self, i, Kernel::Auto)?;
            self.drop_dead(&mut ws, &last, &mut live, &mut slots, i);
        }
        ws.save_output(self);
        Ok((ws.output.value, ws.output.jvp))
    }
    /// Save only values live across block boundaries, then replay each block
    /// exactly once in reverse. Forward validation still executes ALL instructions.
    /// Reject excessive checkpoint metadata/storage rather than allocate unbounded snapshots.
    #[allow(clippy::too_many_arguments)]
    pub fn run_checkpointed(
        &self,
        block: usize,
        kernel: Kernel,
        params: &[f64],
        inputs: &[f64],
        direction: &[f64],
        seed: &[f64],
        input_direction: &[f64],
        seed_direction: &[f64],
    ) -> EvalResult<(Output, CheckpointStats)> {
        if block == 0 {
            return Err("checkpoint block must be positive".into());
        }
        let mut ws = Workspace::default();
        ws.init(self, params, inputs, direction, input_direction)?;
        ws.seed(self, seed, seed_direction)?;
        let last = self.lifetimes();
        let mut live = BTreeSet::new();
        let mut slots = 0;
        for (i, &n) in self.shapes.iter().enumerate() {
            if last[i] > 0 {
                live.insert(i);
                slots += n;
            } else {
                ws.tape[i] = Vec::new();
            }
        }
        let mut stats = CheckpointStats {
            peak_primal_slots: inputs.len(),
            ..CheckpointStats::default()
        };
        let mut saved = 0usize;
        let mut records = 0usize;
        let mut snapshots = Vec::new();
        for start in (0..self.ops.len()).step_by(block) {
            saved = saved
                .checked_add(slots)
                .filter(|&v| v <= 2 * LIMIT)
                .ok_or("checkpoint slot limit")?;
            records = records
                .checked_add(live.len())
                .filter(|&v| v <= 2 * LIMIT)
                .ok_or("checkpoint record limit")?;
            stats.checkpoint_slots = saved;
            snapshots.push((
                start,
                live.iter()
                    .map(|&r| (r, ws.tape[r].clone()))
                    .collect::<Vec<_>>(),
            ));
            stats.peak_primal_slots = stats.peak_primal_slots.max(saved + slots);
            for i in start..start.saturating_add(block).min(self.ops.len()) {
                ws.eval(self, i, kernel)?;
                stats.peak_primal_slots = stats
                    .peak_primal_slots
                    .max(saved + slots + self.widths[self.shapes.len() + i]);
                self.drop_dead(&mut ws, &last, &mut live, &mut slots, i);
            }
        }
        ws.save_output(self);
        for r in live {
            ws.tape[r] = Vec::new();
        }
        while let Some((start, snapshot)) = snapshots.pop() {
            let mut live = Vec::with_capacity(snapshot.len());
            let mut slots = 0;
            for (r, value) in snapshot {
                slots += value.len();
                live.push(r);
                ws.tape[r] = value;
            }
            saved -= slots;
            let end = start.saturating_add(block).min(self.ops.len());
            for i in start..end {
                ws.eval(self, i, kernel)?;
                let r = self.shapes.len() + i;
                live.push(r);
                slots += self.widths[r];
                stats.replayed_instructions += 1;
                stats.peak_primal_slots = stats.peak_primal_slots.max(saved + slots);
            }
            for i in (start..end).rev() {
                ws.pullback(self, i, kernel)?;
                ws.adj[self.shapes.len() + i] = Vec::new();
            }
            for r in live {
                ws.tape[r] = Vec::new();
            }
        }
        ws.finish(self)?;
        Ok((ws.output, stats))
    }
}
