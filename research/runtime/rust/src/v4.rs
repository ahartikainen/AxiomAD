//! Experimental typed scalar SSA executor. Separate from V3 and its wire ABI.
//! Exact-real reverse proof: TypedGraphReverse. Native allocation, scheduling
//! and floating-point correspondence remain separate verification obligations.
use crate::native_guards::{
    activity_valid, binary_activity, category_member, category_valid, cell_advance, lifetime_reusable,
    lifetime_valid, next_adjoint, prior_reference, register_count_valid, retain_reads, reverse_event,
    signed_add, ReadEvent,
};
use std::{cmp::Reverse, collections::BinaryHeap, mem::size_of};

pub type Result<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Real,
    Integer,
    Boolean,
    Category(u32),
}
impl Ty {
    fn arena(self) -> usize {
        match self {
            Self::Real => 0,
            Self::Integer => 1,
            Self::Boolean => 2,
            Self::Category(_) => 3,
        }
    }
    fn valid(self) -> bool {
        match self {
            Self::Category(n) => category_valid(n),
            _ => true,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    Real(f64),
    Integer(i64),
    Boolean(bool),
    Category(u32),
}
impl Value {
    fn matches(self, ty: Ty) -> bool {
        match (self, ty) {
            (Self::Real(x), Ty::Real) => x.is_finite(),
            (Self::Integer(_), Ty::Integer) | (Self::Boolean(_), Ty::Boolean) => true,
            (Self::Category(x), Ty::Category(n)) => category_member(x, n),
            _ => false,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Input {
    pub ty: Ty,
    pub active: bool,
}

/// Operands are absolute, oldest-first SSA register numbers. Inputs come first.
#[derive(Clone, Copy, Debug)]
pub enum Op {
    Literal(Ty, Value),
    Copy(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Neg(usize),
    IntAdd(usize, usize),
    IntReal(usize),
    CatEq(usize, usize),
    Not(usize),
    Select(usize, usize, usize),
}
impl Op {
    fn operands(self) -> [Option<usize>; 3] {
        use Op::*;
        match self {
            Literal(..) => [None; 3],
            Copy(a) | Neg(a) | IntReal(a) | Not(a) => [Some(a), None, None],
            Add(a, b) | Mul(a, b) | IntAdd(a, b) | CatEq(a, b) => [Some(a), Some(b), None],
            Select(c, a, b) => [Some(c), Some(a), Some(b)],
        }
    }
    fn infer(self, ts: &[Ty], active: &[bool]) -> Result<(Ty, bool)> {
        use Op::*;
        if self
            .operands()
            .into_iter()
            .flatten()
            .any(|r| !prior_reference(ts.len(), r))
        {
            return Err("invalid SSA reference");
        }
        let t = match self {
            Literal(t, v) if t.valid() && v.matches(t) => (t, false),
            Copy(a) => (ts[a], active[a]),
            Add(a, b) | Mul(a, b) if ts[a] == Ty::Real && ts[b] == Ty::Real => {
                (Ty::Real, binary_activity(active[a], active[b]))
            }
            Neg(a) if ts[a] == Ty::Real => (Ty::Real, active[a]),
            IntAdd(a, b) if ts[a] == Ty::Integer && ts[b] == Ty::Integer => (Ty::Integer, false),
            IntReal(a) if ts[a] == Ty::Integer => (Ty::Real, false),
            CatEq(a, b) if matches!(ts[a], Ty::Category(_)) && ts[a] == ts[b] => {
                (Ty::Boolean, false)
            }
            Not(a) if ts[a] == Ty::Boolean => (Ty::Boolean, false),
            Select(c, a, b) if ts[c] == Ty::Boolean && ts[a] == ts[b] => {
                (ts[a], binary_activity(active[a], active[b]))
            }
            _ => return Err("invalid operand types or literal"),
        };
        Ok(t)
    }
}
#[derive(Clone, Copy, Debug)]
pub struct RegisterLayout {
    pub ty: Ty,
    pub offset: usize,
    /// Inclusive event bounds. Writes and reads at one event must not alias.
    pub first: usize,
    pub last: usize,
    pub adjoint: Option<usize>,
}

#[derive(Clone, Copy, Debug)]
struct Slot(Ty, usize);
#[derive(Clone, Copy, Debug)]
enum Forward {
    Lit(Value),
    Copy(Slot),
    Add(usize, usize),
    Mul(usize, usize),
    Neg(usize),
    IntAdd(usize, usize),
    IntReal(usize),
    CatEq(usize, usize),
    Not(usize),
    Select(usize, Slot, Slot),
}
#[derive(Clone, Copy, Debug)]
enum Backward {
    Copy(usize, Option<usize>),
    Add(usize, Option<usize>, Option<usize>),
    Mul(usize, Option<usize>, Option<usize>, usize, usize),
    Neg(usize, Option<usize>),
    Select(usize, usize, Option<usize>, Option<usize>),
}

#[derive(Default)]
struct ArenaPlanner {
    // Earliest expiration first; slots become reusable strictly AFTER last use.
    busy: BinaryHeap<Reverse<(usize, usize)>>,
    free: Vec<usize>,
    capacity: usize,
}
impl ArenaPlanner {
    fn assign(&mut self, first: usize, last: usize, reuse: bool) -> usize {
        while self
            .busy
            .peek()
            .is_some_and(|x| lifetime_reusable(x.0 .0, first))
        {
            self.free.push(self.busy.pop().unwrap().0 .1);
        }
        let slot = if reuse && !self.free.is_empty() {
            self.free.pop().unwrap()
        } else {
            let slot = self.capacity;
            self.capacity += 1;
            slot
        };
        self.busy.push(Reverse((last, slot)));
        slot
    }
}

/// Independent linear validation for a chronological one-cell allocation list.
/// No dependence on the planner's heap/free-list decisions.
pub fn validate_layout(layout: &[RegisterLayout], capacities: [usize; 4]) -> Result<()> {
    if capacities.iter().any(|&n| n > layout.len()) {
        return Err("invalid arena capacity");
    }
    let mut last: [Vec<Option<usize>>; 4] = capacities.map(|n| vec![None; n]);
    let mut prev = 0;
    for r in layout {
        if !r.ty.valid() || !lifetime_valid(prev, r.first, r.last) {
            return Err("invalid lifetime");
        }
        prev = r.first;
        let cell = last[r.ty.arena()].get_mut(r.offset).ok_or("arena bounds")?;
        *cell = Some(cell_advance(*cell, r.first, r.last).ok_or("live arena alias")?);
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
pub struct Stats {
    pub registers: usize,
    pub capacities: [usize; 4],
    pub adjoints: usize,
    pub active_inputs: usize,
    pub forward_ops: usize,
    pub reverse_ops: usize,
    /// Numerical buffers only. Plan metadata and allocator overhead excluded.
    pub workspace_bytes: usize,
}

/// Immutable admitted plan. Each workspace borrows this exact plan, so a
/// workspace cannot accidentally be used with a different layout.
pub struct Plan {
    layout: Vec<RegisterLayout>,
    inputs: Vec<Input>,
    forward: Vec<(Slot, Forward)>,
    reverse: Vec<Backward>,
    output: Slot,
    output_adj: Option<usize>,
    gradient_slots: Vec<usize>,
    stats: Stats,
}
impl Plan {
    pub fn prepare(inputs: &[Input], ops: &[Op], output: usize, reuse: bool) -> Result<Self> {
        let n = inputs
            .len()
            .checked_add(ops.len())
            .ok_or("register count overflow")?;
        if !register_count_valid(n, output) {
            return Err("invalid register count or output");
        }
        let mut ts = Vec::with_capacity(n);
        let mut active = Vec::with_capacity(n);
        for i in inputs {
            if !i.ty.valid() || !activity_valid(i.ty == Ty::Real, i.active) {
                return Err("invalid input type or activity");
            }
            ts.push(i.ty);
            active.push(i.active);
        }
        for &op in ops {
            let (ty, a) = op.infer(&ts, &active)?;
            ts.push(ty);
            active.push(a);
        }
        if ts[output] != Ty::Real {
            return Err("output must be real");
        }
        // Forward events are register numbers, output read is n, reverse
        // event for register r is 2*n-r. Retain precisely the primal reads
        // that are needed by the emitted reverse instructions.
        let mut last: Vec<usize> = (0..n).collect();
        let mut reads = Vec::with_capacity(5);
        for (i, &op) in ops.iter().enumerate() {
            let r = inputs.len() + i;
            for a in op.operands().into_iter().flatten() {
                reads.push(ReadEvent { register: a, event: r });
            }
            if active[r] {
                let event = reverse_event(n, r).ok_or("invalid reverse event")?;
                match op {
                    Op::Mul(a, b) => {
                        if active[a] {
                            reads.push(ReadEvent { register: b, event });
                        }
                        if active[b] {
                            reads.push(ReadEvent { register: a, event });
                        }
                    }
                    Op::Select(c, _, _) => reads.push(ReadEvent { register: c, event }),
                    _ => {}
                }
            }
            if !retain_reads(&mut last, &reads) {
                return Err("invalid primal read event");
            }
            reads.clear();
        }
        if !retain_reads(&mut last, &[ReadEvent { register: output, event: n }]) {
            return Err("invalid output read event");
        }
        drop(reads);
        let mut planners: [ArenaPlanner; 4] = std::array::from_fn(|_| ArenaPlanner::default());
        let mut layout = Vec::with_capacity(n);
        let mut adjoints = 0;
        for (r, ty) in ts.into_iter().enumerate() {
            let offset = planners[ty.arena()].assign(r, last[r], reuse);
            let (adjoint, next) = next_adjoint(adjoints, active[r]).ok_or("adjoint resource limit")?;
            adjoints = next;
            layout.push(RegisterLayout {
                ty,
                offset,
                first: r,
                last: last[r],
                adjoint,
            });
        }
        let capacities = planners.map(|p| p.capacity);
        validate_layout(&layout, capacities)?;
        let slot = |r: usize| Slot(layout[r].ty, layout[r].offset);
        let off = |r: usize| layout[r].offset;
        let adj = |r: usize| layout[r].adjoint;
        let mut forward = Vec::with_capacity(ops.len());
        let mut reverse = Vec::new();
        for (i, &op) in ops.iter().enumerate() {
            let r = inputs.len() + i;
            let f = match op {
                Op::Literal(_, v) => Forward::Lit(v),
                Op::Copy(a) => Forward::Copy(slot(a)),
                Op::Add(a, b) => Forward::Add(off(a), off(b)),
                Op::Mul(a, b) => Forward::Mul(off(a), off(b)),
                Op::Neg(a) => Forward::Neg(off(a)),
                Op::IntAdd(a, b) => Forward::IntAdd(off(a), off(b)),
                Op::IntReal(a) => Forward::IntReal(off(a)),
                Op::CatEq(a, b) => Forward::CatEq(off(a), off(b)),
                Op::Not(a) => Forward::Not(off(a)),
                Op::Select(c, a, b) => Forward::Select(off(c), slot(a), slot(b)),
            };
            forward.push((slot(r), f));
            if let Some(w) = adj(r) {
                reverse.push(match op {
                    Op::Copy(a) => Backward::Copy(w, adj(a)),
                    Op::Add(a, b) => Backward::Add(w, adj(a), adj(b)),
                    Op::Mul(a, b) => Backward::Mul(w, adj(a), adj(b), off(a), off(b)),
                    Op::Neg(a) => Backward::Neg(w, adj(a)),
                    Op::Select(c, a, b) => Backward::Select(w, off(c), adj(a), adj(b)),
                    _ => return Err("invalid active instruction"),
                });
            }
        }
        reverse.reverse();
        let gradient_slots: Vec<_> = (0..inputs.len()).filter_map(adj).collect();
        let stats = Stats {
            registers: n,
            capacities,
            adjoints,
            active_inputs: gradient_slots.len(),
            forward_ops: forward.len(),
            reverse_ops: reverse.len(),
            workspace_bytes: capacities[0] * size_of::<f64>()
                + capacities[1] * size_of::<i64>()
                + capacities[2] * size_of::<bool>()
                + capacities[3] * size_of::<u32>()
                + (adjoints + gradient_slots.len()) * size_of::<f64>(),
        };
        Ok(Self {
            inputs: inputs.to_vec(),
            output: slot(output),
            output_adj: adj(output),
            layout,
            forward,
            reverse,
            gradient_slots,
            stats,
        })
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    pub fn layout(&self) -> &[RegisterLayout] {
        &self.layout
    }
    /// Reserved plan vector element buffers, excluding Vec headers and
    /// allocator overhead. Useful for exposing scalar instruction metadata cost.
    pub fn allocated_plan_bytes(&self) -> usize {
        self.layout.capacity() * size_of::<RegisterLayout>()
            + self.inputs.capacity() * size_of::<Input>()
            + self.forward.capacity() * size_of::<(Slot, Forward)>()
            + self.reverse.capacity() * size_of::<Backward>()
            + self.gradient_slots.capacity() * size_of::<usize>()
    }
    pub fn workspace(&self) -> Workspace<'_> {
        let c = self.stats.capacities;
        Workspace {
            plan: self,
            real: vec![0.; c[0]],
            integer: vec![0; c[1]],
            boolean: vec![false; c[2]],
            category: vec![0; c[3]],
            adj: vec![0.; self.stats.adjoints],
            gradient: vec![0.; self.stats.active_inputs],
        }
    }
}

pub struct Workspace<'a> {
    plan: &'a Plan,
    real: Vec<f64>,
    integer: Vec<i64>,
    boolean: Vec<bool>,
    category: Vec<u32>,
    adj: Vec<f64>,
    gradient: Vec<f64>,
}
fn finite(x: f64) -> Result<f64> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err("nonfinite arithmetic")
    }
}
fn accum(adj: &mut [f64], dst: Option<usize>, x: f64) -> Result<()> {
    if let Some(i) = dst {
        adj[i] = finite(adj[i] + x)?;
    }
    Ok(())
}
impl Workspace<'_> {
    /// Reserved element-buffer bytes, excluding metadata and allocator overhead.
    pub fn allocated_buffer_bytes(&self) -> usize {
        (self.real.capacity() + self.adj.capacity() + self.gradient.capacity()) * size_of::<f64>()
            + self.integer.capacity() * size_of::<i64>()
            + self.boolean.capacity() * size_of::<bool>()
            + self.category.capacity() * size_of::<u32>()
    }
    fn read(&self, Slot(t, i): Slot) -> Value {
        match t {
            Ty::Real => Value::Real(self.real[i]),
            Ty::Integer => Value::Integer(self.integer[i]),
            Ty::Boolean => Value::Boolean(self.boolean[i]),
            Ty::Category(_) => Value::Category(self.category[i]),
        }
    }
    fn write(&mut self, Slot(_, i): Slot, v: Value) {
        match v {
            Value::Real(x) => self.real[i] = x,
            Value::Integer(x) => self.integer[i] = x,
            Value::Boolean(x) => self.boolean[i] = x,
            Value::Category(x) => self.category[i] = x,
        }
    }
    /// No allocations on the successful or rejected evaluation paths.
    /// The output borrows the workspace; a failed call publishes no result.
    /// Discrete inputs are held fixed; integer casts use Rust's i64->f64
    /// semantics, not an assertion of exact representability. All SSA
    /// instructions are evaluated eagerly, including unused branch producers.
    pub fn gradient(&mut self, inputs: &[Value]) -> Result<(f64, &[f64])> {
        let p = self.plan;
        if inputs.len() != p.inputs.len() {
            return Err("input count mismatch");
        }
        for (i, (&x, spec)) in inputs.iter().zip(&p.inputs).enumerate() {
            if !x.matches(spec.ty) {
                return Err("input type or domain mismatch");
            }
            let r = p.layout[i];
            self.write(Slot(r.ty, r.offset), x);
        }
        for &(dst, op) in &p.forward {
            let v = match op {
                Forward::Lit(v) => v,
                Forward::Copy(a) => self.read(a),
                Forward::Add(a, b) => Value::Real(finite(self.real[a] + self.real[b])?),
                Forward::Mul(a, b) => Value::Real(finite(self.real[a] * self.real[b])?),
                Forward::Neg(a) => Value::Real(crate::negate_f64(self.real[a])),
                Forward::IntAdd(a, b) => Value::Integer(
                    signed_add(self.integer[a], self.integer[b]).ok_or("integer overflow")?,
                ),
                Forward::IntReal(a) => Value::Real(self.integer[a] as f64),
                Forward::CatEq(a, b) => Value::Boolean(self.category[a] == self.category[b]),
                Forward::Not(a) => Value::Boolean(!self.boolean[a]),
                Forward::Select(c, a, b) => self.read(if self.boolean[c] { a } else { b }),
            };
            self.write(dst, v);
        }
        let value = self.real[p.output.1];
        self.adj.fill(0.);
        if let Some(w) = p.output_adj {
            self.adj[w] = 1.;
        }
        for &op in &p.reverse {
            match op {
                Backward::Copy(w, a) => {
                    let w = self.adj[w];
                    accum(&mut self.adj, a, w)?;
                }
                Backward::Add(w, a, b) => {
                    let w = self.adj[w];
                    accum(&mut self.adj, a, w)?;
                    accum(&mut self.adj, b, w)?;
                }
                Backward::Mul(w, a, b, x, y) => {
                    let w = self.adj[w];
                    // Read only the primals included in the reverse lifetime schedule.
                    if a.is_some() {
                        accum(&mut self.adj, a, w * self.real[y])?;
                    }
                    if b.is_some() {
                        accum(&mut self.adj, b, w * self.real[x])?;
                    }
                }
                Backward::Neg(w, a) => {
                    let w = self.adj[w];
                    accum(&mut self.adj, a, crate::negate_f64(w))?;
                }
                Backward::Select(w, c, a, b) => {
                    let w = self.adj[w];
                    accum(&mut self.adj, if self.boolean[c] { a } else { b }, w)?;
                }
            }
        }
        for (dst, &a) in self.gradient.iter_mut().zip(&p.gradient_slots) {
            *dst = self.adj[a];
        }
        Ok((value, &self.gradient))
    }
}
