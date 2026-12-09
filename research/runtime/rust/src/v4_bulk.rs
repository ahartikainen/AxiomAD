//! Experimental shaped real-valued V4 executor. V3 and typed scalar V4
//! remain independent references. Native precision modes are opt-in. No JIT,
//! FFI or universal native proof is implied by the exact-real theorems.
mod blocked32;
mod checked;
pub use checked::CheckedWorkspace;
#[path = "v4_bulk/certified_wire/descriptor.rs"]
mod certified_descriptor;
pub use certified_descriptor::Shape;
mod certified;
pub use certified::{
    AbsoluteTolerance, CertifiedGradient, CertifiedHvp, CertifiedPlan, CertifiedWorkspace,
    ErrorRadius, LeanVerifier,
};
mod blocked_glm;
mod half;
pub use half::{BFloat16, Binary16};
mod blocked_logit;
mod fold;
mod group;
mod logit_simd;
pub use group::GroupAttempt;
pub use logit_simd::LogitKernel;
mod optimize;
mod precision;
pub use precision::{
    CompactMixed64, CompactPlan, CompactWorkspace64, ExactStoragePlan, Float32MixedWorkspace,
    Float32Workspace, StoragePlan, StoragePolicy, StorageReport, StorageTolerance,
};
mod simd;
pub use optimize::{CompressionAttempt, FactorData, OptimizationOptions, OptimizationReport};
use simd::AdmittedBackend;
pub use simd::SimdBackend;

use crate::native_guards::{
    adjoint_ends, admit_required_layout, bounded_add, build_init_events, build_requirements, coalesce_spans,
    forward_lifetimes, initialize_due, lifetime_reusable, mark_arrival, matrix_extent, prior_reference,
    propagate_activity, reverse_arrivals, reverse_event, reverse_lifetimes,
    seed_adjoint, source_range, split_span, vector_width_valid, ActivityRow, ArenaValidation, LifetimeRequirement,
    accumulate_broadcast, accumulate_weighted, export_gradient, AdjointValue, InputSlot,
    InitEvent as Init, PrimalReadKind, Span, LIMIT,
};
use crate::v4_probability::{Coordinates, PreparedDensity};
use crate::v4_special::{
    active_cdf, log_diff_exp, log_mix, owens_t, point_density, JointJet, SpecialFunction,
};
use std::{
    cmp::Reverse,
    collections::BinaryHeap,
    mem::size_of,
    ops::{Add, AddAssign, Div, Mul, Neg, Sub},
};

/// The same admitted schedule is instantiated for f64 and directional jets.
/// Jet arithmetic is a numerical implementation of real AD, not a proof of
/// differentiability of the rounded machine program.
trait Jet:
    crate::native_guards::ScalarArithmetic
    + Copy
    + Add<Output = Self>
    + AddAssign
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
{
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    const DIRECTIONAL: bool = false;
    const NARROW_INPUT: bool = false;
    fn c(v: f64) -> Self;
    fn input(v: f64, d: f64) -> Self;
    fn value(self) -> f64;
    fn finite(self) -> bool;
    #[inline]
    fn finite_slice(backend: AdmittedBackend, xs: &[Self]) -> bool {
        let _ = backend;
        xs.iter().all(|x| x.finite())
    }
    fn exp(self) -> Self;
    fn bernoulli(self, y: f64) -> (Self, Self);
    fn grouped_bernoulli(self, n: f64, k: f64) -> (Self, Self);
    fn tangent(self) -> f64 {
        0.
    }
    /// Value-only reduction and forward lanes. A derivative-carrying backend
    /// can avoid numerical work on zero tangents in the primal-only path.
    fn primal_plus(self, b: Self) -> Self {
        self + b
    }
    fn forward_lanes<const OP: u8>(
        backend: AdmittedBackend, out: &mut [Self], a: &[Self], b: &[Self], w: Self,
        _primal_only: bool,
    ) {
        Self::lanes::<OP>(backend, out, a, b, w);
    }
    /// Optional value-only primitive. Absence retains the existing local jet
    /// domain, which is deliberately conservative for other special functions.
    fn primal_special(_function: SpecialFunction, _x: &[Self]) -> Option<Result<Self>> {
        None
    }
    /// A certificate-backed workspace supplies its own checked local jet.
    /// None selects the historical numerical provider for other Jet types.
    fn certified_special(_function: SpecialFunction, _x: &[Self], _score: Option<&mut [Self]>) -> Option<Result<Self>> {
        None
    }
    /// Optional exact local negation pullback. Only the integer-checked
    /// carrier specializes this; historical numerical backends use axpy.
    fn certified_negation_pull(_out: &mut [Self], _w: &[Self]) -> Option<Result<()>> {
        None
    }
    #[inline]
    fn lanes<const OP: u8>(
        backend: AdmittedBackend,
        out: &mut [Self],
        a: &[Self],
        b: &[Self],
        w: Self,
    ) {
        let _ = backend;
        simd::scalar::<OP, _>(out, a, b, w);
    }
}
impl<T: Jet> AdjointValue for T {
    #[inline]
    fn add_contribution(mut self, contribution: Self) -> Self {
        self += contribution;
        self
    }
    #[inline]
    fn add_weighted(mut self, weight: Self, lane: Self) -> Self {
        self += weight * lane;
        self
    }
}
impl Jet for f64 {
    fn primal_special(function: SpecialFunction, x: &[Self]) -> Option<Result<Self>> {
        let v = match function {
            SpecialFunction::Neg => -x[0],
            SpecialFunction::Square => x[0] * x[0],
            SpecialFunction::Reciprocal => 1. / x[0],
            SpecialFunction::Sqrt => x[0].sqrt(),
            SpecialFunction::Divide => x[0] / x[1],
            SpecialFunction::Fma => x[0].mul_add(x[1], x[2]),
            _ => return None,
        };
        Some(if v.is_finite() { Ok(v) } else { Err("nonfinite arithmetic") })
    }
    #[inline]
    fn c(v: f64) -> Self {
        v
    }
    #[inline]
    fn input(v: f64, _: f64) -> Self {
        v
    }
    #[inline]
    fn value(self) -> f64 {
        self
    }
    #[inline]
    fn finite(self) -> bool {
        self.is_finite()
    }
    #[inline]
    fn exp(self) -> Self {
        f64::exp(self)
    }
    #[inline]
    fn finite_slice(backend: AdmittedBackend, xs: &[Self]) -> bool {
        simd::finite(backend, xs)
    }
    #[inline]
    fn bernoulli(self, y: f64) -> (Self, Self) {
        let (v, s, _) = bernoulli_parts(self, y);
        (v, s)
    }
    #[inline]
    fn grouped_bernoulli(self, n: f64, k: f64) -> (Self, Self) {
        let (v, s, _) = grouped_bernoulli_parts(self, n, k);
        (v, s)
    }
    #[inline]
    fn lanes<const OP: u8>(
        backend: AdmittedBackend,
        out: &mut [Self],
        a: &[Self],
        b: &[Self],
        w: Self,
    ) {
        simd::apply::<OP>(backend, out, a, b, w);
    }
}
#[derive(Clone, Copy)]
struct Dual {
    v: f64,
    d: f64,
}
impl Jet for Dual {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    const DIRECTIONAL: bool = true;
    #[inline]
    fn c(v: f64) -> Self {
        Self { v, d: 0. }
    }
    #[inline]
    fn input(v: f64, d: f64) -> Self {
        Self { v, d }
    }
    #[inline]
    fn value(self) -> f64 {
        self.v
    }
    #[inline]
    fn finite(self) -> bool {
        self.v.is_finite() && self.d.is_finite()
    }
    #[inline]
    fn exp(self) -> Self {
        let v = self.v.exp();
        Self { v, d: v * self.d }
    }
    #[inline]
    fn tangent(self) -> f64 {
        self.d
    }
    #[inline]
    fn grouped_bernoulli(self, n: f64, k: f64) -> (Self, Self) {
        let (v, score, curvature) = grouped_bernoulli_parts(self.v, n, k);
        (
            Self::input(v, score * self.d),
            Self::input(score, curvature * self.d),
        )
    }
    #[inline]
    fn bernoulli(self, y: f64) -> (Self, Self) {
        let (v, score, curvature) = bernoulli_parts(self.v, y);
        (
            Self {
                v,
                d: score * self.d,
            },
            Self {
                v: score,
                d: curvature * self.d,
            },
        )
    }
}
impl_scalar_arithmetic!(Dual, |x: Dual| -x);
impl Add for Dual {
    type Output = Self;
    #[inline]
    fn add(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_add((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl AddAssign for Dual {
    #[inline]
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}
impl Sub for Dual {
    type Output = Self;
    #[inline]
    fn sub(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_sub((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Mul for Dual {
    type Output = Self;
    #[inline]
    fn mul(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_mul((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Div for Dual {
    type Output = Self;
    #[inline]
    fn div(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_div((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Neg for Dual {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        let (v, d) = crate::native_guards::jet_neg((self.v, self.d));
        Self { v, d }
    }
}

/// Sealed storage element type used by compact plans. Widening the supported
/// finite formats to binary64 is exact. External implementations are excluded.
#[doc(hidden)]
pub trait FixedData: Copy + Into<f64> + storage_seal::Sealed {
    fn as_binary16_words(_: &[Self]) -> Option<&[u16]> {
        None
    }
    fn as_bfloat16_words(_: &[Self]) -> Option<&[u16]> {
        None
    }
    fn as_f32_slice(_: &[Self]) -> Option<&[f32]> {
        None
    }

    fn as_f64_slice(_: &[Self]) -> Option<&[f64]> {
        None
    }
}
mod storage_seal {
    pub trait Sealed {}
    impl Sealed for f64 {}
    impl Sealed for f32 {}
    impl Sealed for super::Binary16 {}
    impl Sealed for super::BFloat16 {}
}
impl FixedData for f32 {
    fn as_f32_slice(xs: &[Self]) -> Option<&[f32]> {
        Some(xs)
    }
}
impl FixedData for Binary16 {
    fn as_binary16_words(xs: &[Self]) -> Option<&[u16]> {
        Some(Binary16::words(xs))
    }
}
impl FixedData for BFloat16 {
    fn as_bfloat16_words(xs: &[Self]) -> Option<&[u16]> {
        Some(BFloat16::words(xs))
    }
}
impl FixedData for f64 {
    fn as_f64_slice(xs: &[Self]) -> Option<&[f64]> {
        Some(xs)
    }
}

/// Parameter-dependent likelihood terms, omitting only fixed data constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    NormalLogScale,
    BernoulliLogit,
    PoissonLog,
}

pub type Result<T> = std::result::Result<T, &'static str>;
impl Shape {
    fn width(self) -> Result<usize> {
        match self {
            Self::Scalar => Ok(1),
            Self::Vector(n) if vector_width_valid(n) => Ok(n),
            _ => Err("invalid vector width"),
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Input {
    pub shape: Shape,
    pub active: bool,
}
/// Absolute SSA register numbers; all operands precede their result.
/// Matrices are immutable row-major data; no implicit broadcasting.
#[derive(Clone, Copy, Debug)]
pub enum Op<'a> {
    Constant(Shape, &'a [f64]),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Scale(usize, usize), // scalar, scalar or vector
    Sum(usize),
    /// Nonempty finite vector, stable normalized exponentials.
    Softmax(usize),
    NegHalfSquaredNorm(usize),
    MatVec {
        input: usize,
        rows: usize,
        matrix: &'a [f64],
    },
    /// Fixed unit-scale normal target up to the additive normalizer.
    FixedNormal {
        input: usize,
        rows: usize,
        matrix: &'a [f64],
        y: &'a [f64],
    },
    /// Experimental fixed-observation gamma/beta density with a two-element
    /// parameter vector. The local density kernel requires binary64 arithmetic.
    FixedDensity {
        input: usize,
        density: PreparedDensity,
        coordinates: Coordinates,
    },
    /// Experimental binary64 local special function, scalar or three-coordinate
    /// density. Immutable shape/order arguments are in the descriptor.
    Special {
        input: usize,
        function: SpecialFunction,
    },
    /// Fixed row-major design and observations; log_scale is a scalar SSA
    /// operand exactly when family is NormalLogScale. Count observations
    /// must be exact nonnegative i32 integers (binary for Bernoulli).
    Glm {
        family: Family,
        input: usize,
        log_scale: Option<usize>,
        rows: usize,
        matrix: &'a [f64],
        y: &'a [f64],
    },
}
impl Op<'_> {
    fn args(self) -> [Option<usize>; 2] {
        match self {
            Self::Constant(..) => [None, None],
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Scale(a, b) => {
                [Some(a), Some(b)]
            }
            Self::Glm {
                input, log_scale, ..
            } => [Some(input), log_scale],
            Self::Sum(a)
            | Self::Softmax(a)
            | Self::NegHalfSquaredNorm(a)
            | Self::MatVec { input: a, .. }
            | Self::FixedNormal { input: a, .. }
            | Self::FixedDensity { input: a, .. }
            | Self::Special { input: a, .. } => [Some(a), None],
        }
    }
    // Exhaustive: adding an Op variant requires an explicit reverse read policy.
    // These tags describe reads from the primal arena, not fixed-data or score reads.
    fn primal_read_kind(self) -> PrimalReadKind {
        match self {
            Self::Mul(..) | Self::Scale(..) => PrimalReadKind::Cross,
            Self::NegHalfSquaredNorm(_) => PrimalReadKind::First,
            Self::Softmax(_) => PrimalReadKind::Output,
            Self::Constant(..)
            | Self::Add(..)
            | Self::Sub(..)
            | Self::Sum(_)
            | Self::MatVec { .. }
            | Self::FixedNormal { .. }
            | Self::FixedDensity { .. }
            | Self::Special { .. }
            | Self::Glm { .. } => PrimalReadKind::None,
        }
    }
    fn infer(self, shapes: &[Shape]) -> Result<Shape> {
        if self
            .args()
            .into_iter()
            .flatten()
            .any(|a| !prior_reference(shapes.len(), a))
        {
            return Err("invalid SSA reference");
        }
        let t = match self {
            Self::Constant(s, v) if v.len() == s.width()? && all_finite(v) => s,
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) if shapes[a] == shapes[b] => {
                shapes[a]
            }
            Self::Scale(a, b) if shapes[a] == Shape::Scalar => shapes[b],
            Self::Sum(_) | Self::NegHalfSquaredNorm(_) => Shape::Scalar,
            Self::Softmax(a) if matches!(shapes[a], Shape::Vector(_)) => shapes[a],
            Self::MatVec {
                input,
                rows,
                matrix,
            }
            | Self::FixedNormal {
                input,
                rows,
                matrix,
                ..
            } => {
                let Shape::Vector(cols) = shapes[input] else {
                    return Err("matrix input must be a vector");
                };
                if matrix_extent(rows, cols) != Some(matrix.len()) || !all_finite(matrix) {
                    return Err("invalid matrix");
                }
                if let Self::FixedNormal { y, .. } = self {
                    if y.len() != rows || !all_finite(y) {
                        return Err("invalid observations");
                    }
                    Shape::Scalar
                } else {
                    Shape::Vector(rows)
                }
            }
            Self::FixedDensity { input, .. } if shapes[input] == Shape::Vector(2) => Shape::Scalar,
            Self::Special { input, function } => {
                function.validate()?;
                let expected = if function.width() == 1 {
                    Shape::Scalar
                } else {
                    Shape::Vector(function.width())
                };
                if function.width() == 0 {
                    if !matches!(shapes[input], Shape::Vector(_)) {
                        return Err("log_sum_exp requires nonempty vector");
                    }
                } else if shapes[input] != expected {
                    return Err("invalid special function input shape");
                }
                Shape::Scalar
            }
            Self::Glm {
                family,
                input,
                log_scale,
                rows,
                matrix,
                y,
            } => {
                let Shape::Vector(cols) = shapes[input] else {
                    return Err("GLM input must be a vector");
                };
                if matrix_extent(rows, cols) != Some(matrix.len())
                    || !all_finite(matrix)
                    || y.len() != rows
                    || !all_finite(y)
                {
                    return Err("invalid GLM data");
                }
                match family {
                    Family::NormalLogScale
                        if log_scale.is_some_and(|s| shapes[s] == Shape::Scalar) => {}
                    Family::BernoulliLogit
                        if log_scale.is_none() && y.iter().all(|&v| v == 0. || v == 1.) => {}
                    Family::PoissonLog
                        if log_scale.is_none()
                            && y.iter().all(|&v| {
                                (0. ..=f64::from(i32::MAX)).contains(&v) && v == v.trunc()
                            }) => {}
                    _ => return Err("invalid GLM scale or observations"),
                }
                Shape::Scalar
            }
            _ => return Err("shape or constant mismatch"),
        };
        t.width()?;
        Ok(t)
    }
}
impl Span {
    fn end(self) -> usize {
        self.start + self.len
    }
    fn get<T>(self, a: &[T]) -> &[T] {
        &a[self.start..self.end()]
    }
    fn get_mut<T>(self, a: &mut [T]) -> &mut [T] {
        &mut a[self.start..self.end()]
    }
}
#[derive(Clone, Copy, Debug)]
struct Life {
    reg: usize,
    first: usize,
    last: usize,
    len: usize,
}
pub use crate::native_guards::LayoutEntry;
/// Diagnostic snapshot of the exact native planner's admitted allocations.
/// Not retained in the execution plan.
pub struct LayoutCertificate {
    pub primal: Vec<LayoutEntry>,
    pub adjoint: Vec<LayoutEntry>,
}
struct Packed {
    slots: Vec<Option<Span>>,
    capacity: usize,
    entries: Vec<LayoutEntry>,
}
/// Variable-size first-fit allocator with coalescing. Inclusive lifetimes:
/// the source and destination of the same instruction cannot overlap.
fn pack(required: &[Option<LifetimeRequirement>], reuse: bool) -> Result<Packed> {
    let n = required.len();
    let mut life = required
        .iter()
        .enumerate()
        .filter_map(|(reg, q)| {
            q.map(|q| Life {
                reg,
                first: q.first,
                last: q.last,
                len: q.len,
            })
        })
        .collect::<Vec<_>>();
    life.sort_unstable_by_key(|l| (l.first, l.reg));
    let mut slots = vec![None; n];
    let mut busy = BinaryHeap::<Reverse<(usize, usize, usize)>>::new();
    let mut free = Vec::<Span>::new();
    let mut allocations = Vec::with_capacity(life.len());
    let mut inverse = vec![None; n];
    let mut capacity = 0;
    for l in life {
        while let Some(&Reverse((last, start, len))) = busy.peek() {
            if !lifetime_reusable(last, l.first) {
                break;
            }
            busy.pop();
            if reuse {
                free.push(Span { start, len });
            }
        }
        free.sort_unstable_by_key(|s| s.start);
        let mut merged = 0;
        for i in 0..free.len() {
            let s = free[i];
            if merged > 0 {
                let left = free[merged - 1];
                if let Some(len) = coalesce_spans(capacity, left.start, left.len, s.start, s.len) {
                    free[merged - 1].len = len;
                    continue;
                }
            }
            free[merged] = s;
            merged += 1;
        }
        free.truncate(merged);
        let start = if let Some(i) = free.iter().position(|s| s.len >= l.len) {
            let start = free[i].start;
            let (next, rest) = split_span(capacity, start, free[i].len, l.len)
                .ok_or("invalid free span split")?;
            free[i].start = next;
            free[i].len = rest;
            if free[i].len == 0 {
                free.remove(i);
            }
            start
        } else {
            let start = capacity;
            capacity = bounded_add(capacity, l.len).ok_or("arena resource limit")?;
            start
        };
        let span = Span { start, len: l.len };
        inverse[l.reg] = Some(allocations.len());
        allocations.push(LayoutEntry {
            register: l.reg,
            first: l.first,
            last: l.last,
            offset: span.start,
            len: span.len,
        });
        busy.push(Reverse((l.last, start, l.len)));
    }
    // Independent per-cell chronological admission, not the allocator's
    // free-list bookkeeping. Total checked cells are resource bounded.
    validate(required, &allocations, &inverse, capacity, &mut slots)?;
    Ok(Packed {
        slots,
        capacity,
        entries: allocations,
    })
}
fn validate(
    required: &[Option<LifetimeRequirement>],
    xs: &[LayoutEntry],
    inverse: &[Option<usize>],
    capacity: usize,
    slots: &mut [Option<Span>],
) -> Result<()> {
    let mut last = vec![None; capacity];
    match admit_required_layout(required, xs, inverse, &mut last, slots) {
        None => Err("allocation does not match required lifetimes"),
        Some(ArenaValidation::Valid) => Ok(()),
        Some(ArenaValidation::InvalidLayout) => Err("invalid layout"),
        Some(ArenaValidation::LiveOverlap) => Err("live overlap"),
        Some(ArenaValidation::InvalidRegisterMapping) => Err("invalid allocation register mapping"),
    }
}
#[derive(Clone, Copy, Debug)]
enum Kind {
    Constant(Span),
    Add,
    Sub,
    Mul,
    Scale,
    Sum,
    Softmax,
    Norm,
    MatVec(Span),
    Normal {
        matrix: Span,
        y: Span,
        score: Option<Span>,
    },
    Glm {
        family: Family,
        matrix: Span,
        y: Span,
        score: Option<Span>,
    },
    FixedDensity {
        density: PreparedDensity,
        coordinates: Coordinates,
        score: Option<Span>,
    },
    Special {
        function: SpecialFunction,
        score: Option<Span>,
    },
    GroupedGlm {
        family: Family,
        matrix: Span,
        counts: Span,
        sums: Span,
        score: Option<Span>,
    },
}
#[derive(Clone, Copy, Debug)]
struct Step {
    kind: Kind,
    dst: Span,
    a: Span,
    b: Span,
}
#[derive(Clone, Copy, Debug)]
struct Back {
    step: Step,
    w: Span,
    a: Option<Span>,
    b: Option<Span>,
    event: usize,
}
#[derive(Clone, Copy, Debug)]
pub struct Stats {
    pub registers: usize,
    pub forward_ops: usize,
    pub reverse_ops: usize,
    pub primal_slots: usize,
    pub adjoint_slots: usize,
    pub score_slots: usize,
    pub input_elements: usize,
    pub gradient_elements: usize,
    pub constant_elements: usize,
}
pub struct Plan {
    inputs: Vec<InputSlot>,
    forward: Vec<Step>,
    backward: Vec<Back>,
    init: Vec<Init>,
    data: Vec<f64>,
    output: Span,
    output_shape: Shape,
    output_adj: Option<Span>,
    stats: Stats,
    blocked_logit: bool,
    blocked_glm: bool,
    negation_graph: Option<crate::v4_negation_graph::NegationPlan>,
}
/// Pack only score-caching instructions; inactive/grouped and unsupported
/// widths continue to use their row-major representation.
fn pack_likelihoods<D: Copy>(steps: &[Step], data: &mut [D], logit: bool) {
    for step in steps {
        let matrix = match step.kind {
            Kind::Glm {
                family: Family::BernoulliLogit,
                matrix,
                score: Some(_),
                ..
            } if logit => matrix,
            Kind::Normal {
                matrix,
                score: Some(_),
                ..
            }
            | Kind::Glm {
                family: Family::NormalLogScale | Family::PoissonLog,
                matrix,
                score: Some(_),
                ..
            } if !logit => matrix,
            _ => continue,
        };
        if blocked_logit::supported(step.a.len) {
            blocked_logit::pack(matrix.get_mut(data), step.a.len);
        }
    }
}
fn store(data: &mut Vec<f64>, values: &[f64]) -> Result<Span> {
    bounded_add(data.len(), values.len()).ok_or("constant resource limit")?;
    let s = Span {
        start: data.len(),
        len: values.len(),
    };
    data.extend_from_slice(values);
    Ok(s)
}
/// The typed adapter is intentionally small. Only scalar literal/negation
/// graphs use the exact graph engine; every other plan keeps the arena path.
fn prepare_negation_graph(
    inputs: &[Input],
    ops: &[Op<'_>],
    output: usize,
) -> Option<crate::v4_negation_graph::NegationPlan> {
    use crate::v4_negation_graph::{self, NegationOp};
    if inputs.iter().any(|i| i.shape != Shape::Scalar) {
        return None;
    }
    let active: Vec<_> = inputs.iter().map(|i| i.active).collect();
    let rows: Vec<_> = ops
        .iter()
        .map(|op| match op {
            Op::Constant(Shape::Scalar, [w]) => Some(NegationOp::Literal(w.to_bits())),
            Op::Special {
                input,
                function: SpecialFunction::Neg,
            } => Some(NegationOp::Neg(*input)),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    v4_negation_graph::prepare(&active, &rows, output)
}

impl Plan {
    pub fn prepare(inputs: &[Input], ops: &[Op<'_>], output: usize, reuse: bool) -> Result<Self> {
        Self::prepare_with_layout(inputs, ops, output, reuse).map(|(plan, _)| plan)
    }
    pub fn prepare_with_layout(
        inputs: &[Input],
        ops: &[Op<'_>],
        output: usize,
        reuse: bool,
    ) -> Result<(Self, LayoutCertificate)> {
        Self::prepare_internal(inputs, ops, output, reuse, None, false)
    }
    /// Opt-in aggregation of bit-identical fixed predictor rows for Bernoulli
    /// and Poisson GLMs. Exact-real targets are preserved up to fixed data
    /// constants; floating-point order and exceptional results may differ.
    /// Keep the ordinary plan if no grouping reduces retained storage.
    pub fn prepare_grouped(
        inputs: &[Input],
        ops: &[Op<'_>],
        output: usize,
        reuse: bool,
    ) -> Result<(Self, Vec<GroupAttempt>)> {
        let baseline = Self::prepare(inputs, ops, output, reuse)?;
        let mut report = Vec::new();
        let (plan, _) = Self::prepare_internal(inputs, ops, output, reuse, Some(&mut report), false)?;
        Ok((
            if report.iter().any(|r| r.applied) {
                plan
            } else {
                baseline
            },
            report,
        ))
    }
    /// Opt-in general output plan. Uses the same shape, lifetime and arena
    /// validation as scalar preparation. Legacy prepare stays scalar-only.
    pub fn prepare_general(inputs: &[Input], ops: &[Op<'_>], output: usize, reuse: bool) -> Result<Self> {
        Self::prepare_internal(inputs, ops, output, reuse, None, true).map(|(plan, _)| plan)
    }
    pub fn output_shape(&self) -> Shape {
        self.output_shape
    }
    pub fn output_len(&self) -> usize {
        self.output.len
    }
    fn prepare_internal(
        inputs: &[Input],
        ops: &[Op<'_>],
        output: usize,
        reuse: bool,
        mut grouping: Option<&mut Vec<GroupAttempt>>,
        general_output: bool,
    ) -> Result<(Self, LayoutCertificate)> {
        let n = bounded_add(inputs.len(), ops.len()).ok_or("register resource limit")?;
        if !prior_reference(n, output) {
            return Err("invalid output");
        }
        let mut shapes = Vec::with_capacity(n);
        let mut active = Vec::with_capacity(n);
        let mut total = 0;
        let mut input_elements = 0;
        let mut gradient_elements = 0;
        for i in inputs {
            let len = i.shape.width()?;
            total = bounded_add(total, len).ok_or("logical element limit")?;
            input_elements += len;
            if i.active {
                gradient_elements += len;
            }
            shapes.push(i.shape);
            active.push(i.active);
        }
        let mut activity_rows = Vec::with_capacity(n);
        activity_rows.resize(inputs.len(), ActivityRow { a: None, b: None });
        for &op in ops {
            let s = op.infer(&shapes)?;
            total = bounded_add(total, s.width()?).ok_or("logical element limit")?;
            let [a, b] = op.args();
            activity_rows.push(ActivityRow { a, b });
            active.push(false);
            shapes.push(s);
        }
        if !propagate_activity(&mut active, &activity_rows, inputs.len()) {
            return Err("invalid graph activity");
        }
        if !general_output && shapes[output] != Shape::Scalar {
            return Err("output must be scalar");
        }
        // Forward event = register number, seed/output read = n,
        // reverse event = 2*n-r, gradient export = 2*n+1.
        let mut last: Vec<_> = (0..n).collect();
        if !forward_lifetimes(&mut last, &activity_rows, inputs.len(), output) {
            return Err("invalid forward lifetime graph");
        }
        let mut first_adj = vec![None; n];
        if !mark_arrival(&mut first_adj, &active, Some(output), n)
            || !reverse_arrivals(&mut first_adj, &active, &activity_rows, inputs.len())
        {
            return Err("invalid reverse arrival graph");
        }
        let mut last_adj = vec![0; n];
        if !adjoint_ends(&mut last_adj, &first_adj, inputs.len()) {
            return Err("invalid adjoint endpoints");
        }
        let mut read_kinds = vec![PrimalReadKind::None; inputs.len()];
        read_kinds.reserve(ops.len());
        read_kinds.extend(ops.iter().map(|op| op.primal_read_kind()));
        if !reverse_lifetimes(&mut last, &first_adj, &active, &activity_rows, &read_kinds, inputs.len()) {
            return Err("invalid reverse primal lifetimes");
        }
        drop(read_kinds);
        drop(activity_rows);
        let widths = shapes
            .iter()
            .map(|s| s.width().unwrap())
            .collect::<Vec<_>>();
        let mut required = vec![None; n];
        {
            let births = (0..n).map(Some).collect::<Vec<_>>();
            if !build_requirements(&mut required, &births, &last, &widths) {
                return Err("invalid primal requirements");
            }
        }
        let Packed {
            slots: p,
            capacity: primal_slots,
            entries: primal_entries,
        } = pack(&required, reuse)?;
        if !build_requirements(&mut required, &first_adj, &last_adj, &widths) {
            return Err("invalid adjoint requirements");
        }
        let Packed {
            slots: a,
            capacity: adjoint_slots,
            entries: adjoint_entries,
        } = pack(&required, reuse)?;
        drop(required);
        let mut init = vec![Init { event: 0, span: Span::default() }; adjoint_entries.len()];
        if !build_init_events(&mut init, &adjoint_entries) {
            return Err("invalid adjoint initialization table");
        }
        let mut data = Vec::new();
        let mut forward = Vec::with_capacity(ops.len());
        let mut backward = Vec::new();
        let mut score_slots = 0;
        for (i, &op) in ops.iter().enumerate() {
            let r = inputs.len() + i;
            let kind = match op {
                Op::Constant(_, v) => Kind::Constant(store(&mut data, v)?),
                Op::Add(..) => Kind::Add,
                Op::Sub(..) => Kind::Sub,
                Op::Mul(..) => Kind::Mul,
                Op::Scale(..) => Kind::Scale,
                Op::Sum(_) => Kind::Sum,
                Op::Softmax(_) => Kind::Softmax,
                Op::NegHalfSquaredNorm(_) => Kind::Norm,
                Op::MatVec { matrix, .. } => Kind::MatVec(store(&mut data, matrix)?),
                Op::FixedNormal {
                    input, matrix, y, ..
                } => {
                    let score = if a[r].is_some() && active[input] {
                        let s = Span {
                            start: score_slots,
                            len: widths[input],
                        };
                        score_slots =
                            bounded_add(score_slots, s.len).ok_or("score resource limit")?;
                        Some(s)
                    } else {
                        None
                    };
                    Kind::Normal {
                        matrix: store(&mut data, matrix)?,
                        y: store(&mut data, y)?,
                        score,
                    }
                }
                Op::FixedDensity {
                    input,
                    density,
                    coordinates,
                } => {
                    let score = if a[r].is_some() && active[input] {
                        let span = Span {
                            start: score_slots,
                            len: 2,
                        };
                        score_slots = bounded_add(score_slots, 2).ok_or("score resource limit")?;
                        Some(span)
                    } else {
                        None
                    };
                    Kind::FixedDensity {
                        density,
                        coordinates,
                        score,
                    }
                }
                Op::Special { input, function } => {
                    let score = if a[r].is_some() && active[input] {
                        let span = Span {
                            start: score_slots,
                            len: widths[input],
                        };
                        score_slots =
                            bounded_add(score_slots, span.len).ok_or("score resource limit")?;
                        Some(span)
                    } else {
                        None
                    };
                    Kind::Special { function, score }
                }
                Op::Glm {
                    family,
                    input,
                    log_scale,
                    matrix,
                    y,
                    ..
                } => {
                    let score = if a[r].is_some() {
                        let len = bounded_add(widths[input], usize::from(log_scale.is_some()))
                            .ok_or("score resource limit")?;
                        let span = Span {
                            start: score_slots,
                            len,
                        };
                        score_slots =
                            bounded_add(score_slots, len).ok_or("score resource limit")?;
                        Some(span)
                    } else {
                        None
                    };
                    let grouped = if let Some(report) = grouping.as_deref_mut() {
                        if matches!(family, Family::BernoulliLogit | Family::PoissonLog) {
                            let g = group::aggregate(family, matrix, y);
                            let applied = g.matrix.len() + g.counts.len() + g.sums.len()
                                < matrix.len() + y.len();
                            report.push(GroupAttempt {
                                register: r,
                                original_rows: y.len(),
                                grouped_rows: g.counts.len(),
                                applied,
                            });
                            applied.then_some(g)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(g) = grouped {
                        Kind::GroupedGlm {
                            family,
                            matrix: store(&mut data, &g.matrix)?,
                            counts: store(&mut data, &g.counts)?,
                            sums: store(&mut data, &g.sums)?,
                            score,
                        }
                    } else {
                        Kind::Glm {
                            family,
                            matrix: store(&mut data, matrix)?,
                            y: store(&mut data, y)?,
                            score,
                        }
                    }
                }
            };
            let [x, y] = op.args();
            let step = Step {
                kind,
                dst: p[r].unwrap(),
                a: x.map(|r| p[r].unwrap()).unwrap_or_default(),
                b: y.map(|r| p[r].unwrap()).unwrap_or_default(),
            };
            forward.push(step);
            if let Some(w) = a[r] {
                backward.push(Back {
                    step,
                    w,
                    a: x.and_then(|r| a[r]),
                    b: y.and_then(|r| a[r]),
                    event: reverse_event(n, r).ok_or("invalid reverse event")?,
                });
            }
        }
        backward.reverse();
        data.shrink_to_fit();
        backward.shrink_to_fit();
        init.shrink_to_fit();
        let stats = Stats {
            registers: n,
            forward_ops: forward.len(),
            reverse_ops: backward.len(),
            primal_slots,
            adjoint_slots,
            score_slots,
            input_elements,
            gradient_elements,
            constant_elements: data.len(),
        };
        Ok((
            Self {
                inputs: inputs
                    .iter()
                    .enumerate()
                    .map(|(r, i)| InputSlot {
                        primal: p[r].unwrap(),
                        adj: a[r],
                        active: i.active,
                    })
                    .collect(),
                forward,
                backward,
                init,
                data,
                output: p[output].unwrap(),
                output_shape: shapes[output],
                output_adj: a[output],
                stats,
                blocked_logit: false,
                blocked_glm: false,
                negation_graph: if shapes[output] == Shape::Scalar {
                    prepare_negation_graph(inputs, ops, output)
                } else {
                    None
                },
            },
            LayoutCertificate {
                primal: primal_entries,
                adjoint: adjoint_entries,
            },
        ))
    }
    /// Opt-in, in-place preparation of active Bernoulli matrices into
    /// eight-row column blocks. The tail stays row-major. The reference
    /// kernel preserves observation order; the experimental SIMD kernel
    /// also changes the reduction order. No extra retained copy of X.
    /// Call once after other preparation/optimization steps.
    pub fn with_blocked_logit(mut self) -> Self {
        if !self.blocked_logit {
            pack_likelihoods(&self.forward, &mut self.data, true);
            self.blocked_logit = true;
        }
        self
    }
    /// Opt-in reassociated SIMD normal and Poisson likelihood kernels.
    /// Pack only active supported-width matrices, and retain a scalar tail.
    /// Uses scalar exp for Poisson; no polynomial approximation is enabled.
    pub fn with_blocked_glm(mut self) -> Self {
        if !self.blocked_glm {
            pack_likelihoods(&self.forward, &mut self.data, false);
            self.blocked_glm = true;
        }
        self
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    /// Reserved plan metadata only, excluding fixed numerical data.
    pub fn metadata_bytes(&self) -> usize {
        self.inputs.capacity() * size_of::<InputSlot>()
            + self.forward.capacity() * size_of::<Step>()
            + self.backward.capacity() * size_of::<Back>()
            + self.init.capacity() * size_of::<Init>()
    }
    pub fn constant_bytes(&self) -> usize {
        self.data.capacity() * size_of::<f64>()
    }
    fn evaluation<T: Jet>(&self, backend: AdmittedBackend) -> Evaluation<'_, T> {
        Evaluation {
            plan: self,
            data: &self.data,
            backend,
            logit_kernel: LogitKernel::Reference,
            primal: vec![T::c(0.); self.stats.primal_slots],
            adjoint: vec![T::c(0.); self.stats.adjoint_slots],
            scores: vec![T::c(0.); self.stats.score_slots],
            gradient: vec![T::c(0.); self.stats.gradient_elements],
        }
    }
    pub fn workspace(&self) -> Workspace<'_> {
        Workspace(self.evaluation(AdmittedBackend::best()))
    }
    /// Select a supported first-order backend explicitly for reproducibility.
    pub fn workspace_with_backend(&self, backend: SimdBackend) -> Result<Workspace<'_>> {
        let backend = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(Workspace(self.evaluation(backend)))
    }
    /// Explicit opt-in; default libm behaviour is unchanged. Unsupported
    /// widths, scalar backends, out-of-range packets and inactive GLMs use
    /// the stable reference. The approximation has not been universally
    /// certified in machine arithmetic.
    pub fn workspace_with_logit_kernel(
        &self,
        backend: SimdBackend,
        kernel: LogitKernel,
    ) -> Result<Workspace<'_>> {
        let mut w = self.workspace_with_backend(backend)?;
        w.0.logit_kernel = kernel;
        Ok(w)
    }
    pub fn mixed_workspace_with_logit_kernel(
        &self,
        backend: SimdBackend,
        kernel: LogitKernel,
    ) -> Result<MixedWorkspace<'_>> {
        let backend = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        let mut w = self.mixed_workspace();
        w.engine.backend = backend;
        w.engine.logit_kernel = kernel;
        Ok(w)
    }
    pub fn mixed_workspace(&self) -> MixedWorkspace<'_> {
        MixedWorkspace {
            engine: self.evaluation(AdmittedBackend::SCALAR),
            gradient: vec![0.; self.stats.gradient_elements],
            product: vec![0.; self.stats.gradient_elements],
            values: Vec::new(),
            tangents: Vec::new(),
        }
    }
}
pub struct Workspace<'a>(Evaluation<'a, f64>);
pub struct MixedWorkspace<'a> {
    engine: Evaluation<'a, Dual>,
    gradient: Vec<f64>,
    product: Vec<f64>,
    values: Vec<f64>,
    tangents: Vec<f64>,
}
struct Evaluation<'a, T: Jet, D = f64> {
    plan: &'a Plan,
    data: &'a [D],
    backend: AdmittedBackend,
    logit_kernel: LogitKernel,
    primal: Vec<T>,
    adjoint: Vec<T>,
    scores: Vec<T>,
    gradient: Vec<T>,
}
impl Workspace<'_> {
    pub fn backend(&self) -> SimdBackend {
        self.0.backend.get()
    }
    pub fn buffer_bytes(&self) -> usize {
        self.0.buffer_bytes()
    }
    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f64, &[f64])> {
        self.0.evaluate(inputs, None)
    }
    /// Eager primal traversal, with no reverse execution or scalar derivative seed.
    pub fn value(&mut self, inputs: &[f64]) -> Result<&[f64]> {
        self.0.forward(inputs, None, false)?;
        Ok(self.0.plan.output.get(&self.0.primal))
    }
    /// One reverse sweep seeded by all output coordinates, in lane order.
    pub fn vjp(&mut self, inputs: &[f64], seed: &[f64]) -> Result<(&[f64], &[f64])> {
        self.0.evaluate_seeded(inputs, seed)?;
        Ok((self.0.plan.output.get(&self.0.primal), &self.0.gradient))
    }
}
impl MixedWorkspace<'_> {
    pub fn buffer_bytes(&self) -> usize {
        self.engine.buffer_bytes()
            + (self.gradient.capacity() + self.product.capacity()
                + self.values.capacity() + self.tangents.capacity()) * size_of::<f64>()
    }
    /// One forward dual sweep; no reverse traversal. Result buffers are reused.
    pub fn jvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<(&[f64], &[f64])> {
        self.engine.forward(inputs, Some(direction), false)?;
        self.values.clear();
        self.tangents.clear();
        for d in self.engine.plan.output.get(&self.engine.primal) {
            self.values.push(d.v);
            self.tangents.push(d.d);
        }
        Ok((&self.values, &self.tangents))
    }
    /// Direction follows the active-input gradient ordering; inactive inputs
    /// have exactly zero tangent. Returns value, gradient and H*v.
    pub fn hvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<(f64, &[f64], &[f64])> {
        let (value, g) = self.engine.evaluate(inputs, Some(direction))?;
        for (i, d) in g.iter().enumerate() {
            self.gradient[i] = d.v;
            self.product[i] = d.d;
        }
        Ok((value.v, &self.gradient, &self.product))
    }
}
fn all_finite(xs: &[f64]) -> bool {
    xs.iter().all(|v| v.is_finite())
}
fn check<T: Jet>(xs: &[T]) -> Result<()> {
    check_backend(AdmittedBackend::SCALAR, xs)
}
#[inline]
fn check_backend<T: Jet>(backend: AdmittedBackend, xs: &[T]) -> Result<()> {
    if T::finite_slice(backend, xs) {
        Ok(())
    } else {
        Err("nonfinite arithmetic")
    }
}
/// The planner and independent validator establish that every source span
/// is wholly before or after a distinct destination span at the event.
fn regions<T>(buf: &mut [T], dst: Span) -> (&[T], &mut [T], &[T]) {
    let (left, tail) = buf.split_at_mut(dst.start);
    let (out, right) = tail.split_at_mut(dst.len);
    (left, out, right)
}
fn source<'a, T>(left: &'a [T], right: &'a [T], dst: Span, s: Span) -> &'a [T] {
    let (on_left, start, end) = source_range(dst, s);
    if on_left {
        &left[start..end]
    } else {
        &right[start..end]
    }
}
#[inline]
fn dot<T: Jet>(a: &[T], b: &[T]) -> T {
    a.iter().zip(b).fold(T::c(0.), |s, (&x, &y)| s + x * y)
}
#[inline]
fn row_dot<T: Jet, D: FixedData>(a: &[D], b: &[T]) -> T {
    a.iter()
        .zip(b)
        .fold(T::c(0.), |s, (&x, &y)| s + T::c(x.into()) * y)
}
#[inline]
fn row_axpy<T: Jet, D: FixedData>(dst: &mut [T], row: &[D], w: T) {
    for (d, &v) in dst.iter_mut().zip(row) {
        *d += w * T::c(v.into());
    }
}
#[inline]
fn axpy<T: Jet>(dst: &mut [T], x: &[T], w: T) {
    accumulate_weighted(dst, x, w);
}
/// Fixed-width loops are selected once per bulk instruction, not per row.
/// The order of the scalar sum and per-column accumulation is unchanged.
#[inline]
fn fixed_dot<const N: usize, T: Jet, D: FixedData>(row: &[D; N], x: &[T; N]) -> T {
    let mut v = T::c(0.);
    for j in 0..N {
        v += T::c(row[j].into()) * x[j];
    }
    v
}
fn fixed_matvec<const N: usize, T: Jet, D: FixedData>(out: &mut [T], matrix: &[D], x: &[T]) {
    let x: &[T; N] = x.try_into().unwrap();
    for (o, row) in out.iter_mut().zip(matrix.chunks_exact(N)) {
        *o = fixed_dot(row.try_into().unwrap(), x);
    }
}
fn fixed_pull<const N: usize, T: Jet, D: FixedData>(out: &mut [T], matrix: &[D], w: &[T]) {
    let mut g: [T; N] = (&*out).try_into().unwrap();
    for (&wi, row) in w.iter().zip(matrix.chunks_exact(N)) {
        let row: &[D; N] = row.try_into().unwrap();
        for j in 0..N {
            g[j] += wi * T::c(row[j].into());
        }
    }
    out.copy_from_slice(&g);
}
fn fixed_normal<const N: usize, T: Jet, D: FixedData>(
    backend: AdmittedBackend,
    blocked: bool,
    matrix: &[D],
    y: &[D],
    x: &[T],
    score: &mut [T],
) -> T {
    if blocked {
        return blocked_glm::evaluate::<N, T, D>(
            backend,
            blocked_glm::Model::FixedNormal,
            matrix,
            y,
            x,
            T::c(0.),
            T::c(1.),
            score,
        );
    }
    let x: &[T; N] = x.try_into().unwrap();
    let mut g = [T::c(0.); N];
    let mut sum = T::c(0.);
    for (row, &yi) in matrix.chunks_exact(N).zip(y) {
        let row: &[D; N] = row.try_into().unwrap();
        let r = fixed_dot(row, x) - T::c(yi.into());
        sum += r * r;
        for j in 0..N {
            g[j] += -r * T::c(row[j].into());
        }
    }
    score.copy_from_slice(&g);
    sum
}
/// Signed margin: one exponential, one log1p and one reciprocal per row.
/// The score uses the small tail directly, never 1 - sigmoid in that tail.
/// Curvature is the analytic score derivative, not differentiated rounding.
#[inline]
fn bernoulli_parts(eta: f64, y: f64) -> (f64, f64, f64) {
    let sign = if y == 1. { 1. } else { -1. };
    let margin = sign * eta;
    let q = (-margin.abs()).exp();
    let inv = 1. / (1. + q);
    let small = q * inv;
    let l = q.ln_1p();
    let (value, score) = if margin >= 0. {
        (-l, small)
    } else {
        (margin - l, inv)
    };
    (value, sign * score, -small * inv)
}
/// One exponential per distinct predictor, independent of the labels.
/// Avoid subtraction of a near-one sigmoid from one in either tail.
#[inline]
fn grouped_bernoulli_parts(eta: f64, n: f64, k: f64) -> (f64, f64, f64) {
    let q = (-eta.abs()).exp();
    let inv = 1. / (1. + q);
    let small = q * inv;
    let failures = n - k;
    let l = -n * q.ln_1p();
    let (value, score) = if eta >= 0. {
        (l - failures * eta, k * small - failures * inv)
    } else {
        (l + k * eta, k * inv - failures * small)
    };
    (value, score, -n * small * inv)
}
fn grouped_glm<T: Jet, D: FixedData>(
    family: Family,
    matrix: &[D],
    counts: &[D],
    sums: &[D],
    x: &[T],
    mut score: Option<&mut [T]>,
) -> Result<T> {
    let mut total = T::c(0.);
    if let Some(g) = score.as_deref_mut() {
        g.fill(T::c(0.));
    }
    for ((row, &n), &k) in matrix.chunks_exact(x.len()).zip(counts).zip(sums) {
        let eta = row_dot(row, x);
        if !eta.finite() {
            return Err("nonfinite arithmetic");
        }
        let (v, w) = if family == Family::BernoulliLogit {
            eta.grouped_bernoulli(n.into(), k.into())
        } else {
            let rate = eta.exp() * T::c(n.into());
            (T::c(k.into()) * eta - rate, T::c(k.into()) - rate)
        };
        total += v;
        if let Some(g) = score.as_deref_mut() {
            row_axpy(g, row, w);
        }
    }
    Ok(total)
}
#[inline]
fn bernoulli_lane<T: Jet>(eta: T, y: f64) -> (T, T) {
    if !eta.finite() {
        return (T::c(f64::NAN), T::c(f64::NAN));
    }
    eta.bernoulli(y)
}
fn fixed_bernoulli<const N: usize, T: Jet, D: FixedData>(
    backend: AdmittedBackend,
    kernel: LogitKernel,
    blocked: bool,
    matrix: &[D],
    y: &[D],
    x: &[T],
    score: &mut [T],
) -> T {
    if blocked {
        if let (Some(m), Some(labels)) = (D::as_f64_slice(matrix), D::as_f64_slice(y)) {
            return blocked_logit::evaluate::<N, T>(backend, kernel, m, labels, x, score);
        }
        // Compact storage uses the stable scalar transcendental provider.
        return blocked_glm::evaluate::<N, T, D>(
            backend,
            blocked_glm::Model::Bernoulli,
            matrix,
            y,
            x,
            T::c(0.),
            T::c(1.),
            score,
        );
    }
    if let (Some(m), Some(labels)) = (D::as_f64_slice(matrix), D::as_f64_slice(y)) {
        if kernel == LogitKernel::ExperimentalPolynomial {
            if let Some(value) = logit_simd::evaluate::<N, T>(backend, m, labels, x, score) {
                return value;
            }
        }
    }
    let x: &[T; N] = x.try_into().unwrap();
    let mut g = [T::c(0.); N];
    let mut total = T::c(0.);
    for (row, &yi) in matrix.chunks_exact(N).zip(y) {
        let row: &[D; N] = row.try_into().unwrap();
        let (v, w) = bernoulli_lane(fixed_dot(row, x), yi.into());
        total += v;
        for j in 0..N {
            g[j] += w * T::c(row[j].into());
        }
    }
    score.copy_from_slice(&g);
    total
}
/// The local predictor and scale scores are themselves evaluated as jets
/// for HVPs. Stable Bernoulli branches retain the small score in the tails.
#[inline]
fn glm_lane<T: Jet>(family: Family, eta: T, y: f64, scale: T, inv: T) -> (T, T, T) {
    let zero = T::c(0.);
    let one = T::c(1.);
    if !eta.finite() {
        let nan = T::c(f64::NAN);
        return (nan, nan, nan);
    }
    match family {
        Family::NormalLogScale => {
            let z = (eta - T::c(y)) * inv;
            let square = z * z;
            (T::c(-0.5) * square - scale, -z * inv, square - one)
        }
        Family::BernoulliLogit => {
            let (v, w) = bernoulli_lane(eta, y);
            (v, w, zero)
        }
        Family::PoissonLog => {
            let rate = eta.exp();
            (T::c(y) * eta - rate, T::c(y) - rate, zero)
        }
    }
}
#[allow(clippy::too_many_arguments)]
fn fixed_glm<const N: usize, T: Jet, D: FixedData>(
    backend: AdmittedBackend,
    blocked: bool,
    family: Family,
    matrix: &[D],
    y: &[D],
    x: &[T],
    scale: T,
    inv: T,
    score: &mut [T],
) -> T {
    if blocked {
        let model = match family {
            Family::NormalLogScale => blocked_glm::Model::LogScaleNormal,
            Family::PoissonLog => blocked_glm::Model::Poisson,
            Family::BernoulliLogit => unreachable!(),
        };
        return blocked_glm::evaluate::<N, T, D>(backend, model, matrix, y, x, scale, inv, score);
    }
    let x: &[T; N] = x.try_into().unwrap();
    let mut g = [T::c(0.); N];
    let mut gs = T::c(0.);
    let mut total = T::c(0.);
    for (row, &yi) in matrix.chunks_exact(N).zip(y) {
        let row: &[D; N] = row.try_into().unwrap();
        let (v, w, s) = glm_lane(family, fixed_dot(row, x), yi.into(), scale, inv);
        total += v;
        gs += s;
        for j in 0..N {
            g[j] += w * T::c(row[j].into());
        }
    }
    score[..N].copy_from_slice(&g);
    if family == Family::NormalLogScale {
        score[N] = gs;
    }
    total
}
fn glm<T: Jet, D: FixedData>(
    family: Family,
    matrix: &[D],
    y: &[D],
    x: &[T],
    scale: T,
    inv: T,
    mut score: Option<&mut [T]>,
) -> Result<T> {
    let mut total = T::c(0.);
    if let Some(g) = score.as_deref_mut() {
        g.fill(T::c(0.));
    }
    for (row, &yi) in matrix.chunks_exact(x.len()).zip(y) {
        let (v, w, s) = glm_lane(family, row_dot(row, x), yi.into(), scale, inv);
        total += v;
        if let Some(g) = score.as_deref_mut() {
            row_axpy(&mut g[..x.len()], row, w);
            if family == Family::NormalLogScale {
                g[x.len()] += s;
            }
        }
    }
    Ok(total)
}
macro_rules! width_dispatch {
    ($width:expr, $f:ident($($arg:expr),*), $fallback:expr) => {
        match $width {
            1 => $f::<1,_,_>($($arg),*),
            2 => $f::<2,_,_>($($arg),*),
            3 => $f::<3,_,_>($($arg),*),
            4 => $f::<4,_,_>($($arg),*),
            8 => $f::<8,_,_>($($arg),*),
            _ => $fallback,
        }
    };
}
/// Evaluate the same mathematical density in both ordinary and mixed mode.
/// Cache local score jets for downstream reverse seeds. No native f32 special
/// function implementation is implied by compact storage support.
fn fixed_density<T: Jet>(
    density: PreparedDensity,
    coordinates: Coordinates,
    x: &[T],
    score: Option<&mut [T]>,
) -> Result<T> {
    if T::NARROW_INPUT {
        return Err("fixed density requires binary64 computation");
    }
    let e = density.evaluate([x[0].value(), x[1].value()], coordinates)?;
    let direction = [x[0].tangent(), x[1].tangent()];
    let h = e.hvp(direction)?;
    if let Some(g) = score {
        for i in 0..2 {
            g[i] = T::input(e.gradient[i], h[i]);
        }
        check(g)?;
    }
    Ok(T::input(
        e.value,
        e.gradient[0] * direction[0] + e.gradient[1] * direction[1],
    ))
}
// Max-shift, with an explicit anchor lane and compensated-by-construction
// tangent of the anchor. No temporary allocation or dense Jacobian.
fn softmax_stats<T: Jet>(x: &[T]) -> Result<(usize, f64, f64, f64)> {
    if x.is_empty() || x.iter().any(|v| !v.finite()) {
        return Err("invalid softmax input");
    }
    let mut anchor = 0;
    for i in 1..x.len() {
        if x[i].value() > x[anchor].value() {
            anchor = i;
        }
    }
    let m = x[anchor].value();
    let d = x[anchor].tangent();
    let mut tail = 0.;
    let mut centered = 0.;
    for (i, v) in x.iter().enumerate() {
        if i != anchor {
            let weight = (v.value() - m).exp();
            tail += weight;
            if weight != 0. {
                centered += weight * (v.tangent() - d);
            }
        }
    }
    let mean = centered / (1. + tail);
    if !mean.is_finite() {
        return Err("nonfinite softmax tangent");
    }
    Ok((anchor, m, tail, mean))
}
fn softmax_scores<T: Jet>(
    x: &[T],
    out: &mut [T],
    anchor: usize,
    m: f64,
    tail: f64,
    mean: f64,
) -> Result<()> {
    let mut anchor_tangent = 0.;
    let d = x[anchor].tangent();
    for (i, v) in x.iter().enumerate() {
        if i != anchor {
            let p = (v.value() - m).exp() / (1. + tail);
            let dp = if p == 0. {
                0.
            } else {
                p * ((v.tangent() - d) - mean)
            };
            out[i] = T::input(p, dp);
            anchor_tangent -= dp;
        }
    }
    out[anchor] = T::input(1. / (1. + tail), anchor_tangent);
    check(out)
}
fn softmax<T: Jet>(x: &[T], out: &mut [T]) -> Result<()> {
    if T::NARROW_INPUT {
        return Err("softmax requires binary64 computation");
    }
    let (a, m, t, u) = softmax_stats(x)?;
    softmax_scores(x, out, a, m, t, u)
}
fn softmax_pull<T: Jet>(p: &[T], w: &[T], out: &mut [T]) -> Result<()> {
    // Use the largest probability as the baseline for the cotangent.
    let mut a = 0;
    for i in 1..p.len() {
        if p[i].value() > p[a].value() {
            a = i;
        }
    }
    let mut mean = T::c(0.);
    for i in 0..p.len() {
        if i != a {
            mean += p[i] * (w[i] - w[a]);
        }
    }
    let mut anchor = T::c(0.);
    for i in 0..p.len() {
        if i != a {
            let v = p[i] * (w[i] - w[a] - mean);
            out[i] += v;
            anchor = anchor - v;
        }
    }
    out[a] += anchor;
    check(out)
}
fn joint_special<T: Jet, const N: usize>(
    e: JointJet<N>,
    x: &[T],
    score: Option<&mut [T]>,
) -> Result<T> {
    let mut tangent = 0.;
    for (i, v) in x.iter().enumerate() {
        tangent += e.gradient[i] * v.tangent();
    }
    if let Some(g) = score {
        for (i, row) in e.hessian.iter().enumerate() {
            let h = row.iter().zip(x).map(|(h, v)| h * v.tangent()).sum();
            g[i] = T::input(e.gradient[i], h);
        }
        check(g)?;
    }
    Ok(T::input(e.value, tangent))
}
fn special<T: Jet>(function: SpecialFunction, x: &[T], mut score: Option<&mut [T]>) -> Result<T> {
    if let Some(result) = T::certified_special(function, x, score.as_deref_mut()) { return result; }
    if T::NARROW_INPUT {
        return Err("special function requires binary64 computation");
    }
    match function {
        SpecialFunction::Divide => return joint_special(crate::v4_special::divide_jet(x[0].value(), x[1].value())?, x, score),
        SpecialFunction::Fma => return joint_special(crate::v4_special::fma_jet(x[0].value(), x[1].value(), x[2].value())?, x, score),
        SpecialFunction::ActiveCdf {
            family,
            tail,
            logarithmic,
        } => {
            return joint_special(
                active_cdf(
                    family,
                    x[0].value(),
                    x[1].value(),
                    x[2].value(),
                    tail,
                    logarithmic,
                )?,
                x,
                score,
            )
        }
        SpecialFunction::LogSumExp => {
            let (a, m, t, u) = softmax_stats(x)?;
            if let Some(g) = score {
                softmax_scores(x, g, a, m, t, u)?;
            }
            return Ok(T::input(m + t.ln_1p(), x[a].tangent() + u));
        }
        SpecialFunction::LogDiffExp => {
            return joint_special(log_diff_exp(x[0].value(), x[1].value())?, x, score)
        }
        SpecialFunction::LogMix => {
            return joint_special(log_mix(x[0].value(), x[1].value(), x[2].value())?, x, score)
        }
        SpecialFunction::OwensT => {
            return joint_special(owens_t(x[0].value(), x[1].value())?, x, score)
        }
        _ => {}
    }
    if let SpecialFunction::PointDensity(family) = function {
        let e = point_density(family, x[0].value(), x[1].value(), x[2].value())?;
        let d = [x[0].tangent(), x[1].tangent(), x[2].tangent()];
        let h = e.hvp(d)?;
        if let Some(g) = score {
            for i in 0..3 {
                g[i] = T::input(e.gradient[i], h[i]);
            }
            check(g)?;
        }
        Ok(T::input(
            e.value,
            e.gradient[0] * d[0] + e.gradient[1] * d[1] + e.gradient[2] * d[2],
        ))
    } else {
        let e = function.scalar_jet(x[0].value())?;
        let d = x[0].tangent();
        if let Some(g) = score {
            g[0] = T::input(e.first, e.second * d);
            check(g)?;
        }
        Ok(T::input(e.value, e.first * d))
    }
}
impl<T: Jet, D: FixedData> Evaluation<'_, T, D> {
    fn buffer_bytes(&self) -> usize {
        (self.primal.capacity()
            + self.adjoint.capacity()
            + self.scores.capacity()
            + self.gradient.capacity())
            * size_of::<T>()
    }
    /// Eager primal evaluation; unreachable reverse work is pruned. Failed
    /// calls publish no result, and all reused adjoints are reinitialized.
    fn evaluate(&mut self, inputs: &[f64], direction: Option<&[f64]>) -> Result<(T, &[T])> {
        if self.plan.output_shape != Shape::Scalar {
            return Err("scalar objective required");
        }
        self.forward(inputs, direction, true)?;
        let value = self.plan.output.get(&self.primal)[0];
        self.reverse(None)?;
        Ok((value, &self.gradient))
    }
    fn evaluate_seeded(&mut self, inputs: &[f64], seed: &[f64]) -> Result<()> {
        if seed.len() != self.plan.output.len {
            return Err("seed count mismatch");
        }
        check(seed)?;
        self.forward(inputs, None, true)?;
        self.reverse(Some(seed))
    }
    fn forward(&mut self, inputs: &[f64], direction: Option<&[f64]>, reverse: bool) -> Result<()> {
        let p = self.plan;
        let primal_only = !reverse && direction.is_none();
        if inputs.len() != p.stats.input_elements {
            return Err("input count mismatch");
        }
        check_backend(self.backend, inputs)?;
        if let Some(d) = direction {
            if d.len() != p.stats.gradient_elements {
                return Err("direction count mismatch");
            }
            check(d)?;
        }
        let mut cursor = 0;
        let mut tangent_cursor = 0;
        for i in &p.inputs {
            let d = direction.filter(|_| i.active);
            for (j, o) in i.primal.get_mut(&mut self.primal).iter_mut().enumerate() {
                *o = T::input(inputs[cursor + j], d.map_or(0., |d| d[tangent_cursor + j]));
                if T::NARROW_INPUT && !o.finite() {
                    return Err("input outside binary32 finite domain");
                }
            }
            cursor += i.primal.len;
            if i.active {
                tangent_cursor += i.primal.len;
            }
        }
        for s in &p.forward {
            let (left, out, right) = regions(&mut self.primal, s.dst);
            let src = |r| source(left, right, s.dst, r);
            match s.kind {
                Kind::Constant(r) => {
                    for (o, &x) in out.iter_mut().zip(r.get(self.data)) {
                        *o = T::c(x.into());
                    }
                }
                Kind::Add | Kind::Sub | Kind::Mul => {
                    let (x, y) = (src(s.a), src(s.b));
                    match s.kind {
                        Kind::Add => T::forward_lanes::<{ simd::ADD }>(self.backend, out, x, y, T::c(0.), primal_only),
                        Kind::Sub => T::forward_lanes::<{ simd::SUB }>(self.backend, out, x, y, T::c(0.), primal_only),
                        _ => T::forward_lanes::<{ simd::MUL }>(self.backend, out, x, y, T::c(0.), primal_only),
                    }
                }
                Kind::Scale => {
                    let w = src(s.a)[0];
                    let x = src(s.b);
                    T::forward_lanes::<{ simd::SCALE }>(self.backend, out, x, x, w, primal_only);
                }
                Kind::Softmax => {
                    softmax(src(s.a), out)?;
                }
                Kind::Sum => {
                    out[0] = if primal_only {
                        src(s.a).iter().copied().fold(T::c(-0.0), T::primal_plus)
                    } else {
                        src(s.a).iter().copied().fold(T::c(-0.0), |a, b| a + b)
                    }
                }
                Kind::Norm => {
                    let x = src(s.a);
                    out[0] = T::c(-0.5) * dot(x, x);
                }
                Kind::MatVec(m) => {
                    let x = src(s.a);
                    let matrix = m.get(self.data);
                    width_dispatch!(x.len(), fixed_matvec(out, matrix, x), {
                        for (o, row) in out.iter_mut().zip(matrix.chunks_exact(x.len())) {
                            *o = row_dot(row, x);
                        }
                    });
                }
                Kind::Normal { matrix, y, score } => {
                    let x = src(s.a);
                    let mut sum = T::c(0.);
                    if let Some(g) = score {
                        let g = g.get_mut(&mut self.scores);
                        let matrix = matrix.get(self.data);
                        let y = y.get(self.data);
                        sum = width_dispatch!(
                            x.len(),
                            fixed_normal(self.backend, p.blocked_glm, matrix, y, x, g),
                            {
                                g.fill(T::c(0.));
                                let mut total = T::c(0.);
                                for (row, &yi) in matrix.chunks_exact(x.len()).zip(y) {
                                    let r = row_dot(row, x) - T::c(yi.into());
                                    total += r * r;
                                    row_axpy(g, row, -r);
                                }
                                total
                            }
                        );
                        check_backend(self.backend, g)?;
                    } else {
                        for (row, &yi) in matrix
                            .get(self.data)
                            .chunks_exact(x.len())
                            .zip(y.get(self.data))
                        {
                            let r = row_dot(row, x) - T::c(yi.into());
                            sum += r * r;
                        }
                    }
                    out[0] = T::c(-0.5) * sum;
                }
                Kind::FixedDensity {
                    density,
                    coordinates,
                    score,
                } => {
                    let g = score.map(|g| g.get_mut(&mut self.scores));
                    out[0] = fixed_density(density, coordinates, src(s.a), g)?;
                }
                Kind::Special { function, score } => {
                    let x = src(s.a);
                    // Do not request score or curvature storage in a forward-only
                    // call. Use a value-only kernel when this carrier provides one.
                    let v = if primal_only {
                        T::primal_special(function, x)
                    } else {
                        None
                    };
                    out[0] = match v {
                        Some(value) => value?,
                        None => {
                            let g = score.filter(|_| reverse).map(|g| g.get_mut(&mut self.scores));
                            special(function, x, g)?
                        }
                    };
                }
                Kind::GroupedGlm {
                    family,
                    matrix,
                    counts,
                    sums,
                    score,
                } => {
                    let g = score.map(|g| g.get_mut(&mut self.scores));
                    out[0] = grouped_glm(
                        family,
                        matrix.get(self.data),
                        counts.get(self.data),
                        sums.get(self.data),
                        src(s.a),
                        g,
                    )?;
                    if let Some(g) = score {
                        check_backend(self.backend, g.get(&self.scores))?;
                    }
                }
                Kind::Glm {
                    family,
                    matrix,
                    y,
                    score,
                } => {
                    let x = src(s.a);
                    let scale = if family == Family::NormalLogScale {
                        src(s.b)[0]
                    } else {
                        T::c(0.)
                    };
                    let inv = (-scale).exp();
                    if !inv.finite() || inv.value() <= 0. {
                        return Err("GLM scale outside finite domain");
                    }
                    let matrix = matrix.get(self.data);
                    let y = y.get(self.data);
                    if let Some(g) = score {
                        let g = g.get_mut(&mut self.scores);
                        out[0] = if family == Family::BernoulliLogit {
                            width_dispatch!(
                                x.len(),
                                fixed_bernoulli(
                                    self.backend,
                                    self.logit_kernel,
                                    p.blocked_logit,
                                    matrix,
                                    y,
                                    x,
                                    g
                                ),
                                { glm(family, matrix, y, x, scale, inv, Some(g))? }
                            )
                        } else {
                            width_dispatch!(
                                x.len(),
                                fixed_glm(
                                    self.backend,
                                    p.blocked_glm,
                                    family,
                                    matrix,
                                    y,
                                    x,
                                    scale,
                                    inv,
                                    g
                                ),
                                { glm(family, matrix, y, x, scale, inv, Some(g))? }
                            )
                        };
                        check_backend(self.backend, g)?;
                    } else {
                        out[0] = glm(family, matrix, y, x, scale, inv, None)?;
                    }
                }
            }
            check_backend(self.backend, out)?;
        }
        Ok(())
    }
    fn reverse(&mut self, seed: Option<&[f64]>) -> Result<()> {
        let p = self.plan;
        let mut next = 0;
        next = initialize_due(&mut self.adjoint, &p.init, next, p.stats.registers, T::c(0.))
            .ok_or("invalid adjoint initialization")?;
        if let Some(seed) = seed {
            // General seed uses the planner's full output adjoint span. The
            // scalar seed helper and its existing contract are unchanged.
            if let Some(span) = p.output_adj {
                if span.len != seed.len() {
                    return Err("invalid output adjoint seed width");
                }
                for (cell, &w) in span.get_mut(&mut self.adjoint).iter_mut().zip(seed) {
                    *cell = T::c(w);
                }
            }
        } else if !seed_adjoint(&mut self.adjoint, p.output_adj, T::c(1.)) {
            return Err("invalid output adjoint seed");
        }
        for b in &p.backward {
            next = initialize_due(&mut self.adjoint, &p.init, next, b.event, T::c(0.))
                .ok_or("invalid adjoint initialization")?;
            let s = b.step;
            // Output cotangent must be disjoint from destinations (inclusive
            // lifetimes). Process repeated operands twice, in argument order.
            for (arg, dst) in [(0, b.a), (1, b.b)] {
                let Some(dst) = dst else { continue };
                let (left, out, right) = regions(&mut self.adjoint, dst);
                let w = source(left, right, dst, b.w);
                match s.kind {
                    Kind::Add | Kind::Sub => {
                        let sign = if arg == 1 && matches!(s.kind, Kind::Sub) {
                            -1.
                        } else {
                            1.
                        };
                        T::lanes::<{ simd::AXPY }>(self.backend, out, w, w, T::c(sign));
                    }
                    Kind::Mul => {
                        let v = if arg == 0 { s.b } else { s.a }.get(&self.primal);
                        T::lanes::<{ simd::ACC_MUL }>(self.backend, out, w, v, T::c(0.));
                    }
                    Kind::Scale => {
                        if arg == 0 {
                            out[0] += dot(w, s.b.get(&self.primal));
                        } else {
                            T::lanes::<{ simd::AXPY }>(
                                self.backend,
                                out,
                                w,
                                w,
                                s.a.get(&self.primal)[0],
                            );
                        }
                    }
                    Kind::Softmax => {
                        softmax_pull(s.dst.get(&self.primal), w, out)?;
                    }
                    Kind::Sum => {
                        accumulate_broadcast(out, w[0]);
                    }
                    Kind::Norm => {
                        let x = s.a.get(&self.primal);
                        T::lanes::<{ simd::AXPY }>(self.backend, out, x, x, -w[0]);
                    }
                    Kind::MatVec(m) => {
                        let matrix = m.get(self.data);
                        width_dispatch!(out.len(), fixed_pull(out, matrix, w), {
                            for (&wi, row) in w.iter().zip(matrix.chunks_exact(out.len())) {
                                row_axpy(out, row, wi);
                            }
                        });
                    }
                    Kind::Special { function: SpecialFunction::Neg, score: Some(g) } => {
                        if let Some(result) = T::certified_negation_pull(out, w) {
                            result?;
                        } else {
                            axpy(out, g.get(&self.scores), w[0]);
                        }
                    }
                    Kind::Normal { score: Some(g), .. }
                    | Kind::FixedDensity { score: Some(g), .. }
                    | Kind::Special { score: Some(g), .. } => axpy(out, g.get(&self.scores), w[0]),
                    Kind::Glm { score: Some(g), .. } | Kind::GroupedGlm { score: Some(g), .. } => {
                        let g = g.get(&self.scores);
                        if arg == 0 {
                            axpy(out, &g[..out.len()], w[0]);
                        } else {
                            out[0] += w[0] * g[g.len() - 1];
                        }
                    }
                    _ => return Err("invalid reverse operation"),
                }
                check_backend(self.backend, out)?;
            }
        }
        if !export_gradient(&mut self.gradient, &self.adjoint, &p.inputs, T::c(0.)) {
            return Err("invalid gradient export");
        }
        Ok(())
    }
}
