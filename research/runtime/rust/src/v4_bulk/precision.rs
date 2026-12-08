//! Explicit precision modes for a previously admitted row-major graph.
//! Narrowing data or parameters is a numerical approximation, not an AD
//! transformation preserving the original real model exactly.
use super::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StoragePolicy {
    /// Reject any changed value (including the sign of zero).
    #[default]
    Exact,
    /// Permit finite RNE narrowing, including underflow. Counts remain exact.
    Round,
}
#[derive(Clone, Copy, Debug, Default)]
pub struct StorageReport {
    pub elements: usize,
    pub changed_elements: usize,
    pub nonzero_to_zero: usize,
    /// Observed absolute differences, not an end-to-end certified bound.
    pub max_absolute_change: f64,
}
/// Owns the original schedule and a single compact fixed-data allocation.
/// No binary64 numerical copy is retained. The plan is intentionally not
/// exposed for further folding, compression, or binary64-only packing.
pub struct CompactPlan {
    plan: Plan,
    data: Vec<f32>,
    report: StorageReport,
}
fn narrow_exact(x: f64) -> bool {
    f64::from(x as f32).to_bits() == x.to_bits()
}
impl Plan {
    /// Convert a prepared row-major plan's immutable data. This does not
    /// redo earlier graph optimizations in binary32. In particular a QR
    /// compression certificate for the original binary64 factor does not
    /// certify the narrowed factor against the original data.
    pub fn into_float32(self, policy: StoragePolicy) -> Result<CompactPlan> {
        if self.blocked_logit || self.blocked_glm {
            return Err("compact precision requires row-major plan");
        }
        // Counts are part of the mathematical discrete data, not an
        // approximate storage quantity. Check both raw and grouped GLMs.
        for step in &self.forward {
            let exact = |s: Span| s.get(&self.data).iter().all(|&x| narrow_exact(x));
            match step.kind {
                Kind::Glm {
                    family: Family::PoissonLog | Family::BernoulliLogit,
                    y,
                    ..
                } if !exact(y) => return Err("discrete observations not exact in binary32"),
                Kind::GroupedGlm { counts, sums, .. } if !exact(counts) || !exact(sums) => {
                    return Err("grouped counts not exact in binary32");
                }
                _ => {}
            }
        }
        let mut plan = self;
        let original = std::mem::take(&mut plan.data);
        let mut data = Vec::with_capacity(original.len());
        let mut report = StorageReport {
            elements: original.len(),
            ..StorageReport::default()
        };
        for x in original {
            let v = x as f32;
            if !v.is_finite() {
                return Err("fixed data outside binary32 finite domain");
            }
            if !narrow_exact(x) {
                if policy == StoragePolicy::Exact {
                    return Err("inexact binary32 fixed data");
                }
                report.changed_elements += 1;
                if x != 0. && v == 0. {
                    report.nonzero_to_zero += 1;
                }
                report.max_absolute_change =
                    report.max_absolute_change.max((x - f64::from(v)).abs());
            }
            data.push(v);
        }
        Ok(CompactPlan { plan, data, report })
    }
}
impl CompactPlan {
    pub fn stats(&self) -> Stats {
        self.plan.stats()
    }
    pub fn metadata_bytes(&self) -> usize {
        self.plan.metadata_bytes()
    }
    pub fn constant_bytes(&self) -> usize {
        self.data.capacity() * size_of::<f32>()
    }
    pub fn storage_report(&self) -> StorageReport {
        self.report
    }
    fn engine<T: Jet>(&self, backend: AdmittedBackend) -> Evaluation<'_, T, f32> {
        let s = self.stats();
        Evaluation {
            plan: &self.plan,
            data: &self.data,
            backend,
            logit_kernel: LogitKernel::Reference,
            primal: vec![T::c(0.); s.primal_slots],
            adjoint: vec![T::c(0.); s.adjoint_slots],
            scores: vec![T::c(0.); s.score_slots],
            gradient: vec![T::c(0.); s.gradient_elements],
        }
    }
    /// Binary32 storage, arithmetic and accumulation. Inputs use the usual
    /// f64 interface and are narrowed before execution (overflow rejects).
    pub fn workspace32(&self, backend: SimdBackend) -> Result<Float32Workspace<'_>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(Float32Workspace(self.engine(b)))
    }
    /// Binary32 fixed data, widened exactly on load; all arithmetic,
    /// parameters, accumulation and adjoints remain binary64.
    pub fn workspace64(&self, backend: SimdBackend) -> Result<CompactWorkspace64<'_>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(CompactWorkspace64(self.engine(b)))
    }
    pub fn mixed32(&self) -> Float32MixedWorkspace<'_> {
        Float32MixedWorkspace {
            engine: self.engine(AdmittedBackend::SCALAR),
            gradient: vec![0.; self.stats().gradient_elements],
            product: vec![0.; self.stats().gradient_elements],
        }
    }
    pub fn mixed64(&self) -> CompactMixed64<'_> {
        CompactMixed64 {
            engine: self.engine(AdmittedBackend::SCALAR),
            gradient: vec![0.; self.stats().gradient_elements],
            product: vec![0.; self.stats().gradient_elements],
        }
    }
}
pub struct Float32Workspace<'a>(Evaluation<'a, f32, f32>);
pub struct CompactWorkspace64<'a>(Evaluation<'a, f64, f32>);
impl Float32Workspace<'_> {
    pub fn buffer_bytes(&self) -> usize {
        self.0.buffer_bytes()
    }
    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f32, &[f32])> {
        self.0.evaluate(inputs, None)
    }
}
impl CompactWorkspace64<'_> {
    pub fn buffer_bytes(&self) -> usize {
        self.0.buffer_bytes()
    }
    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f64, &[f64])> {
        self.0.evaluate(inputs, None)
    }
}
pub struct Float32MixedWorkspace<'a> {
    engine: Evaluation<'a, Dual32, f32>,
    gradient: Vec<f32>,
    product: Vec<f32>,
}
pub struct CompactMixed64<'a> {
    engine: Evaluation<'a, Dual, f32>,
    gradient: Vec<f64>,
    product: Vec<f64>,
}
macro_rules! mixed_impl {
    ($name:ident,$f:ty) => {
        impl $name<'_> {
            pub fn buffer_bytes(&self) -> usize {
                self.engine.buffer_bytes()
                    + (self.gradient.capacity() + self.product.capacity()) * size_of::<$f>()
            }
            pub fn hvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<($f, &[$f], &[$f])> {
                let (v, g) = self.engine.evaluate(inputs, Some(direction))?;
                for (i, d) in g.iter().enumerate() {
                    self.gradient[i] = d.v;
                    self.product[i] = d.d;
                }
                Ok((v.v, &self.gradient, &self.product))
            }
        }
    };
}
mixed_impl!(Float32MixedWorkspace, f32);
mixed_impl!(CompactMixed64, f64);

#[inline]
fn bernoulli32(eta: f32, y: f64) -> (f32, f32, f32) {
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
#[inline]
fn grouped32(eta: f32, n: f64, k: f64) -> (f32, f32, f32) {
    let (n, k) = (n as f32, k as f32);
    let q = (-eta.abs()).exp();
    let inv = 1. / (1. + q);
    let small = q * inv;
    let failures = n - k;
    let l = -n * q.ln_1p();
    let (v, s) = if eta >= 0. {
        (l - failures * eta, k * small - failures * inv)
    } else {
        (l + k * eta, k * inv - failures * small)
    };
    (v, s, -n * small * inv)
}
impl Jet for f32 {
    const NARROW_INPUT: bool = true;
    #[inline]
    fn c(v: f64) -> Self {
        v as f32
    }
    #[inline]
    fn input(v: f64, _: f64) -> Self {
        v as f32
    }
    #[inline]
    fn value(self) -> f64 {
        self.into()
    }
    #[inline]
    fn finite(self) -> bool {
        self.is_finite()
    }
    #[inline]
    fn exp(self) -> Self {
        f32::exp(self)
    }
    #[inline]
    fn finite_slice(b: AdmittedBackend, xs: &[Self]) -> bool {
        simd::finite32(b, xs)
    }
    #[inline]
    fn bernoulli(self, y: f64) -> (Self, Self) {
        let (v, s, _) = bernoulli32(self, y);
        (v, s)
    }
    #[inline]
    fn grouped_bernoulli(self, n: f64, k: f64) -> (Self, Self) {
        let (v, s, _) = grouped32(self, n, k);
        (v, s)
    }
    #[inline]
    fn lanes<const OP: u8>(b: AdmittedBackend, out: &mut [Self], a: &[Self], c: &[Self], w: Self) {
        simd::apply32::<OP>(b, out, a, c, w);
    }
}
#[derive(Clone, Copy)]
struct Dual32 {
    v: f32,
    d: f32,
}
impl Jet for Dual32 {
    const NARROW_INPUT: bool = true;
    #[inline]
    fn c(v: f64) -> Self {
        Self { v: v as f32, d: 0. }
    }
    #[inline]
    fn input(v: f64, d: f64) -> Self {
        Self {
            v: v as f32,
            d: d as f32,
        }
    }
    #[inline]
    fn value(self) -> f64 {
        self.v.into()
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
    fn bernoulli(self, y: f64) -> (Self, Self) {
        let (v, s, c) = bernoulli32(self.v, y);
        (
            Self { v, d: s * self.d },
            Self {
                v: s,
                d: c * self.d,
            },
        )
    }
    #[inline]
    fn grouped_bernoulli(self, n: f64, k: f64) -> (Self, Self) {
        let (v, s, c) = grouped32(self.v, n, k);
        (
            Self { v, d: s * self.d },
            Self {
                v: s,
                d: c * self.d,
            },
        )
    }
}
impl Add for Dual32 {
    type Output = Self;
    #[inline]
    fn add(self, b: Self) -> Self {
        Self {
            v: self.v + b.v,
            d: self.d + b.d,
        }
    }
}
impl AddAssign for Dual32 {
    #[inline]
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}
impl Sub for Dual32 {
    type Output = Self;
    #[inline]
    fn sub(self, b: Self) -> Self {
        Self {
            v: self.v - b.v,
            d: self.d - b.d,
        }
    }
}
impl Mul for Dual32 {
    type Output = Self;
    #[inline]
    fn mul(self, b: Self) -> Self {
        Self {
            v: self.v * b.v,
            d: self.d * b.v + self.v * b.d,
        }
    }
}
impl Div for Dual32 {
    type Output = Self;
    #[inline]
    fn div(self, b: Self) -> Self {
        let v = self.v / b.v;
        Self {
            v,
            d: (self.d - v * b.d) / b.v,
        }
    }
}
impl Neg for Dual32 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self {
            v: -self.v,
            d: -self.d,
        }
    }
}
