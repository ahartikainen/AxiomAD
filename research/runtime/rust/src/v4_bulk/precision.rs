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
/// exposed for further folding or compression.
pub struct CompactPlan<D = f32> {
    plan: Plan,
    data: Vec<D>,
    report: StorageReport,
}
/// Automatically selected fixed-data storage. Computation precision is
/// chosen separately; selection does not certify end-to-end AD errors.
pub enum StoragePlan {
    Binary16(CompactPlan<Binary16>),
    BFloat16(CompactPlan<BFloat16>),
    Float32(CompactPlan),
    Float64(Plan),
}
/// Backward-compatible name for the lossless selection result.
pub type ExactStoragePlan = StoragePlan;

/// Per-element fixed-data perturbation tolerance, not a target, gradient,
/// HVP or posterior tolerance. Both numbers must be finite and nonnegative.
#[derive(Clone, Copy, Debug, Default)]
pub struct StorageTolerance {
    pub absolute: f64,
    pub relative: f64,
}
impl StorageTolerance {
    fn valid(self) -> bool {
        [self.absolute, self.relative]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)
    }
    /// Conservative word-wise admission under IEEE binary64 RNE and gradual
    /// underflow. Enclose subtraction outward and the nonnegative budget
    /// downward; never accept an uncertain rounded equality. Exact words
    /// (including the sign of zero) need no interval calculation.
    pub fn admits(self, original: f64, candidate: f64) -> bool {
        use super::optimize::{next_down, next_up};
        if !self.valid() || !original.is_finite() || !candidate.is_finite() {
            return false;
        }
        if original.to_bits() == candidate.to_bits() {
            return true;
        }
        if original == 0. {
            return false;
        }
        let error = (original - candidate).abs();
        let rel = self.relative * original.abs();
        if !error.is_finite() || !rel.is_finite() {
            return false;
        }
        let upper = next_up(error);
        let lower_rel = next_down(rel).max(0.);
        let lower = self.absolute + lower_rel;
        lower.is_finite() && upper.is_finite() && upper <= next_down(lower).max(0.)
    }
}
fn narrow32(x: f64) -> Option<f32> {
    let v = x as f32;
    v.is_finite().then_some(v)
}
fn exact<D: FixedData>(x: f64, narrow: fn(f64) -> Option<D>) -> bool {
    narrow(x).is_some_and(|v| v.into().to_bits() == x.to_bits())
}
impl Plan {
    fn check_compact_counts<D: FixedData>(&self, narrow: fn(f64) -> Option<D>) -> Result<()> {
        // Counts are part of the mathematical discrete data, not an
        // approximate storage quantity. Check both raw and grouped GLMs.
        for step in &self.forward {
            let exact_span = |s: Span| s.get(&self.data).iter().all(|&x| exact(x, narrow));
            match step.kind {
                Kind::Glm {
                    family: Family::PoissonLog | Family::BernoulliLogit,
                    y,
                    ..
                } if !exact_span(y) => {
                    return Err("discrete observations not exact in compact storage")
                }
                Kind::GroupedGlm { counts, sums, .. }
                    if !exact_span(counts) || !exact_span(sums) =>
                {
                    return Err("grouped counts not exact in compact storage");
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn into_compact<D: FixedData>(
        self,
        policy: StoragePolicy,
        narrow: fn(f64) -> Option<D>,
    ) -> Result<CompactPlan<D>> {
        if self.blocked_logit || self.blocked_glm {
            return Err("compact precision requires row-major plan");
        }
        self.check_compact_counts(narrow)?;
        let mut plan = self;
        let original = std::mem::take(&mut plan.data);
        let mut data = Vec::with_capacity(original.len());
        let mut report = StorageReport {
            elements: original.len(),
            ..StorageReport::default()
        };
        for x in original {
            let v = narrow(x).ok_or("fixed data outside compact finite domain")?;
            let widened: f64 = v.into();
            if widened.to_bits() != x.to_bits() {
                if policy == StoragePolicy::Exact {
                    return Err("inexact compact fixed data");
                }
                report.changed_elements += 1;
                if x != 0. && widened == 0. {
                    report.nonzero_to_zero += 1;
                }
                report.max_absolute_change = report.max_absolute_change.max((x - widened).abs());
            }
            data.push(v);
        }
        Ok(CompactPlan { plan, data, report })
    }
    /// Convert a prepared row-major plan's immutable data. This does not
    /// redo earlier graph optimizations in binary32. In particular a QR
    /// compression certificate for the original binary64 factor does not
    /// certify the narrowed factor against the original data.
    pub fn into_float32(self, policy: StoragePolicy) -> Result<CompactPlan> {
        self.into_compact(policy, narrow32)
    }
    /// Binary16 storage only, direct binary64-to-binary16 RNE.
    pub fn into_float16(self, policy: StoragePolicy) -> Result<CompactPlan<Binary16>> {
        self.into_compact(policy, Binary16::from_f64)
    }
    /// Bfloat16 storage only, direct binary64-to-bfloat16 RNE.
    pub fn into_bfloat16(self, policy: StoragePolicy) -> Result<CompactPlan<BFloat16>> {
        self.into_compact(policy, BFloat16::from_f64)
    }
    /// Choose the smallest storage width for which every fixed word
    /// round-trips exactly (including signed zero). Ties prefer binary16.
    /// No approximate policy or parameter narrowing is selected implicitly.
    pub fn into_smallest_exact(self) -> Result<ExactStoragePlan> {
        if self.blocked_logit || self.blocked_glm {
            return Err("exact storage selection requires row-major plan");
        }
        if self.data.iter().all(|&x| exact(x, Binary16::from_f64)) {
            Ok(ExactStoragePlan::Binary16(
                self.into_float16(StoragePolicy::Exact)?,
            ))
        } else if self.data.iter().all(|&x| exact(x, BFloat16::from_f64)) {
            Ok(ExactStoragePlan::BFloat16(
                self.into_bfloat16(StoragePolicy::Exact)?,
            ))
        } else if self.data.iter().all(|&x| exact(x, narrow32)) {
            Ok(ExactStoragePlan::Float32(
                self.into_float32(StoragePolicy::Exact)?,
            ))
        } else {
            Ok(ExactStoragePlan::Float64(self))
        }
    }
    /// Try the smallest storage format satisfying a conservative fixed-word
    /// absolute/relative tolerance. Counts remain exact. The original f64
    /// data are the fallback, so a failed candidate is never destructive.
    /// Prepared density statistics stay binary64 in metadata and are not
    /// quantized. No accuracy claim about evaluation outputs is implied.
    pub fn into_smallest_within(self, tolerance: StorageTolerance) -> Result<StoragePlan> {
        if !tolerance.valid() {
            return Err("invalid storage tolerance");
        }
        if self.blocked_logit || self.blocked_glm {
            return Err("storage selection requires row-major plan");
        }
        fn eligible<D: FixedData>(
            plan: &Plan,
            t: StorageTolerance,
            narrow: fn(f64) -> Option<D>,
        ) -> bool {
            plan.check_compact_counts(narrow).is_ok()
                && plan
                    .data
                    .iter()
                    .all(|&x| narrow(x).is_some_and(|v| t.admits(x, v.into())))
        }
        if eligible(&self, tolerance, Binary16::from_f64) {
            Ok(StoragePlan::Binary16(
                self.into_float16(StoragePolicy::Round)?,
            ))
        } else if eligible(&self, tolerance, BFloat16::from_f64) {
            Ok(StoragePlan::BFloat16(
                self.into_bfloat16(StoragePolicy::Round)?,
            ))
        } else if eligible(&self, tolerance, narrow32) {
            Ok(StoragePlan::Float32(
                self.into_float32(StoragePolicy::Round)?,
            ))
        } else {
            Ok(StoragePlan::Float64(self))
        }
    }
}
impl<D: FixedData> CompactPlan<D> {
    pub fn stats(&self) -> Stats {
        self.plan.stats()
    }
    pub fn metadata_bytes(&self) -> usize {
        self.plan.metadata_bytes()
    }
    pub fn constant_bytes(&self) -> usize {
        self.data.capacity() * size_of::<D>()
    }
    pub fn storage_report(&self) -> StorageReport {
        self.report
    }
    /// Pack after conversion. No duplicate data or per-call unpacking arena.
    /// Only active supported-width matrices are packed. The compact logit
    /// kernel uses the stable scalar library transcendental provider.
    pub fn with_blocked_logit(mut self) -> Self {
        if !self.plan.blocked_logit {
            pack_likelihoods(&self.plan.forward, &mut self.data, true);
            self.plan.blocked_logit = true;
        }
        self
    }
    /// Opt in to reassociated packed normal/Poisson reductions. On AVX2
    /// binary32 evaluation the lane arithmetic uses f32 and local likelihood
    /// reductions use f64 before rounding the local results back to f32.
    pub fn with_blocked_glm(mut self) -> Self {
        if !self.plan.blocked_glm {
            pack_likelihoods(&self.plan.forward, &mut self.data, false);
            self.plan.blocked_glm = true;
        }
        self
    }
    fn engine<T: Jet>(&self, backend: AdmittedBackend) -> Evaluation<'_, T, D> {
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
    /// Binary32 storage widening (if necessary), arithmetic and adjoints.
    /// Inputs use the usual f64 interface and are narrowed before execution.
    /// Packed AVX2 likelihoods use local wide reductions; general graph
    /// arithmetic and returned values remain binary32.
    pub fn workspace32(&self, backend: SimdBackend) -> Result<Float32Workspace<'_, D>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(Float32Workspace(self.engine(b)))
    }
    /// Compact fixed data, widened exactly on load; all arithmetic,
    /// parameters, accumulation and adjoints remain binary64.
    pub fn workspace64(&self, backend: SimdBackend) -> Result<CompactWorkspace64<'_, D>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(CompactWorkspace64(self.engine(b)))
    }
    pub fn mixed32(&self) -> Float32MixedWorkspace<'_, D> {
        self.mixed32_with_backend(SimdBackend::Scalar)
            .expect("scalar available")
    }
    pub fn mixed64(&self) -> CompactMixed64<'_, D> {
        self.mixed64_with_backend(SimdBackend::Scalar)
            .expect("scalar available")
    }
    pub fn mixed32_with_backend(
        &self,
        backend: SimdBackend,
    ) -> Result<Float32MixedWorkspace<'_, D>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(Float32MixedWorkspace {
            engine: self.engine(b),
            gradient: vec![0.; self.stats().gradient_elements],
            product: vec![0.; self.stats().gradient_elements],
        })
    }
    pub fn mixed64_with_backend(&self, backend: SimdBackend) -> Result<CompactMixed64<'_, D>> {
        let b = AdmittedBackend::new(backend).ok_or("SIMD backend unavailable")?;
        Ok(CompactMixed64 {
            engine: self.engine(b),
            gradient: vec![0.; self.stats().gradient_elements],
            product: vec![0.; self.stats().gradient_elements],
        })
    }
}
pub struct Float32Workspace<'a, D = f32>(Evaluation<'a, f32, D>);
pub struct CompactWorkspace64<'a, D = f32>(Evaluation<'a, f64, D>);
impl<D: FixedData> Float32Workspace<'_, D> {
    pub fn buffer_bytes(&self) -> usize {
        self.0.buffer_bytes()
    }
    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f32, &[f32])> {
        self.0.evaluate(inputs, None)
    }
}
impl<D: FixedData> CompactWorkspace64<'_, D> {
    pub fn buffer_bytes(&self) -> usize {
        self.0.buffer_bytes()
    }
    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f64, &[f64])> {
        self.0.evaluate(inputs, None)
    }
}
pub struct Float32MixedWorkspace<'a, D = f32> {
    engine: Evaluation<'a, Dual32, D>,
    gradient: Vec<f32>,
    product: Vec<f32>,
}
pub struct CompactMixed64<'a, D = f32> {
    engine: Evaluation<'a, Dual, D>,
    gradient: Vec<f64>,
    product: Vec<f64>,
}
macro_rules! mixed_impl {
    ($name:ident,$f:ty) => {
        impl<D: FixedData> $name<'_, D> {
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
pub(super) fn bernoulli32(eta: f32, y: f64) -> (f32, f32, f32) {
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
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    const DIRECTIONAL: bool = true;
    fn tangent(self) -> f64 {
        self.d.into()
    }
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
impl_scalar_arithmetic!(Dual32, |x: Dual32| -x);
impl Add for Dual32 {
    type Output = Self;
    #[inline]
    fn add(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_add((self.v, self.d), (b.v, b.d));
        Self { v, d }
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
        let (v, d) = crate::native_guards::jet_sub((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Mul for Dual32 {
    type Output = Self;
    #[inline]
    fn mul(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_mul((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Div for Dual32 {
    type Output = Self;
    #[inline]
    fn div(self, b: Self) -> Self {
        let (v, d) = crate::native_guards::jet_div((self.v, self.d), (b.v, b.d));
        Self { v, d }
    }
}
impl Neg for Dual32 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        let (v, d) = crate::native_guards::jet_neg((self.v, self.d));
        Self { v, d }
    }
}
