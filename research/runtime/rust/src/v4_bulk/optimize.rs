//! Opt-in graph rewrites. The baseline graph is admitted first. Rewrites
//! preserve exact-real semantics (subject to the local certificates for QR),
//! not the order of floating-point reductions or all exceptional outcomes.
use super::{Family, Input, Op, Plan, Result, Shape};

#[derive(Clone, Copy, Debug)]
pub struct OptimizationOptions {
    pub fuse_fixed_normal: bool,
    /// Maximum absolute error allowed in EACH entry of [X,y]^T[X,y].
    /// None disables QR. This is a fixed-data error budget, NOT an output
    /// tolerance. It does not cover subsequent arithmetic or graph composition.
    pub normal_gram_tolerance: Option<f64>,
}
impl Default for OptimizationOptions {
    fn default() -> Self {
        Self {
            fuse_fixed_normal: true,
            normal_gram_tolerance: None,
        }
    }
}
/// Diagnostic snapshot of the factor actually supplied to the new plan.
/// The snapshot can be independently checked against the original data.
#[derive(Clone, Debug)]
pub struct FactorData {
    pub matrix: Vec<f64>,
    pub y: Vec<f64>,
}
#[derive(Clone, Debug)]
pub struct CompressionAttempt {
    pub register: usize,
    pub original_rows: usize,
    pub factor_rows: usize,
    pub max_gram_error: Option<f64>,
    pub accepted: bool,
    pub reason: Option<&'static str>,
    pub factor: Option<FactorData>,
}
#[derive(Clone, Debug, Default)]
pub struct OptimizationReport {
    pub fused_normals: usize,
    pub removed_registers: usize,
    /// Immutable constant-origin operations evaluated during preparation.
    pub folded_fixed_ops: usize,
    pub fixed_data_removed_registers: usize,
    /// Folding could not be admitted; the pre-fold schedule is retained.
    pub fixed_data_fell_back: bool,
    pub compression: Vec<CompressionAttempt>,
    /// True if the rewritten graph could not be admitted and the original
    /// plan was returned. No attempted optimization is active in that case.
    pub fell_back: bool,
}

/// Factorization of the augmented data [X,y], retaining the complete
/// residual (including the last row, which can have zero design entries).
struct Factor {
    matrix: Vec<f64>,
    y: Vec<f64>,
    missing_count: [f64; 1],
    max_error: f64,
}

// Rust 1.85-compatible adjacent-float functions. Nonfinite interval bounds
// are rejected; signed zero and subnormal neighbors are explicit.
pub(super) fn next_up(x: f64) -> f64 {
    if x == 0.0 {
        f64::from_bits(1)
    } else if x > 0.0 {
        f64::from_bits(x.to_bits() + 1)
    } else {
        f64::from_bits(x.to_bits() - 1)
    }
}
pub(super) fn next_down(x: f64) -> f64 {
    -next_up(-x)
}
#[derive(Clone, Copy)]
struct Interval {
    lo: f64,
    hi: f64,
}
impl Interval {
    const ZERO: Self = Self { lo: 0., hi: 0. };
    fn outward(lo: f64, hi: f64) -> Result<Self> {
        if !lo.is_finite() || !hi.is_finite() {
            return Err("nonfinite certificate arithmetic");
        }
        let lo = next_down(lo);
        let hi = next_up(hi);
        if !lo.is_finite() || !hi.is_finite() {
            return Err("nonfinite certificate enclosure");
        }
        Ok(Self { lo, hi })
    }
    fn product(a: f64, b: f64) -> Result<Self> {
        if a == 0. || b == 0. {
            Ok(Self::ZERO)
        } else {
            let p = a * b;
            Self::outward(p, p)
        }
    }
    fn add(self, b: Self) -> Result<Self> {
        if b.lo == 0. && b.hi == 0. {
            Ok(self)
        } else if self.lo == 0. && self.hi == 0. {
            Ok(b)
        } else {
            Self::outward(self.lo + b.lo, self.hi + b.hi)
        }
    }
    fn distance(self, b: Self) -> Result<f64> {
        if self.lo == self.hi && self.lo == b.lo && b.lo == b.hi {
            return Ok(0.);
        }
        let d = Self::outward(self.lo - b.hi, self.hi - b.lo)?;
        Ok(d.lo.abs().max(d.hi.abs()))
    }
}
fn gram_entry(matrix: &[f64], y: &[f64], p: usize, j: usize, k: usize) -> Result<Interval> {
    matrix
        .chunks_exact(p)
        .zip(y)
        .try_fold(Interval::ZERO, |s, (row, &yi)| {
            let get = |a| if a == p { yi } else { row[a] };
            s.add(Interval::product(get(j), get(k))?)
        })
}

/// Preparation-only streaming Givens QR; O(n p^2) time, O(p^2) scratch.
/// The independently accumulated outward Gram intervals compare the actual
/// represented source and factor, not the QR algorithm's claimed accuracy.
/// The interval arithmetic itself relies on ordinary binary64 RNE operations
/// with gradual underflow. Its native correspondence is not yet proven.
fn factor(matrix: &[f64], y: &[f64], rows: usize) -> Result<Factor> {
    let p = matrix.len() / rows;
    let width = p + 1;
    // Avoid quadratic work/storage on wide or short data. This limit is
    // independent of the runtime's logical-element limit.
    if rows <= width || width > 33 || rows.saturating_mul(width * width) > 20_000_000 {
        return Err("QR size or work limit");
    }
    let mut r = vec![0.; width * width];
    let mut work = vec![0.; width];
    for (row, &yi) in matrix.chunks_exact(p).zip(y) {
        work[..p].copy_from_slice(row);
        work[p] = yi;
        for j in 0..width {
            let a: f64 = r[j * width + j];
            let b = work[j];
            if b == 0. {
                continue;
            }
            let h = a.hypot(b);
            if !h.is_finite() || h == 0. {
                return Err("nonfinite QR rotation");
            }
            let c = a / h;
            let s = b / h;
            r[j * width + j] = h;
            for k in j + 1..width {
                let a = r[j * width + k];
                let b = work[k];
                r[j * width + k] = c * a + s * b;
                work[k] = -s * a + c * b;
            }
        }
    }
    if !r.iter().all(|v| v.is_finite()) {
        return Err("nonfinite QR factor");
    }
    let mut x = Vec::with_capacity(width * p);
    let mut z = Vec::with_capacity(width);
    for row in r.chunks_exact(width) {
        x.extend_from_slice(&row[..p]);
        z.push(row[p]);
    }
    let mut max_error: f64 = 0.;
    for j in 0..width {
        for k in j..width {
            let a = gram_entry(matrix, y, p, j, k)?;
            let b = gram_entry(&x, &z, p, j, k)?;
            max_error = max_error.max(a.distance(b)?);
        }
    }
    Ok(Factor {
        matrix: x,
        y: z,
        missing_count: [(rows - width) as f64],
        max_error,
    })
}

pub(super) fn remap<'a>(op: Op<'a>, map: &[Option<usize>]) -> Result<Op<'a>> {
    let m = |i: usize| map[i].ok_or("invalid rewrite reference");
    Ok(match op {
        Op::Constant(..) => op,
        Op::Add(a, b) => Op::Add(m(a)?, m(b)?),
        Op::Sub(a, b) => Op::Sub(m(a)?, m(b)?),
        Op::Mul(a, b) => Op::Mul(m(a)?, m(b)?),
        Op::Scale(a, b) => Op::Scale(m(a)?, m(b)?),
        Op::Sum(a) => Op::Sum(m(a)?),
        Op::Softmax(a) => Op::Softmax(m(a)?),
        Op::NegHalfSquaredNorm(a) => Op::NegHalfSquaredNorm(m(a)?),
        Op::MatVec {
            input,
            rows,
            matrix,
        } => Op::MatVec {
            input: m(input)?,
            rows,
            matrix,
        },
        Op::FixedNormal {
            input,
            rows,
            matrix,
            y,
        } => Op::FixedNormal {
            input: m(input)?,
            rows,
            matrix,
            y,
        },
        Op::FixedDensity {
            input,
            density,
            coordinates,
        } => Op::FixedDensity {
            input: m(input)?,
            density,
            coordinates,
        },
        Op::Special { input, function } => Op::Special {
            input: m(input)?,
            function,
        },
        Op::Glm {
            family,
            input,
            log_scale,
            rows,
            matrix,
            y,
        } => Op::Glm {
            family,
            input: m(input)?,
            log_scale: log_scale.map(m).transpose()?,
            rows,
            matrix,
            y,
        },
    })
}
fn fold_admitted(
    inputs: &[Input],
    ops: &[Op<'_>],
    output: usize,
    reuse: bool,
    baseline: Plan,
    report: &mut OptimizationReport,
) -> Plan {
    match super::fold::fold(inputs, ops, output, reuse) {
        Ok(Some((plan, folded, removed))) => {
            report.folded_fixed_ops = folded;
            report.fixed_data_removed_registers = removed;
            plan
        }
        Ok(None) => baseline,
        Err(_) => {
            report.fixed_data_fell_back = true;
            baseline
        }
    }
}
impl Plan {
    /// Opt-in rewrites of an already valid source DAG. Only single-use
    /// MatVec/constant/Sub/Norm regions are fused; shared or exported
    /// intermediates are not removed. Compression compares fixed data only.
    /// Immutable finite constant-origin subgraphs are folded after fusion
    /// and compression. Calling `prepare` retains the original schedule.
    pub fn prepare_optimized(
        inputs: &[Input],
        ops: &[Op<'_>],
        output: usize,
        reuse: bool,
        options: OptimizationOptions,
    ) -> Result<(Self, OptimizationReport)> {
        if options
            .normal_gram_tolerance
            .is_some_and(|x| !x.is_finite() || x < 0.)
        {
            return Err("invalid Gram tolerance");
        }
        let baseline = Self::prepare(inputs, ops, output, reuse)?;
        let mut report = OptimizationReport::default();
        let n = inputs.len();
        let mut uses = vec![0usize; n + ops.len()];
        uses[output] += 1;
        for op in ops {
            for a in op.args().into_iter().flatten() {
                uses[a] += 1;
            }
        }
        let mut replacement = ops.to_vec();
        let mut skip = vec![false; ops.len()];
        let get = |r: usize| r.checked_sub(n).and_then(|i| ops.get(i)).copied();
        if options.fuse_fixed_normal {
            for (i, &op) in ops.iter().enumerate() {
                let Op::NegHalfSquaredNorm(s) = op else {
                    continue;
                };
                let Some(Op::Sub(a, b)) = get(s) else {
                    continue;
                };
                // Match both residual signs. In exact arithmetic their norms
                // and all derivatives coincide, not necessarily their FP traces.
                let matched = match (get(a), get(b)) {
                    (
                        Some(Op::MatVec {
                            input,
                            rows,
                            matrix,
                        }),
                        Some(Op::Constant(Shape::Vector(_), y)),
                    )
                    | (
                        Some(Op::Constant(Shape::Vector(_), y)),
                        Some(Op::MatVec {
                            input,
                            rows,
                            matrix,
                        }),
                    ) => Some((input, rows, matrix, y)),
                    _ => None,
                };
                let Some((input, rows, matrix, y)) = matched else {
                    continue;
                };
                if [s, a, b].iter().any(|&r| uses[r] != 1 || skip[r - n]) {
                    continue;
                }
                replacement[i] = Op::FixedNormal {
                    input,
                    rows,
                    matrix,
                    y,
                };
                for r in [s, a, b] {
                    skip[r - n] = true;
                }
                report.fused_normals += 1;
                report.removed_registers += 3;
            }
        }
        let mut factors: Vec<Option<Factor>> = (0..ops.len()).map(|_| None).collect();
        if let Some(tol) = options.normal_gram_tolerance {
            for (i, &op) in replacement.iter().enumerate() {
                let (rows, matrix, y) = match op {
                    Op::FixedNormal {
                        rows, matrix, y, ..
                    }
                    | Op::Glm {
                        family: Family::NormalLogScale,
                        rows,
                        matrix,
                        y,
                        ..
                    } => (rows, matrix, y),
                    _ => continue,
                };
                let mut attempt = CompressionAttempt {
                    register: n + i,
                    original_rows: rows,
                    factor_rows: matrix.len() / rows + 1,
                    max_gram_error: None,
                    accepted: false,
                    reason: None,
                    factor: None,
                };
                match factor(matrix, y, rows) {
                    Ok(f) => {
                        attempt.max_gram_error = Some(f.max_error);
                        if f.max_error <= tol {
                            attempt.accepted = true;
                            attempt.factor = Some(FactorData {
                                matrix: f.matrix.clone(),
                                y: f.y.clone(),
                            });
                            factors[i] = Some(f);
                        } else {
                            attempt.reason = Some("Gram error exceeds tolerance");
                        }
                    }
                    Err(e) => attempt.reason = Some(e),
                }
                report.compression.push(attempt);
            }
        }
        if report.fused_normals == 0 && !report.compression.iter().any(|c| c.accepted) {
            let plan = fold_admitted(inputs, ops, output, reuse, baseline, &mut report);
            return Ok((plan, report));
        }
        let mut rewrite = || -> Result<Self> {
            let mut map: Vec<_> = (0..n).map(Some).collect();
            let mut rewritten = Vec::new();
            for (i, &op) in replacement.iter().enumerate() {
                if skip[i] {
                    map.push(None);
                    continue;
                }
                let op = remap(op, &map)?;
                let r = n + rewritten.len();
                if let Some(f) = &factors[i] {
                    match op {
                        Op::FixedNormal { input, .. } => {
                            rewritten.push(Op::FixedNormal {
                                input,
                                rows: f.y.len(),
                                matrix: &f.matrix,
                                y: &f.y,
                            });
                            map.push(Some(r));
                        }
                        Op::Glm {
                            family: Family::NormalLogScale,
                            input,
                            log_scale: Some(s),
                            ..
                        } => {
                            rewritten.push(Op::Glm {
                                family: Family::NormalLogScale,
                                input,
                                log_scale: Some(s),
                                rows: f.y.len(),
                                matrix: &f.matrix,
                                y: &f.y,
                            });
                            // QR changes the residual row count, not the number
                            // of original log-scale normalizer terms.
                            rewritten.push(Op::Constant(Shape::Scalar, &f.missing_count));
                            rewritten.push(Op::Scale(r + 1, s));
                            rewritten.push(Op::Sub(r, r + 2));
                            map.push(Some(r + 3));
                        }
                        _ => return Err("invalid compression candidate"),
                    }
                } else {
                    rewritten.push(op);
                    map.push(Some(r));
                }
            }
            let output = map[output].ok_or("removed output")?;
            let plan = Self::prepare(inputs, &rewritten, output, reuse)?;
            Ok(fold_admitted(
                inputs,
                &rewritten,
                output,
                reuse,
                plan,
                &mut report,
            ))
        };
        match rewrite() {
            Ok(plan) => Ok((plan, report)),
            Err(_) => {
                report.fell_back = true;
                report.fused_normals = 0;
                report.removed_registers = 0;
                for c in &mut report.compression {
                    if c.accepted {
                        c.accepted = false;
                        c.factor = None;
                        c.reason = Some("rewritten graph not admitted");
                    }
                }
                Ok((baseline, report))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn outward_handles_zero_subnormal_and_overflow() {
        let tiny = f64::from_bits(1);
        assert_eq!(next_up(-tiny), -0.0);
        assert_eq!(next_down(tiny), 0.0);
        assert_eq!(next_up(-0.0), tiny);
        assert_eq!(next_down(0.0), -tiny);
        let p = Interval::product(tiny, 0.5).unwrap();
        assert_eq!(p.lo, -tiny);
        assert_eq!(p.hi, tiny);
        assert!(Interval::product(f64::MAX, 2.).is_err());
        assert!(Interval::product(f64::MAX, 1.).is_err());
    }
    #[test]
    fn exact_zero_factor_and_degenerate_design() {
        let f = factor(&[0.; 16], &[0.; 8], 8).unwrap();
        assert_eq!(f.max_error, 0.);
        assert_eq!(f.y, vec![0.; 3]);
        assert!(factor(&[f64::MAX; 8], &[1.; 8], 8).is_err());
    }
}
