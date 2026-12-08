//! Experimental fixed-observation gamma and beta density kernels.
//!
//! Positive shape/rate parameters only; fixed sufficient statistics, analytic
//! gradients and HVPs. No system-specific lgamma dependency. The Stirling
//! approximations are independently tested, not yet certified by FloatSpec.

/// Restrict this experimental kernel to a tested finite parameter domain.
/// Both endpoints are included; log coordinates must map into the same box.
pub const MIN_PARAMETER: f64 = 1.0 / 1_048_576.0;
pub const MAX_PARAMETER: f64 = 1_048_576.0;
pub(crate) const HALF_LOG_TWO_PI: f64 = 0.918_938_533_204_672_7;
pub(crate) const STIRLING: [f64; 8] = [
    1.0 / 12.0,
    -1.0 / 360.0,
    1.0 / 1260.0,
    -1.0 / 1680.0,
    1.0 / 1188.0,
    -691.0 / 360_360.0,
    1.0 / 156.0,
    -3617.0 / 122_400.0,
];

pub type Result<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Density {
    /// Gamma(shape, rate), not shape/scale.
    GammaShapeRate,
    /// Beta(alpha, beta).
    BetaShapes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coordinates {
    Positive,
    Log,
    /// Add the Jacobian of the two positive transforms once, not per datum.
    LogWithJacobian,
}

#[derive(Clone, Copy, Debug)]
pub struct GammaJet {
    pub log_gamma: f64,
    pub digamma: f64,
    pub trigamma: f64,
}

/// Stirling correction and its first two derivatives at x >= 16.
#[inline]
pub(crate) fn correction(x: f64) -> GammaJet {
    let r = x.recip();
    let r2 = r * r;
    let mut l = 0.;
    let mut d = 0.;
    let mut h = 0.;
    for (i, &c) in STIRLING.iter().enumerate().rev() {
        let power = (2 * i + 1) as f64;
        l = l * r2 + c;
        d = d * r2 - power * c;
        h = h * r2 + power * (power + 1.) * c;
    }
    GammaJet {
        log_gamma: r * l,
        digamma: r2 * d,
        trigamma: r2 * r * h,
    }
}

#[inline]
fn gamma_jet_unchecked(mut x: f64) -> GammaJet {
    let mut l = 0.;
    let mut d = 0.;
    let mut h = 0.;
    while x < 16. {
        let r = x.recip();
        l -= x.ln();
        d -= r;
        h += r * r;
        x += 1.;
    }
    let c = correction(x);
    let r = x.recip();
    let log_x = x.ln();
    GammaJet {
        log_gamma: l + ((x - 0.5) * log_x - x + HALF_LOG_TWO_PI + c.log_gamma),
        digamma: d + (log_x - 0.5 * r + c.digamma),
        trigamma: h + (r + 0.5 * r * r + c.trigamma),
    }
}

/// Log Gamma and its first two mathematical derivatives, approximated in
/// binary64. The enlarged upper bound accommodates alpha + beta.
pub fn gamma_jet(x: f64) -> Result<GammaJet> {
    if !(MIN_PARAMETER..=2. * MAX_PARAMETER).contains(&x) {
        return Err("gamma jet outside experimental positive domain");
    }
    Ok(gamma_jet_unchecked(x))
}

/// Avoid subtracting three large log-gamma values in a beta normalizer.
/// Shift both arguments to >= 16 using the beta recurrence; then combine
/// the leading Stirling terms using log1p of the shape ratios.
pub(crate) fn log_beta_unchecked(mut a: f64, mut b: f64) -> f64 {
    let mut shift = 0.;
    while a < 16. {
        shift += (b / a).ln_1p();
        a += 1.;
    }
    while b < 16. {
        shift += (a / b).ln_1p();
        b += 1.;
    }
    shift - (a - 0.5) * (b / a).ln_1p() - (b - 0.5) * (a / b).ln_1p() - 0.5 * (a + b).ln()
        + HALF_LOG_TWO_PI
        + correction(a).log_gamma
        + correction(b).log_gamma
        - correction(a + b).log_gamma
}

/// Neumaier compensated summation during preparation only. Reject any
/// nonfinite statistic, even when individual observations are finite.
#[derive(Default)]
struct Sum {
    sum: f64,
    error: f64,
}
impl Sum {
    fn add(&mut self, x: f64) {
        let t = self.sum + x;
        self.error += if self.sum.abs() >= x.abs() {
            (self.sum - t) + x
        } else {
            (x - t) + self.sum
        };
        self.sum = t;
    }
    fn finish(self) -> Result<f64> {
        let v = self.sum + self.error;
        if v.is_finite() {
            Ok(v)
        } else {
            Err("nonfinite sufficient statistic")
        }
    }
}

/// Immutable sufficient statistics; no retained observations or allocation
/// during evaluation. All normalizers depending on parameters are included.
#[derive(Clone, Copy, Debug)]
pub struct PreparedDensity {
    family: Density,
    count: usize,
    log_sum: f64,
    second_sum: f64,
}

#[derive(Clone, Copy, Debug)]
pub struct Evaluation {
    pub value: f64,
    pub gradient: [f64; 2],
    /// Symmetric Hessian entries [H00, H01, H11] in the selected coordinates.
    pub curvature: [f64; 3],
}
impl Evaluation {
    pub fn hvp(&self, direction: [f64; 2]) -> Result<[f64; 2]> {
        let [aa, ab, bb] = self.curvature;
        let [u, v] = direction;
        let out = [aa * u + ab * v, ab * u + bb * v];
        if direction.iter().chain(&out).all(|x| x.is_finite()) {
            Ok(out)
        } else {
            Err("nonfinite HVP")
        }
    }
}

impl PreparedDensity {
    pub fn prepare(family: Density, observations: &[f64]) -> Result<Self> {
        if observations.is_empty() || observations.len() as u128 > (1u128 << 53) {
            return Err("invalid observation count");
        }
        let mut logs = Sum::default();
        let mut second = Sum::default();
        for &y in observations {
            if !y.is_finite() || y <= 0. || (family == Density::BetaShapes && y >= 1.) {
                return Err("observation outside open support");
            }
            logs.add(y.ln());
            second.add(match family {
                Density::GammaShapeRate => y,
                Density::BetaShapes => (-y).ln_1p(),
            });
        }
        Ok(Self {
            family,
            count: observations.len(),
            log_sum: logs.finish()?,
            second_sum: second.finish()?,
        })
    }

    pub fn count(&self) -> usize {
        self.count
    }

    pub fn statistics(&self) -> [f64; 2] {
        [self.log_sum, self.second_sum]
    }

    /// Compute the normalized log density, score, and analytic curvature.
    /// In log coordinates, derivatives are with respect to the supplied
    /// unconstrained values. This is not AD through rounded libm operations.
    pub fn evaluate(&self, parameters: [f64; 2], coordinates: Coordinates) -> Result<Evaluation> {
        if !parameters.iter().all(|x| x.is_finite()) {
            return Err("nonfinite parameters");
        }
        let positive = if coordinates == Coordinates::Positive {
            parameters
        } else {
            parameters.map(f64::exp)
        };
        let [a, b] = positive;
        if !positive
            .iter()
            .all(|x| (MIN_PARAMETER..=MAX_PARAMETER).contains(x))
        {
            return Err("parameters outside experimental positive domain");
        }
        let n = self.count as f64;
        let [s, t] = self.statistics();
        let ja = gamma_jet_unchecked(a);
        let mut e = match self.family {
            Density::GammaShapeRate => {
                let lb = if coordinates == Coordinates::Positive {
                    b.ln()
                } else {
                    parameters[1]
                };
                Evaluation {
                    value: n * (a * lb - ja.log_gamma) + (a - 1.) * s - b * t,
                    gradient: [n * (lb - ja.digamma) + s, n * (a / b) - t],
                    curvature: [-n * ja.trigamma, n / b, -n * (a / b) / b],
                }
            }
            Density::BetaShapes => {
                let jb = gamma_jet_unchecked(b);
                let jab = gamma_jet_unchecked(a + b);
                Evaluation {
                    value: -n * log_beta_unchecked(a, b) + (a - 1.) * s + (b - 1.) * t,
                    gradient: [
                        n * (jab.digamma - ja.digamma) + s,
                        n * (jab.digamma - jb.digamma) + t,
                    ],
                    curvature: [
                        n * (jab.trigamma - ja.trigamma),
                        n * jab.trigamma,
                        n * (jab.trigamma - jb.trigamma),
                    ],
                }
            }
        };
        if coordinates != Coordinates::Positive {
            let [ga, gb] = e.gradient;
            let [aa, ab, bb] = e.curvature;
            e.gradient = [a * ga, b * gb];
            e.curvature = [a * (a * aa + ga), a * b * ab, b * (b * bb + gb)];
            if self.family == Density::GammaShapeRate {
                // Avoid cancellation of the rate-score contribution.
                e.curvature[2] = -b * t;
                e.curvature[1] = n * a;
            }
            if coordinates == Coordinates::LogWithJacobian {
                e.value += parameters[0] + parameters[1];
                e.gradient[0] += 1.;
                e.gradient[1] += 1.;
            }
        }
        if std::iter::once(&e.value)
            .chain(&e.gradient)
            .chain(&e.curvature)
            .all(|x| x.is_finite())
        {
            Ok(e)
        } else {
            Err("nonfinite density evaluation")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(x: f64, y: f64, tol: f64) {
        assert!((x - y).abs() <= tol * (1. + y.abs()), "{x} vs {y}");
    }

    #[test]
    fn gamma_known_values_and_recurrence() {
        let x = gamma_jet(1.).unwrap();
        close(x.log_gamma, 0., 1e-14);
        close(x.digamma, -0.577_215_664_901_532_9, 1e-14);
        close(x.trigamma, std::f64::consts::PI.powi(2) / 6., 1e-14);
        for x in [MIN_PARAMETER, 0.001, 0.5, 1., 15.999, 16., 1000.] {
            let a = gamma_jet(x).unwrap();
            let b = gamma_jet(x + 1.).unwrap();
            close(b.log_gamma, a.log_gamma + x.ln(), 3e-14);
            close(a.digamma, b.digamma - 1. / x, 3e-14);
            close(a.trigamma, b.trigamma + 1. / (x * x), 3e-14);
        }
    }

    #[test]
    fn gamma_exponential_and_uniform_beta() {
        let g = PreparedDensity::prepare(Density::GammaShapeRate, &[1., 2., 3.]).unwrap();
        let e = g.evaluate([1., 2.], Coordinates::Positive).unwrap();
        close(e.value, 3. * 2f64.ln() - 12., 1e-14);
        close(e.gradient[1], -4.5, 1e-14);
        close(e.curvature[2], -0.75, 1e-14);
        let b = PreparedDensity::prepare(Density::BetaShapes, &[0.2, 0.5, 0.9]).unwrap();
        let e = b.evaluate([1., 1.], Coordinates::Positive).unwrap();
        close(e.value, 0., 1e-13);
        close(e.gradient[0], 3. + (0.2f64 * 0.5 * 0.9).ln(), 1e-13);
        close(e.curvature[0], -3., 1e-13);
    }

    #[test]
    fn analytic_curvature_matches_score_differences_and_jacobian() {
        for (f, y) in [
            (Density::GammaShapeRate, [0.2, 2., 3.]),
            (Density::BetaShapes, [0.2, 0.4, 0.8]),
        ] {
            let p = PreparedDensity::prepare(f, &y).unwrap();
            for c in [
                Coordinates::Positive,
                Coordinates::Log,
                Coordinates::LogWithJacobian,
            ] {
                for x in [[0.4, 0.9], [3.2, 0.2], [4., 5.]] {
                    let v = [0.3, -0.8];
                    let e = p.evaluate(x, c).unwrap();
                    let h = e.hvp(v).unwrap();
                    let plus = p
                        .evaluate([x[0] + 1e-5 * v[0], x[1] + 1e-5 * v[1]], c)
                        .unwrap();
                    let minus = p
                        .evaluate([x[0] - 1e-5 * v[0], x[1] - 1e-5 * v[1]], c)
                        .unwrap();
                    for i in 0..2 {
                        close(h[i], (plus.gradient[i] - minus.gradient[i]) / 2e-5, 2e-8);
                    }
                    close(
                        e.gradient[0] * v[0] + e.gradient[1] * v[1],
                        (plus.value - minus.value) / 2e-5,
                        2e-8,
                    );
                }
            }
            let plain = p.evaluate([0.3, -0.6], Coordinates::Log).unwrap();
            let jac = p
                .evaluate([0.3, -0.6], Coordinates::LogWithJacobian)
                .unwrap();
            assert_eq!(jac.curvature, plain.curvature);
            close(jac.value - plain.value, -0.3, 1e-14);
            assert_eq!(jac.gradient, plain.gradient.map(|v| v + 1.));
        }
    }

    #[test]
    fn domain_errors_do_not_mutate_plan() {
        assert!(PreparedDensity::prepare(Density::BetaShapes, &[1.]).is_err());
        assert!(PreparedDensity::prepare(Density::GammaShapeRate, &[0.]).is_err());
        assert!(PreparedDensity::prepare(Density::GammaShapeRate, &[f64::INFINITY]).is_err());
        assert!(PreparedDensity::prepare(Density::GammaShapeRate, &[f64::MAX; 2]).is_err());
        let p = PreparedDensity::prepare(Density::BetaShapes, &[0.4]).unwrap();
        let e = p.evaluate([1., 2.], Coordinates::Positive).unwrap();
        for x in [
            f64::NAN,
            f64::INFINITY,
            -1.,
            0.,
            MIN_PARAMETER / 2.,
            MAX_PARAMETER * 2.,
        ] {
            assert!(p.evaluate([x, 1.], Coordinates::Positive).is_err());
        }
        assert!(p.evaluate([1000., 0.], Coordinates::Log).is_err());
        assert!(e.hvp([f64::NAN, 1.]).is_err());
        assert_eq!(
            p.evaluate([1., 2.], Coordinates::Positive)
                .unwrap()
                .gradient,
            e.gradient
        );
    }
}
