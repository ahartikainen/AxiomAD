//! Bounded experimental binary64 special-function providers. Exact-real
//! derivative contracts and interval references exist in the research cases;
//! the fast floating-point algorithms below are independently tested, not
//! certified by those reference algorithms.
use crate::native_guards::{square_parts, reciprocal_parts, sqrt_parts, div_parts, fma_value, nonzero_finite_word, positive_finite_word};
use crate::v4_probability::{
    correction, gamma_jet, log_beta_unchecked, Density, Result, HALF_LOG_TWO_PI, MAX_PARAMETER,
    MIN_PARAMETER,
};

mod round58;
pub use round58::{
    active_cdf, hypergeometric_2f1, lambert_w, log_diff_exp, log_mix, owens_t, JointJet,
    LambertBranch,
};

/// The smaller CDF domain is intentional: iterative algorithms have a fixed
/// work budget and do not implement a large-shape asymptotic expansion.
pub const MIN_CDF_SHAPE: f64 = 0.0625;
pub const MAX_CDF_SHAPE: f64 = 4096.;
pub const MAX_GAMMA_THRESHOLD: f64 = 1_073_741_824.;
const ITERATIONS: usize = 16_384;
const EPS: f64 = 4. * f64::EPSILON;
const TINY: f64 = 1e-300;

#[derive(Clone, Copy, Debug)]
pub struct ScalarJet {
    pub value: f64,
    pub first: f64,
    pub second: f64,
}
impl ScalarJet {
    fn checked(value: f64, first: f64, second: f64) -> Result<Self> {
        if [value, first, second].iter().all(|v| v.is_finite()) {
            Ok(Self {
                value,
                first,
                second,
            })
        } else {
            Err("nonfinite special-function jet")
        }
    }
}

/// Both parameters and the observation are active, in positive coordinates
/// (open support for the observation). Hessian is stored as a small matrix.
#[derive(Clone, Copy, Debug)]
pub struct PointEvaluation {
    pub value: f64,
    pub gradient: [f64; 3],
    pub hessian: [[f64; 3]; 3],
}
impl PointEvaluation {
    pub fn hvp(&self, direction: [f64; 3]) -> Result<[f64; 3]> {
        let out = self
            .hessian
            .map(|r| r[0] * direction[0] + r[1] * direction[1] + r[2] * direction[2]);
        if out.iter().chain(&direction).all(|v| v.is_finite()) {
            Ok(out)
        } else {
            Err("nonfinite point-density HVP")
        }
    }
}

// log(1+r)-r without cancellation. The short interval permits a fixed Taylor
// schedule. This is a new native approximation, not the existing logit proof.
fn log1pmx(r: f64) -> f64 {
    if r.abs() > 0.125 {
        return r.ln_1p() - r;
    }
    let mut p = -1. / 32.;
    for k in (2..32).rev() {
        let c = if k % 2 == 0 { -1. } else { 1. } / k as f64;
        p = p * r + c;
    }
    r * r * p
}

// a*log(z)-z-logGamma(a); near the mode the large linear terms cancel
// analytically rather than in binary64. delta is (z-a)/a, possibly formed
// by FMA by the caller when z is a rounded product.
fn gamma_front(a: f64, z: f64, delta: f64) -> Result<f64> {
    let result = if a >= 16. {
        let deviance = if delta.abs() <= 0.5 {
            a * log1pmx(delta)
        } else {
            a * (z.ln() - a.ln() + 1.) - z
        };
        deviance + 0.5 * a.ln() - HALF_LOG_TWO_PI - correction(a).log_gamma
    } else {
        a * z.ln() - z - gamma_jet(a)?.log_gamma
    };
    if result.is_finite() {
        Ok(result)
    } else {
        Err("nonfinite gamma prefactor")
    }
}

// a*log(x)+b*log(1-x)-logBeta(a,b). In the central large-shape region
// eliminate the linear terms via a shared displacement from the mean.
fn beta_front(a: f64, b: f64, x: f64) -> f64 {
    if a >= 16. && b >= 16. {
        let s = a + b;
        let delta = fma_value(x, s, -a);
        let u = delta / a;
        let v = -delta / b;
        if u.abs() <= 0.5 && v.abs() <= 0.5 {
            return a * log1pmx(u) + b * log1pmx(v) + 0.5 * (a.ln() + b.ln() - s.ln())
                - HALF_LOG_TWO_PI
                - correction(a).log_gamma
                - correction(b).log_gamma
                + correction(s).log_gamma;
        }
    }
    a * x.ln() + b * (-x).ln_1p() - log_beta_unchecked(a, b)
}

/// Normalized point log densities with all three coordinates active.
/// Unlike PreparedDensity this does not aggregate observations. Shapes and
/// rates use the existing bounded density domain; no negative-shape extension.
pub fn point_density(family: Density, a: f64, b: f64, x: f64) -> Result<PointEvaluation> {
    if ![a, b]
        .iter()
        .all(|v| (MIN_PARAMETER..=MAX_PARAMETER).contains(v))
        || !x.is_finite()
        || x <= 0.
        || (family == Density::BetaShapes && x >= 1.)
    {
        return Err("point density outside experimental domain");
    }
    let ja = gamma_jet(a)?;
    let e = match family {
        Density::GammaShapeRate => {
            let z = b * x;
            if !z.is_finite() || z <= 0. {
                return Err("gamma rate-observation product outside finite positive domain");
            }
            let displacement = fma_value(b, x, -a);
            let r = displacement / a;
            let ga = if a >= 16. && r.abs() <= 0.5 {
                r.ln_1p() + 0.5 / a - correction(a).digamma
            } else {
                b.ln() + x.ln() - ja.digamma
            };
            let gb = -displacement / b;
            let gx = fma_value(-b, x, a - 1.) / x;
            let [aa, ab, ax, bb, bx, xx] = [
                -ja.trigamma,
                b.recip(),
                x.recip(),
                -(a / b) / b,
                -1.,
                -((a - 1.) / x) / x,
            ];
            PointEvaluation {
                value: gamma_front(a, z, r)? - x.ln(),
                gradient: [ga, gb, gx],
                hessian: [[aa, ab, ax], [ab, bb, bx], [ax, bx, xx]],
            }
        }
        Density::BetaShapes => {
            let jb = gamma_jet(b)?;
            let js = gamma_jet(a + b)?;
            let y = 1. - x;
            let lx = x.ln();
            let ly = (-x).ln_1p();
            let [aa, ab, ax, bb, bx, xx] = [
                js.trigamma - ja.trigamma,
                js.trigamma,
                x.recip(),
                js.trigamma - jb.trigamma,
                -y.recip(),
                -((a - 1.) / x) / x - ((b - 1.) / y) / y,
            ];
            let gx = (a - 1.) / x - (b - 1.) / y;
            PointEvaluation {
                value: beta_front(a, b, x) - lx - ly,
                gradient: [
                    js.digamma - ja.digamma + lx,
                    js.digamma - jb.digamma + ly,
                    gx,
                ],
                hessian: [[aa, ab, ax], [ab, bb, bx], [ax, bx, xx]],
            }
        }
    };
    if std::iter::once(&e.value)
        .chain(&e.gradient)
        .chain(e.hessian.iter().flatten())
        .all(|v| v.is_finite())
    {
        Ok(e)
    } else {
        Err("nonfinite point density")
    }
}

/// Fixed shapes; derivatives of CDFs are with respect to the threshold only.
/// Gamma uses unit rate. Scale/rate transformations belong to the caller.
#[derive(Clone, Copy, Debug)]
pub enum Cdf {
    Gamma { shape: f64 },
    Beta { alpha: f64, beta: f64 },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tail {
    Lower,
    Upper,
}
#[derive(Clone, Copy, Debug)]
pub struct LogTails {
    pub lower: f64,
    pub upper: f64,
}
impl LogTails {
    pub fn get(self, tail: Tail) -> f64 {
        match tail {
            Tail::Lower => self.lower,
            Tail::Upper => self.upper,
        }
    }
    fn from_direct(log_tail: f64, tail: Tail) -> Result<Self> {
        // Don't silently clamp a positive log-probability or claim a zero
        // complementary tail because of numerical cancellation.
        if !log_tail.is_finite() || log_tail >= 0. {
            return Err("invalid direct log tail");
        }
        let other = if log_tail < -std::f64::consts::LN_2 {
            (-log_tail.exp()).ln_1p()
        } else {
            (-log_tail.exp_m1()).ln()
        };
        Ok(match tail {
            Tail::Lower => Self {
                lower: log_tail,
                upper: other,
            },
            Tail::Upper => Self {
                lower: other,
                upper: log_tail,
            },
        })
    }
}
fn nonzero(x: f64) -> f64 {
    if x.abs() < TINY {
        TINY.copysign(x)
    } else {
        x
    }
}
fn gamma_lower_series(a: f64, x: f64) -> Result<(f64, f64)> {
    let mut term = 1.;
    let mut sum = 1.;
    for n in 1..=ITERATIONS {
        term *= x / (a + n as f64);
        sum += term;
        if term <= EPS * sum {
            return Ok((
                gamma_front(a, x, (x - a) / a)? - a.ln() + sum.ln(),
                (a / sum) / x,
            ));
        }
    }
    Err("gamma series work budget exceeded")
}
fn gamma_upper_fraction(a: f64, x: f64) -> Result<(f64, f64)> {
    // Modified Lentz evaluation of the upper incomplete gamma fraction.
    let mut b = x + 1. - a;
    let mut c = 1. / TINY;
    let mut d = 1. / b;
    let mut h = d;
    for n in 1..=ITERATIONS {
        let i = n as f64;
        let an = i * (a - i);
        b += 2.;
        d = nonzero(b + an * d).recip();
        c = nonzero(b + an / c);
        let change = c * d;
        h *= change;
        if (change - 1.).abs() <= EPS {
            return Ok((gamma_front(a, x, (x - a) / a)? + h.ln(), (x * h).recip()));
        }
    }
    Err("gamma fraction work budget exceeded")
}
fn beta_fraction(a: f64, b: f64, x: f64) -> Result<f64> {
    let mut c = 1.;
    let mut d = nonzero(1. - (a + b) * x / (a + 1.)).recip();
    let mut h = d;
    for n in 1..=ITERATIONS {
        let m = n as f64;
        let k = a + 2. * m;
        let even = m * (b - m) * x / ((k - 1.) * k);
        let odd = -(a + m) * (a + b + m) * x / (k * (k + 1.));
        let mut change = 1.;
        for coef in [even, odd] {
            d = nonzero(1. + coef * d).recip();
            c = nonzero(1. + coef / c);
            change = d * c;
            h *= change;
        }
        if (change - 1.).abs() <= EPS && h > 0. && h.is_finite() {
            return Ok(h);
        }
    }
    Err("beta fraction work budget exceeded")
}
impl Cdf {
    pub fn validate(self) -> Result<()> {
        let check = |v| (MIN_CDF_SHAPE..=MAX_CDF_SHAPE).contains(&v);
        if match self {
            Self::Gamma { shape } => check(shape),
            Self::Beta { alpha, beta } => check(alpha) && check(beta),
        } {
            Ok(())
        } else {
            Err("CDF shape outside experimental domain")
        }
    }
    fn maximum(self) -> f64 {
        match self {
            Self::Gamma { .. } => MAX_GAMMA_THRESHOLD,
            Self::Beta { .. } => 1.,
        }
    }
    /// Values at support endpoints may be -infinity (log zero). Interior
    /// threshold jets, however, must be finite. Work is explicitly bounded.
    pub fn log_tails(self, x: f64) -> Result<LogTails> {
        self.validate()?;
        if !(0.0..=self.maximum()).contains(&x) {
            return Err("threshold outside experimental domain");
        }
        if x == 0. {
            return Ok(LogTails {
                lower: f64::NEG_INFINITY,
                upper: 0.,
            });
        }
        if matches!(self, Self::Beta { .. }) && x == 1. {
            return Ok(LogTails {
                lower: 0.,
                upper: f64::NEG_INFINITY,
            });
        }
        Ok(self.interior_tails(x)?.0)
    }
    // Shared log prefactors cancel analytically in the direct tail hazard.
    // This avoids subtracting two huge, nearly equal logarithms in tails.
    fn interior_tails(self, x: f64) -> Result<(LogTails, Tail, f64)> {
        let (log, tail, hazard) = match self {
            Self::Gamma { shape: a } if x < a + 1. => {
                let (log, h) = gamma_lower_series(a, x)?;
                (log, Tail::Lower, h)
            }
            Self::Gamma { shape: a } => {
                let (log, h) = gamma_upper_fraction(a, x)?;
                (log, Tail::Upper, h)
            }
            Self::Beta { alpha: a, beta: b } => {
                let front = beta_front(a, b, x);
                if x <= (a + 1.) / (a + b + 2.) {
                    let h = beta_fraction(a, b, x)?;
                    (front + h.ln() - a.ln(), Tail::Lower, (a / h) / x / (1. - x))
                } else {
                    let h = beta_fraction(b, a, 1. - x)?;
                    (front + h.ln() - b.ln(), Tail::Upper, (b / h) / (1. - x) / x)
                }
            }
        };
        Ok((LogTails::from_direct(log, tail)?, tail, hazard))
    }
    fn pdf_score(self, x: f64) -> Result<(f64, f64)> {
        if x <= 0. || (matches!(self, Self::Beta { .. }) && x >= 1.) {
            return Err("CDF derivative requires interior threshold");
        }
        match self {
            Self::Gamma { shape: a } => {
                Ok((gamma_front(a, x, (x - a) / a)? - x.ln(), (a - 1.) / x - 1.))
            }
            Self::Beta { alpha: a, beta: b } => Ok((
                beta_front(a, b, x) - x.ln() - (-x).ln_1p(),
                (a - 1.) / x - (b - 1.) / (1. - x),
            )),
        }
    }
    /// Mathematical derivatives with fixed shape. No claim of differentiation
    /// through the iterations. In log mode use a tail ratio, not pdf / rounded p.
    pub fn jet(self, x: f64, tail: Tail, logarithmic: bool) -> Result<ScalarJet> {
        self.validate()?;
        if !(x > 0. && x <= self.maximum()) || (matches!(self, Self::Beta { .. }) && x == 1.) {
            return Err("CDF derivative requires interior threshold");
        }
        let (tails, direct, hazard) = self.interior_tails(x)?;
        let log_tail = tails.get(tail);
        let (log_pdf, score) = self.pdf_score(x)?;
        let sign = if tail == Tail::Lower { 1. } else { -1. };
        if logarithmic {
            let d = sign
                * if tail == direct {
                    hazard
                } else {
                    (log_pdf - log_tail).exp()
                };
            ScalarJet::checked(log_tail, d, d * (score - d))
        } else {
            let d = sign * log_pdf.exp();
            ScalarJet::checked(log_tail.exp(), d, d * score)
        }
    }
    /// Inverse with respect to lower-tail probability. Numerical bisection
    /// on nonnegative binary64 word order, using log of the smaller tail.
    /// Reject unrepresentable endpoints / unresolved residual; the resulting
    /// adjacent-word interval is NOT a certified real quantile enclosure.
    pub fn quantile(self, p: f64) -> Result<ScalarJet> {
        self.validate()?;
        if !(p > 0. && p < 1.) {
            return Err("quantile requires interior probability");
        }
        let tail = if p <= 0.5 { Tail::Lower } else { Tail::Upper };
        let target = if tail == Tail::Lower {
            p.ln()
        } else {
            (-p).ln_1p()
        };
        let residual = |x: f64| -> Result<f64> { Ok(self.log_tails(x)?.get(tail) - target) };
        let below = |d: f64| if tail == Tail::Lower { d < 0. } else { d > 0. };
        let mut lo = 0u64;
        let mut hi = self.maximum().to_bits();
        if below(residual(f64::from_bits(hi))?) {
            return Err("quantile beyond threshold domain");
        }
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if below(residual(f64::from_bits(mid))?) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let l = f64::from_bits(lo);
        let h = f64::from_bits(hi);
        let dl = residual(l)?.abs();
        let dh = residual(h)?.abs();
        let (q, error) = if dl < dh { (l, dl) } else { (h, dh) };
        if error > 2e-10 * (1. + target.abs())
            || q == 0.
            || (matches!(self, Self::Beta { .. }) && q == 1.)
        {
            return Err("quantile unresolved at machine precision");
        }
        let (log_pdf, score) = self.pdf_score(q)?;
        let d = (-log_pdf).exp();
        ScalarJet::checked(q, d, -(score * d) * d)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bessel {
    First,
    ModifiedFirst,
}
// Matches the normalized base series in BesselArgumentJets and
// BesselNumericalJets; finite arithmetic/rounding is not certified here.
fn bessel_base(n: u32, z: f64) -> f64 {
    let mut term = 1.;
    for k in 1..=n {
        term /= k as f64;
    }
    let mut sum = term;
    let mut error = 0.;
    for k in 1..=48 {
        term *= z / (k as f64 * (n + k) as f64);
        let t = sum + term;
        error += if sum.abs() >= term.abs() {
            (sum - t) + term
        } else {
            (term - t) + sum
        };
        sum = t;
    }
    sum + error
}
/// Nonnegative integer order, |x| <= 8. This bounded series is not suitable
/// for large oscillatory arguments (cancellation) or large modified I values.
pub fn bessel_jet(kind: Bessel, n: u32, x: f64) -> Result<ScalarJet> {
    if n > 32 || !x.is_finite() || x.abs() > 8. {
        return Err("Bessel outside experimental domain");
    }
    let s = if kind == Bessel::First { -1. } else { 1. };
    let z = s * (x * 0.5).powi(2);
    let [b0, b1, b2] = [
        bessel_base(n, z),
        bessel_base(n + 1, z),
        bessel_base(n + 2, z),
    ];
    let p = (x * 0.5).powi(n as i32);
    let p1 = if n == 0 {
        0.
    } else {
        n as f64 * 0.5 * (x * 0.5).powi(n as i32 - 1)
    };
    let p2 = if n <= 1 {
        0.
    } else {
        (n * (n - 1)) as f64 * 0.25 * (x * 0.5).powi(n as i32 - 2)
    };
    let u1 = s * x * 0.5;
    ScalarJet::checked(
        p * b0,
        p1 * b0 + p * b1 * u1,
        p2 * b0 + 2. * p1 * b1 * u1 + p * (b2 * u1 * u1 + b1 * s * 0.5),
    )
}

/// Positive-domain Gamma jet. Reject overflow in any derivative.
pub fn gamma(x: f64) -> Result<ScalarJet> {
    let j = gamma_jet(x)?;
    let g = j.log_gamma.exp();
    ScalarJet::checked(g, g * j.digamma, g * (j.digamma * j.digamma + j.trigamma))
}
/// Positive-domain log-Gamma jet.
pub fn log_gamma(x: f64) -> Result<ScalarJet> {
    let j = gamma_jet(x)?;
    ScalarJet::checked(j.log_gamma, j.digamma, j.trigamma)
}
fn factorial(n: u32) -> f64 {
    (1..=n).map(f64::from).product()
}
fn signed(k: u32) -> f64 {
    if k % 2 == 0 {
        1.
    } else {
        -1.
    }
}
// Higher derivatives of the same shifted eight-term Stirling approximation
// as Round 56. This is NOT a certified remainder for the asymptotic series.
fn log_gamma_derivative(mut x: f64, k: u32) -> f64 {
    let f = factorial(k - 1);
    let mut shift = 0.;
    while x < 16. {
        shift += signed(k) * f / x.powi(k as i32);
        x += 1.;
    }
    let r = x.recip();
    let mut base =
        signed(k) * (factorial(k - 2) * r.powi(k as i32 - 1) + 0.5 * f * r.powi(k as i32));
    for (i, &c) in crate::v4_probability::STIRLING.iter().enumerate() {
        let power = 2 * i as u32 + 1;
        let rising = (power..power + k).map(f64::from).product::<f64>();
        base += signed(k) * c * rising * r.powi((power + k) as i32);
    }
    shift + base
}
/// Digamma (order 0) and polygamma orders 1..=4, with both argument
/// derivatives. Higher-order Stirling remainder proofs remain open.
pub fn polygamma_jet(order: u32, x: f64) -> Result<ScalarJet> {
    if order > 4 {
        return Err("unsupported polygamma order");
    }
    let j = gamma_jet(x)?;
    let d = |k| match k {
        1 => j.digamma,
        2 => j.trigamma,
        _ => log_gamma_derivative(x, k),
    };
    ScalarJet::checked(d(order + 1), d(order + 2), d(order + 3))
}

/// Modified Bessel K at fixed real order, evaluated as the three integral
/// moments in BesselKReference. Finite Simpson quadrature, not the proven
/// rational enclosure algorithm. Restrict both order and argument.
pub fn bessel_k_jet(order: f64, x: f64) -> Result<ScalarJet> {
    if !(-8.0..=8.0).contains(&order) || !(0.5..=8.0).contains(&x) {
        return Err("Bessel K outside experimental domain");
    }
    const N: usize = 1536; // step 1/128 on [0,12]
    let mut sum = [0.; 3];
    for i in 0..=N {
        let t = i as f64 / 128.;
        let c = t.cosh();
        let w = if i == 0 || i == N {
            1.
        } else if i % 2 == 0 {
            2.
        } else {
            4.
        };
        let y = w * (-x * c).exp() * (order * t).cosh();
        sum[0] += y;
        sum[1] += y * c;
        sum[2] += y * c * c;
    }
    ScalarJet::checked(sum[0] / 384., -sum[1] / 384., sum[2] / 384.)
}

// Standard Gaussian and error-function references reduce to the
// shape-1/2 regularized gamma integral. This is a separate numerical
// provider, not the rational quadrature proof in GaussianInverseJets.
fn gaussian_small_log_tail(x: f64) -> Result<f64> {
    Ok(Cdf::Gamma { shape: 0.5 }.log_tails(0.5 * x * x)?.upper - std::f64::consts::LN_2)
}
pub fn normal_jet(x: f64, tail: Tail, logarithmic: bool) -> Result<ScalarJet> {
    if !(-40.0..=40.0).contains(&x) {
        return Err("normal threshold outside experimental domain");
    }
    let direct = if x < 0. { Tail::Lower } else { Tail::Upper };
    let log = LogTails::from_direct(gaussian_small_log_tail(x.abs())?, direct)?.get(tail);
    let log_pdf = -0.5 * x * x - HALF_LOG_TWO_PI;
    let sign = if tail == Tail::Lower { 1. } else { -1. };
    if logarithmic {
        let d = sign * (log_pdf - log).exp();
        ScalarJet::checked(log, d, d * (-x - d))
    } else {
        let d = sign * log_pdf.exp();
        ScalarJet::checked(log.exp(), d, -x * d)
    }
}
fn inverse_log_tail(target: f64, upper: f64, tail: impl Fn(f64) -> Result<f64>) -> Result<f64> {
    let mut lo = 0u64;
    let mut hi = upper.to_bits();
    if tail(upper)? > target {
        return Err("inverse outside experimental domain");
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if tail(f64::from_bits(mid))? > target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let l = f64::from_bits(lo);
    let h = f64::from_bits(hi);
    let dl = (tail(l)? - target).abs();
    let dh = (tail(h)? - target).abs();
    let (x, e) = if dl < dh { (l, dl) } else { (h, dh) };
    if e > 2e-10 * (1. + target.abs()) {
        Err("inverse unresolved at machine precision")
    } else {
        Ok(x)
    }
}
/// Standard normal inverse CDF; returns finite second-order jets only.
pub fn normal_quantile(p: f64) -> Result<ScalarJet> {
    if !(p > 0. && p < 1.) {
        return Err("normal quantile requires interior probability");
    }
    let x = if p == 0.5 {
        0.
    } else {
        let target = if p < 0.5 { p.ln() } else { (-p).ln_1p() };
        let abs = inverse_log_tail(target, 40., gaussian_small_log_tail)?;
        if p < 0.5 {
            -abs
        } else {
            abs
        }
    };
    let d = (0.5 * x * x + HALF_LOG_TWO_PI).exp();
    ScalarJet::checked(x, d, (x * d) * d)
}
fn erfc_positive_log(x: f64) -> Result<f64> {
    Ok(Cdf::Gamma { shape: 0.5 }.log_tails(x * x)?.upper)
}
/// Error functions on a bounded finite argument domain, with analytic jets.
pub fn error_function(x: f64, complement: bool) -> Result<ScalarJet> {
    if !(-28.0..=28.0).contains(&x) {
        return Err("erf argument outside experimental domain");
    }
    let d = std::f64::consts::FRAC_2_SQRT_PI * (-x * x).exp();
    let v = if x.abs() < 1e-8 {
        // Avoid squaring a subnormal input; cubic correction is below the
        // precision target in this interval.
        std::f64::consts::FRAC_2_SQRT_PI * x
    } else {
        (-erfc_positive_log(x.abs())?.exp_m1()).copysign(x)
    };
    if complement {
        let value = if x > 0. {
            erfc_positive_log(x)?.exp()
        } else {
            1. - v
        };
        ScalarJet::checked(value, -d, 2. * x * d)
    } else {
        ScalarJet::checked(v, d, -2. * x * d)
    }
}
pub fn inverse_erfc(p: f64) -> Result<ScalarJet> {
    if !(p > 0. && p < 2.) {
        return Err("inverse erfc requires probability in (0,2)");
    }
    let x = if p == 1. {
        0.
    } else {
        let target = if p < 1. { p.ln() } else { (2. - p).ln() };
        let abs = inverse_log_tail(target, 28., erfc_positive_log)?;
        if p < 1. {
            abs
        } else {
            -abs
        }
    };
    let d = -(x * x).exp() / std::f64::consts::FRAC_2_SQRT_PI;
    ScalarJet::checked(x, d, (2. * x * d) * d)
}

/// Local analytic function consumed by the shaped V4 executor. Shapes/order
/// in a CDF or Bessel descriptor are immutable; active shape derivatives of
/// CDFs are not yet exposed. PointDensity has three active input coordinates.
#[derive(Clone, Copy, Debug)]
pub enum SpecialFunction {
    // Binary64 local arithmetic through the existing score/HVP executor.
    Neg,
    Square,
    Reciprocal,
    Sqrt,
    Divide,
    Fma,
    LogGamma,
    Gamma,
    Normal {
        tail: Tail,
        logarithmic: bool,
    },
    NormalQuantile,
    Erf,
    Erfc,
    InverseErfc,
    Polygamma(u32),
    Cdf {
        distribution: Cdf,
        tail: Tail,
        logarithmic: bool,
    },
    Quantile(Cdf),
    Bessel {
        kind: Bessel,
        order: u32,
    },
    BesselK {
        order: f64,
    },
    PointDensity(Density),
    LogSumExp,
    Log1pmx,
    LogDiffExp,
    LogMix,
    LambertW(LambertBranch),
    Hypergeometric2F1 {
        a: f64,
        b: f64,
        c: f64,
    },
    OwensT,
    ActiveCdf {
        family: Density,
        tail: Tail,
        logarithmic: bool,
    },
}
impl SpecialFunction {
    pub fn width(self) -> usize {
        match self {
            Self::PointDensity(_) | Self::LogMix | Self::ActiveCdf { .. } | Self::Fma => 3,
            Self::LogDiffExp | Self::OwensT | Self::Divide => 2,
            Self::LogSumExp => 0, // variable nonempty vector width
            _ => 1,
        }
    }
    pub fn validate(self) -> Result<()> {
        match self {
            Self::Cdf { distribution, .. } | Self::Quantile(distribution) => {
                distribution.validate()
            }
            Self::Bessel { order, .. } if order > 32 => Err("unsupported Bessel order"),
            Self::BesselK { order } if !(-8.0..=8.0).contains(&order) => {
                Err("unsupported Bessel K order")
            }
            Self::Hypergeometric2F1 { a, b, c } => round58::validate_hypergeometric(a, b, c),
            Self::Polygamma(order) if order > 4 => Err("unsupported polygamma order"),
            _ => Ok(()),
        }
    }
    pub fn scalar_jet(self, x: f64) -> Result<ScalarJet> {
        match self {
            Self::Neg => ScalarJet::checked(crate::negate_f64(x), -1., 0.),
            Self::Square => {
                let (v, g, h) = square_parts(x, 2.);
                ScalarJet::checked(v, g, h)
            }
            Self::Reciprocal => {
                if !nonzero_finite_word(x.to_bits()) { return Err("reciprocal requires finite nonzero input"); }
                let (v, g, h) = reciprocal_parts(x, 1., 2.);
                ScalarJet::checked(v, g, h)
            }
            Self::Sqrt => {
                if !positive_finite_word(x.to_bits()) { return Err("sqrt jet requires positive finite input"); }
                let (v, g, h) = sqrt_parts(x, 1., 2.);
                ScalarJet::checked(v, g, h)
            }
            Self::Normal { tail, logarithmic } => normal_jet(x, tail, logarithmic),
            Self::NormalQuantile => normal_quantile(x),
            Self::Erf => error_function(x, false),
            Self::Erfc => error_function(x, true),
            Self::InverseErfc => inverse_erfc(x),
            Self::LogGamma => log_gamma(x),
            Self::Log1pmx => {
                if !(-0.5..=0.5).contains(&x) {
                    return Err("log1pmx outside bounded domain");
                }
                ScalarJet::checked(log1pmx(x), -x / (1. + x), -1. / (1. + x).powi(2))
            }
            Self::Gamma => gamma(x),
            Self::Polygamma(order) => polygamma_jet(order, x),
            Self::Cdf {
                distribution,
                tail,
                logarithmic,
            } => distribution.jet(x, tail, logarithmic),
            Self::Quantile(distribution) => distribution.quantile(x),
            Self::Bessel { kind, order } => bessel_jet(kind, order, x),
            Self::BesselK { order } => bessel_k_jet(order, x),
            Self::LambertW(branch) => lambert_w(branch, x),
            Self::Hypergeometric2F1 { a, b, c } => hypergeometric_2f1(a, b, c, x),
            _ => Err("special function requires vector coordinates"),
        }
    }
}

/// Coordinates [a,b]. The admitted derivative domain excludes zero and
/// all nonfinite values, and rejects nonfinite local results.
pub fn divide_jet(a: f64, b: f64) -> Result<JointJet<2>> {
    if !a.is_finite() || !nonzero_finite_word(b.to_bits()) {
        return Err("division requires finite operands and nonzero denominator");
    }
    let (value, ga, gb, cross, hbb) = div_parts(a, b, 1., 2.);
    JointJet { value, gradient: [ga, gb], hessian: [[0., cross], [cross, hbb]] }.checked()
}
/// Coordinates [a,b,c]. Fused value; derivatives of the exact-real expression.
pub fn fma_jet(a: f64, b: f64, c: f64) -> Result<JointJet<3>> {
    if ![a,b,c].iter().all(|v| v.is_finite()) { return Err("fma requires finite operands"); }
    JointJet { value: fma_value(a, b, c), gradient: [b, a, 1.],
        hessian: [[0.,1.,0.],[1.,0.,0.],[0.,0.,0.]] }.checked()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(got: f64, expected: f64) {
        assert!(
            (got - expected).abs() <= 2e-12 * (1. + expected.abs()),
            "{got} != {expected}"
        );
    }

    #[test]
    fn closed_form_cdfs_and_inverses() {
        let gamma = Cdf::Gamma { shape: 1. };
        let beta = Cdf::Beta {
            alpha: 1.,
            beta: 1.,
        };
        for p in [1e-8, 0.01, 0.25, 0.5, 0.9, 1. - 1e-8] {
            let q = gamma.quantile(p).unwrap();
            close(q.value, -(-p).ln_1p());
            close(q.first, 1. / (1. - p));
            close(q.second, 1. / (1. - p).powi(2));
            let q = beta.quantile(p).unwrap();
            close(q.value, p);
            close(q.first, 1.);
            close(q.second, 0.);
            for tail in [Tail::Lower, Tail::Upper] {
                let sign = if tail == Tail::Lower { 1. } else { -1. };
                let j = beta.jet(p, tail, false).unwrap();
                close(j.value, if tail == Tail::Lower { p } else { 1. - p });
                close(j.first, sign);
                close(j.second, 0.);
                let j = gamma.jet(p, tail, false).unwrap();
                close(
                    j.value,
                    if tail == Tail::Lower {
                        -(-p).exp_m1()
                    } else {
                        (-p).exp()
                    },
                );
                close(j.first, sign * (-p).exp());
                close(j.second, -j.first);
            }
        }
        assert_eq!(beta.log_tails(0.).unwrap().lower, f64::NEG_INFINITY);
        assert_eq!(beta.log_tails(1.).unwrap().upper, f64::NEG_INFINITY);
        assert!(beta.jet(1., Tail::Upper, false).is_err());
        assert!(gamma.jet(0., Tail::Lower, true).is_err());
        for p in [0., 1., -1., f64::NAN, f64::INFINITY] {
            assert!(beta.quantile(p).is_err());
            assert!(gamma.quantile(p).is_err());
        }
    }

    #[test]
    fn gaussian_and_bessel_origin_jets() {
        let j = normal_jet(0., Tail::Lower, false).unwrap();
        close(j.value, 0.5);
        close(j.first, 1. / (2. * std::f64::consts::PI).sqrt());
        close(j.second, 0.);
        close(normal_quantile(0.5).unwrap().value, 0.);
        let j = error_function(-0., false).unwrap();
        assert_eq!(j.value.to_bits(), (-0.0f64).to_bits());
        close(j.first, std::f64::consts::FRAC_2_SQRT_PI);
        close(inverse_erfc(1.).unwrap().value, 0.);
        for kind in [Bessel::First, Bessel::ModifiedFirst] {
            let j = bessel_jet(kind, 0, 0.).unwrap();
            close(j.value, 1.);
            close(j.first, 0.);
            close(j.second, if kind == Bessel::First { -0.5 } else { 0.5 });
            let j = bessel_jet(kind, 1, 0.).unwrap();
            close(j.value, 0.);
            close(j.first, 0.5);
            close(j.second, 0.);
        }
    }

    #[test]
    fn explicit_domain_admission() {
        assert!(Cdf::Gamma { shape: 0. }.log_tails(1.).is_err());
        assert!(Cdf::Beta {
            alpha: 1.,
            beta: 4097.
        }
        .log_tails(0.5)
        .is_err());
        assert!(point_density(Density::BetaShapes, 1., 1., 1.).is_err());
        assert!(point_density(Density::GammaShapeRate, 1., 1., 0.).is_err());
        assert!(bessel_jet(Bessel::First, 33, 1.).is_err());
        assert!(bessel_k_jet(0., 0.49).is_err());
        assert!(polygamma_jet(5, 1.).is_err());
        assert!(gamma(-0.5).is_err());
        assert!(normal_jet(41., Tail::Upper, true).is_err());
    }
}
