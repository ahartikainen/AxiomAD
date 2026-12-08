//! Bounded real special-function jets; numerical approximations, not certified
//! floating-point enclosures. Coordinates of JointJet are documented per call.
use super::{error_function, Result, ScalarJet};

#[derive(Clone, Copy, Debug)]
pub struct JointJet<const N: usize> {
    pub value: f64,
    pub gradient: [f64; N],
    pub hessian: [[f64; N]; N],
}
impl<const N: usize> JointJet<N> {
    pub(super) fn checked(self) -> Result<Self> {
        if self.value.is_finite()
            && self
                .gradient
                .iter()
                .chain(self.hessian.iter().flatten())
                .all(|x| x.is_finite())
        {
            Ok(self)
        } else {
            Err("nonfinite joint special jet")
        }
    }
}

/// Coordinates [x,y], x>y. Equal arguments have no finite log/jet.
pub fn log_diff_exp(x: f64, y: f64) -> Result<JointJet<2>> {
    if !(x.is_finite() && y.is_finite() && x > y) {
        return Err("log_diff_exp requires finite x > y");
    }
    let d = y - x;
    let e = d.exp();
    let gap = -d.exp_m1();
    let log_gap = if d < -std::f64::consts::LN_2 {
        (-e).ln_1p()
    } else {
        gap.ln()
    };
    let s = e / gap;
    let c = s / gap;
    JointJet {
        value: x + log_gap,
        gradient: [1. + s, -s],
        hessian: [[-c, c], [c, -c]],
    }
    .checked()
}

/// Stan's two-component probability mixture, coordinates [theta, a, b],
/// theta strictly interior. Unlike a mixture of unnormalized log weights.
pub fn log_mix(theta: f64, a: f64, b: f64) -> Result<JointJet<3>> {
    if !(theta > 0. && theta < 1. && a.is_finite() && b.is_finite()) {
        return Err("log_mix requires finite log components and interior weight");
    }
    let m = a.max(b);
    let ea = (a - m).exp();
    let eb = (b - m).exp();
    let qtheta = 1. - theta;
    let s = theta * ea + qtheta * eb;
    // log1p preserves the correction for nearly equal components. For
    // near-zero s use log(s), not log1p of a rounded -1.
    let delta = if a >= b {
        qtheta * (b - a).exp_m1()
    } else {
        theta * (a - b).exp_m1()
    };
    let log_s = if delta > -0.5 { delta.ln_1p() } else { s.ln() };
    let gt = if a >= b {
        -(b - a).exp_m1() / s
    } else {
        (a - b).exp_m1() / s
    };
    let p = theta * ea / s;
    let q = qtheta * eb / s;
    let cross = (ea / s) * (eb / s);
    let pq = p * q;
    JointJet {
        value: m + log_s,
        gradient: [gt, p, q],
        hessian: [
            [-gt * gt, cross, -cross],
            [cross, pq, -pq],
            [-cross, -pq, pq],
        ],
    }
    .checked()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LambertBranch {
    Principal,
    Lower,
}
/// Avoid the ill-conditioned branch point by a documented margin. Log-space
/// bisection prevents underflow in the W_-1 branch and overflow at large x.
pub fn lambert_w(branch: LambertBranch, x: f64) -> Result<ScalarJet> {
    let minimum = -1. / std::f64::consts::E + 1e-8;
    if !x.is_finite() || x < minimum || x > 1e100 || (branch == LambertBranch::Lower && x > -1e-100)
    {
        return Err("Lambert W outside bounded branch domain");
    }
    let w = if branch == LambertBranch::Principal && x.abs() <= 1e-8 {
        x * (1. + x * (-1. + x * (1.5 - x * (8. / 3.))))
    } else {
        let target = x.abs().ln();
        let (mut lo, mut hi, increasing) = match branch {
            LambertBranch::Lower => (-800., -1., true),
            LambertBranch::Principal if x < 0. => (-1., 0., false),
            LambertBranch::Principal => (0., target.max(1.), true),
        };
        let residual = |w: f64| w.abs().ln() + w - target;
        for _ in 0..128 {
            let mid = lo + (hi - lo) * 0.5;
            if mid == lo || mid == hi {
                break;
            }
            if (residual(mid) < 0.) == increasing {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let w = if residual(lo).abs() < residual(hi).abs() {
            lo
        } else {
            hi
        };
        if residual(w).abs() > 2e-13 * (1. + target.abs())
            || (branch == LambertBranch::Lower && w >= -1.)
        {
            return Err("Lambert W residual not resolved");
        }
        w
    };
    let d = (-w).exp() / (1. + w);
    ScalarJet::checked(w, d, -((w + 2.) / (1. + w)) * d * d)
}

/// Fixed positive a,b and positive c; only z is active. Bounded direct series
/// with a decreasing geometric-ratio test and fixed work budget.
pub fn validate_hypergeometric(a: f64, b: f64, c: f64) -> Result<()> {
    if (0. ..=4.).contains(&a) && (0. ..=4.).contains(&b) && (0.5..=8.).contains(&c) {
        Ok(())
    } else {
        Err("hypergeometric parameters outside bounded domain")
    }
}
fn hyp_series(a: f64, b: f64, c: f64, z: f64) -> Result<f64> {
    let mut term = 1.;
    let mut sum = 1.;
    // Compensated summation, including alternating terms when z<0.
    let mut compensation = 0.;
    for k in 0..4096 {
        let n = k as f64;
        term *= (a + n) / (c + n) * (b + n) / (n + 1.) * z;
        let y = term - compensation;
        let next = sum + y;
        compensation = (next - sum) - y;
        sum = next;
        // Bound all future ratios by max(1,(a+n+1)/(c+n+1)) etc.
        let r = z.abs() * ((a + n + 1.) / (c + n + 1.)).max(1.) * ((b + n + 1.) / (n + 2.)).max(1.);
        if term == 0. || (r < 1. && term.abs() * r / (1. - r) <= 2e-16 * (1. + sum.abs())) {
            return Ok(sum);
        }
    }
    Err("hypergeometric series work limit")
}
pub fn hypergeometric_2f1(a: f64, b: f64, c: f64, z: f64) -> Result<ScalarJet> {
    validate_hypergeometric(a, b, c)?;
    if !(-0.5..=0.75).contains(&z) {
        return Err("hypergeometric argument outside bounded domain");
    }
    let p = a * b / c;
    if p == 0. {
        return ScalarJet::checked(1., 0., 0.);
    }
    ScalarJet::checked(
        hyp_series(a, b, c, z)?,
        p * hyp_series(a + 1., b + 1., c + 1., z)?,
        p * (a + 1.) * (b + 1.) / (c + 1.) * hyp_series(a + 2., b + 2., c + 2., z)?,
    )
}

/// Owen T, both coordinates [h,a] active. The quadrature convergence check
/// is numerical, not the certified rational integration reference.
pub fn owens_t(h: f64, a: f64) -> Result<JointJet<2>> {
    if !(-8. ..=8.).contains(&h) || !(-4. ..=4.).contains(&a) {
        return Err("Owen T outside bounded domain");
    }
    let integral = |n: usize| {
        let step = a / n as f64;
        let f = |t: f64| (-0.5 * h * h * (1. + t * t)).exp() / (1. + t * t);
        let mut sum = f(0.) + f(a);
        for k in 1..n {
            sum += if k % 2 == 0 { 2. } else { 4. } * f(k as f64 * step);
        }
        sum * step / (3. * std::f64::consts::TAU)
    };
    let v = integral(1024);
    let refined = integral(2048);
    if (v - refined).abs() > 1e-11 * (1. + refined.abs()) {
        return Err("Owen T quadrature unresolved");
    }
    let phi = |x: f64| (-0.5 * x * x).exp() / std::f64::consts::TAU.sqrt();
    let gh = -0.5 * phi(h) * error_function(a * h / std::f64::consts::SQRT_2, false)?.value;
    let ga = (-0.5 * h * h * (1. + a * a)).exp() / (std::f64::consts::TAU * (1. + a * a));
    let hh = -h * gh - a * phi(h) * phi(a * h);
    let ha = -h * (1. + a * a) * ga;
    let aa = -a * (h * h + 2. / (1. + a * a)) * ga;
    JointJet {
        value: refined,
        gradient: [gh, ga],
        hessian: [[hh, ha], [ha, aa]],
    }
    .checked()
}

// A small second-order forward jet for active shape CDFs. This is separate
// from the shaped executor's directional engine; only 3 local coordinates.
impl<const N: usize> JointJet<N> {
    fn constant(value: f64) -> Self {
        Self {
            value,
            gradient: [0.; N],
            hessian: [[0.; N]; N],
        }
    }
    fn variable(value: f64, index: usize) -> Self {
        let mut e = Self::constant(value);
        e.gradient[index] = 1.;
        e
    }
    fn unary(self, value: f64, first: f64, second: f64) -> Self {
        let mut out = Self::constant(value);
        for i in 0..N {
            out.gradient[i] = first * self.gradient[i];
            for j in 0..N {
                out.hessian[i][j] =
                    first * self.hessian[i][j] + second * self.gradient[i] * self.gradient[j];
            }
        }
        out
    }
    fn ln(self) -> Self {
        self.unary(
            self.value.ln(),
            self.value.recip(),
            -self.value.recip().powi(2),
        )
    }
    fn exp(self) -> Self {
        let e = self.value.exp();
        self.unary(e, e, e)
    }
    fn recip(self) -> Self {
        let r = self.value.recip();
        self.unary(r, -r * r, 2. * r * r * r)
    }
    fn lgamma(self) -> Result<Self> {
        let j = super::log_gamma(self.value)?;
        Ok(self.unary(j.value, j.first, j.second))
    }
}
impl<const N: usize> std::ops::Add for JointJet<N> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut o = Self::constant(self.value + rhs.value);
        for i in 0..N {
            o.gradient[i] = self.gradient[i] + rhs.gradient[i];
            for j in 0..N {
                o.hessian[i][j] = self.hessian[i][j] + rhs.hessian[i][j];
            }
        }
        o
    }
}
impl<const N: usize> std::ops::Neg for JointJet<N> {
    type Output = Self;
    fn neg(self) -> Self {
        self.unary(-self.value, -1., 0.)
    }
}
impl<const N: usize> std::ops::Sub for JointJet<N> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}
impl<const N: usize> std::ops::Mul for JointJet<N> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut o = Self::constant(self.value * rhs.value);
        for i in 0..N {
            o.gradient[i] = self.gradient[i] * rhs.value + self.value * rhs.gradient[i];
            for j in 0..N {
                o.hessian[i][j] = self.hessian[i][j] * rhs.value
                    + self.gradient[i] * rhs.gradient[j]
                    + self.gradient[j] * rhs.gradient[i]
                    + self.value * rhs.hessian[i][j];
            }
        }
        o
    }
}
// Do not use value-only termination: at integer beta shapes a vanished term
// can have a nonzero parameter derivative. Fixed schedules avoid that bug.
fn finish_tail(
    log_direct: JointJet<3>,
    direct: super::Tail,
    wanted: super::Tail,
    logarithmic: bool,
) -> Result<JointJet<3>> {
    if !(log_direct.value < 0. && log_direct.value.is_finite()) {
        return Err("active CDF direct tail unresolved");
    }
    let log = if direct == wanted {
        log_direct
    } else {
        let x = log_direct.value;
        let gap = -x.exp_m1();
        let s = x.exp() / gap;
        let v = if x < -std::f64::consts::LN_2 {
            (-x.exp()).ln_1p()
        } else {
            gap.ln()
        };
        log_direct.unary(v, -s, -s / gap)
    };
    if logarithmic {
        log.checked()
    } else {
        log.exp().checked()
    }
}

/// Experimental regularized CDFs with all three coordinates active.
/// Gamma coordinates [shape, rate, x], beta [alpha, beta, x]. The much
/// narrower domain than the fixed-shape provider bounds the series work.
/// The derivatives are obtained analytically by differentiating each series
/// term and the prefactor, not by finite differences. No numerical certificate.
pub fn active_cdf(
    family: super::Density,
    a: f64,
    b: f64,
    x: f64,
    tail: super::Tail,
    logarithmic: bool,
) -> Result<JointJet<3>> {
    type J = JointJet<3>;
    if !(0.5..=8.).contains(&a) || !(0.5..=8.).contains(&b) || !x.is_finite() {
        return Err("active CDF parameters outside bounded domain");
    }
    let aa = J::variable(a, 0);
    let bb = J::variable(b, 1);
    let xx = J::variable(x, 2);
    let one = J::constant(1.);
    match family {
        super::Density::GammaShapeRate => {
            let z = bb * xx;
            if !(1e-4..=8.).contains(&z.value) {
                return Err("active gamma CDF rate*threshold outside bounded domain");
            }
            let mut term = aa.recip();
            let mut sum = term;
            for n in 1..=128 {
                term = term * z * (aa + J::constant(n as f64)).recip();
                sum = sum + term;
            }
            let log = aa * z.ln() - z - aa.lgamma()? + sum.ln();
            finish_tail(log, super::Tail::Lower, tail, logarithmic)
        }
        super::Density::BetaShapes => {
            if !(1e-4..=0.9999).contains(&x) {
                return Err("active beta CDF threshold outside bounded domain");
            }
            let (a, b, z, direct) = if x <= 0.5 {
                (aa, bb, xx, super::Tail::Lower)
            } else {
                (bb, aa, one - xx, super::Tail::Upper)
            };
            let mut term = one;
            let mut sum = term;
            for n in 1..=256 {
                let k = J::constant(n as f64);
                term = term * (a + k - one) * (k - b) * z * (a + k).recip() * k.recip();
                sum = sum + term;
            }
            let log =
                a * z.ln() - a.ln() - a.lgamma()? - b.lgamma()? + (a + b).lgamma()? + sum.ln();
            finish_tail(log, direct, tail, logarithmic)
        }
    }
}
