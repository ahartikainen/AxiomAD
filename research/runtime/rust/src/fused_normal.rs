//! Explicit experimental scalar/vector normal reduction. No automatic IR
//! rewrite: this evaluates a different floating-point operation schedule.
//! Caller supplies nonaliasing gradient buffers; empty means inactive.
use crate::{finite, EvalResult};

#[derive(Clone, Copy, Debug)]
pub struct Normal<'a> {
    pub y: &'a [f64],
    pub mu: &'a [f64],
    pub sigma: &'a [f64],
    /// Keep the -log(sigma) contribution (required in normalized mode).
    pub log_scale: bool,
    /// Keep the -log(2*pi)/2 contribution.
    pub constant: bool,
}

const LOG_SQRT_2PI: f64 = 0.918_938_533_204_672_7;

fn at(xs: &[f64], i: usize) -> f64 {
    xs[if xs.len() == 1 { 0 } else { i }]
}

fn add_partial(xs: &mut [f64], i: usize, x: f64) -> EvalResult<()> {
    if !xs.is_empty() {
        let j = if xs.len() == 1 { 0 } else { i };
        xs[j] = finite(xs[j] + x)?;
    }
    Ok(())
}

impl Normal<'_> {
    /// Evaluate one nonempty, finite broadcast-compatible normal reduction.
    /// `grad` is ordered (y, mu, sigma), each buffer either matching the
    /// original argument length or empty. The caller must derive target masks
    /// and activity from model semantics, never from numeric gradient values.
    /// On error the output buffers may be partially written. No allocation.
    pub fn value_gradient(self, mut grad: [&mut [f64]; 3]) -> EvalResult<f64> {
        let args = [self.y, self.mu, self.sigma];
        let n = args.iter().map(|x| x.len()).max().unwrap_or(0);
        if n == 0
            || args.iter().any(|a| a.len() != 1 && a.len() != n)
            || args.iter().any(|a| a.is_empty())
            || grad
                .iter()
                .zip(args)
                .any(|(g, a)| !g.is_empty() && g.len() != a.len())
        {
            return Err("normal shape mismatch or empty reduction".into());
        }
        for a in args {
            for &x in a {
                finite(x)?;
            }
        }
        if self.sigma.iter().any(|&s| s <= 0.) {
            return Err("normal requires positive scale".into());
        }
        for g in &mut grad {
            g.fill(0.);
        }
        let shared = self.sigma.len() == 1;
        let shared_inv = if shared { 1. / self.sigma[0] } else { 0. };
        // If a reciprocal overflows, a direct division can still be valid.
        // Do not turn 0 * infinity into a spurious NaN on that path.
        let use_inv = shared && shared_inv.is_finite() && shared_inv != 0.;
        let mut ssq = 0.;
        let mut logs = 0.;
        let keep = if self.log_scale { 1. } else { 0. };
        for i in 0..n {
            let s = at(self.sigma, i);
            let r = finite(at(self.y, i) - at(self.mu, i))?;
            let z = finite(if use_inv { r * shared_inv } else { r / s })?;
            let zz = finite(z * z)?;
            ssq = finite(ssq + zz)?;
            if self.log_scale && !shared {
                logs = finite(logs + s.ln())?;
            }
            if !grad[0].is_empty() || !grad[1].is_empty() {
                let m = finite(if use_inv { z * shared_inv } else { z / s })?;
                add_partial(grad[0], i, -m)?;
                add_partial(grad[1], i, m)?;
            }
            if !shared && !grad[2].is_empty() {
                add_partial(grad[2], i, (zz - keep) / s)?;
            }
        }
        if shared {
            if self.log_scale {
                logs = finite(n as f64 * self.sigma[0].ln())?;
            }
            if !grad[2].is_empty() {
                grad[2][0] = finite((ssq - keep * n as f64) / self.sigma[0])?;
            }
        }
        let c = if self.constant {
            n as f64 * LOG_SQRT_2PI
        } else {
            0.
        };
        finite(-0.5 * ssq - logs - c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64) {
        assert!((a - b).abs() <= 1e-12 * (1. + b.abs()), "{a} != {b}");
    }

    #[test]
    fn broadcasts_and_masks() {
        let y = [1., 3., -2.];
        let mu = [0.5];
        let sigma = [2.];
        let mut gy = [0.; 3];
        let mut gm = [0.];
        let mut gs = [0.];
        let model = Normal {
            y: &y,
            mu: &mu,
            sigma: &sigma,
            log_scale: true,
            constant: true,
        };
        let val = model.value_gradient([&mut gy, &mut gm, &mut gs]).unwrap();
        close(val, -0.5 * 3.1875 - 3. * 2_f64.ln() - 3. * LOG_SQRT_2PI);
        assert_eq!(gy, [-0.125, -0.625, 0.625]);
        assert_eq!(gm, [0.125]);
        close(gs[0], (3.1875 - 3.) / 2.);
        let model = Normal {
            log_scale: false,
            constant: false,
            ..model
        };
        close(
            model.value_gradient([&mut [], &mut gm, &mut gs]).unwrap(),
            -0.5 * 3.1875,
        );
        close(gs[0], 3.1875 / 2.);
    }

    #[test]
    fn vector_scales_and_guards() {
        let mut g = [0.; 2];
        let mut m = [0.];
        let mut s = [0.; 2];
        let model = Normal {
            y: &[1., 2.],
            mu: &[0.],
            sigma: &[1., 2.],
            log_scale: true,
            constant: false,
        };
        close(
            model.value_gradient([&mut g, &mut m, &mut s]).unwrap(),
            -1. - 2_f64.ln(),
        );
        assert_eq!(g, [-1., -0.5]);
        assert_eq!(m, [1.5]);
        assert_eq!(s, [0., 0.]);
        for sigma in [&[0.][..], &[-1.], &[f64::NAN], &[], &[1., 2., 3.]] {
            assert!(Normal { sigma, ..model }
                .value_gradient([&mut [], &mut [], &mut []])
                .is_err());
        }
        assert!(model.value_gradient([&mut [0.], &mut [], &mut []]).is_err());
        // Reciprocal overflows but r/s=0 is well defined; inactive derivatives
        // must not introduce a new failure in the value-only path.
        let tiny = Normal {
            y: &[0.],
            mu: &[0.],
            sigma: &[f64::from_bits(1)],
            log_scale: true,
            constant: true,
        };
        assert!(tiny
            .value_gradient([&mut [], &mut [], &mut []])
            .unwrap()
            .is_finite());
        assert!(tiny.value_gradient([&mut [], &mut [], &mut [0.]]).is_err());
    }
}
