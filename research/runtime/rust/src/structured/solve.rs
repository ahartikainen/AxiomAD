//! Explicit triangular solves with differentiated substitution and implicit adjoints.
//! No inverse, dense expansion or derivative matrix is materialized.
use super::{Coeff, Dual, EvalResult};

#[derive(Debug)]
pub(super) struct Triangle {
    n: usize,
    lower: bool,
    entries: Vec<Coeff>,
    offsets: Vec<usize>,
}
fn sub(a: Dual, b: Dual) -> Dual {
    Dual {
        v: a.v - b.v,
        d: a.d - b.d,
    }
}
fn div(a: Dual, b: Dual) -> EvalResult<Dual> {
    if b.v == 0. {
        return Err("singular triangular solve".into());
    }
    let v = a.v / b.v;
    Dual {
        v,
        d: (a.d - v * b.d) / b.v,
    }
    .checked()
}
impl Triangle {
    pub(super) fn new(n: usize, lower: bool, entries: Vec<Coeff>) -> EvalResult<Self> {
        let mut offsets = vec![0];
        for i in 0..n {
            offsets.push(offsets[i] + if lower { i + 1 } else { n - i });
        }
        if offsets[n] != entries.len() {
            return Err("triangle storage length".into());
        }
        Ok(Self {
            n,
            lower,
            entries,
            offsets,
        })
    }
    fn row(&self, i: usize) -> impl Iterator<Item = (usize, Coeff)> + '_ {
        let start = if self.lower { 0 } else { i };
        self.entries[self.offsets[i]..self.offsets[i + 1]]
            .iter()
            .copied()
            .enumerate()
            .map(move |(j, a)| (start + j, a))
    }
    fn diag(&self, i: usize) -> Coeff {
        self.entries[if self.lower {
            self.offsets[i + 1] - 1
        } else {
            self.offsets[i]
        }]
    }
    pub(super) fn has_active(&self) -> bool {
        self.entries.iter().any(|a| matches!(a, Coeff::Active(_)))
    }
    pub(super) fn forward_scalar(&self, b: &[f64], c: &[f64], y: &mut [f64]) -> EvalResult<()> {
        for k in 0..self.n {
            let i = if self.lower { k } else { self.n - 1 - k };
            let mut r = b[i];
            for (j, a) in self.row(i) {
                if j != i {
                    r = super::finite(r - a.scalar(c) * y[j])?;
                }
            }
            let d = self.diag(i).scalar(c);
            if d == 0. {
                return Err("singular triangular solve".into());
            }
            y[i] = super::finite(r / d)?;
        }
        Ok(())
    }
    pub(super) fn reverse_scalar(
        &self,
        y: &[f64],
        c: &[f64],
        ca: &mut [f64],
        cs: &mut [bool],
        lambda: &mut [f64],
    ) -> EvalResult<()> {
        for k in 0..self.n {
            let i = if self.lower { self.n - 1 - k } else { k };
            let d = self.diag(i).scalar(c);
            if d == 0. {
                return Err("singular triangular solve".into());
            }
            let q = super::finite(lambda[i] / d)?;
            lambda[i] = q;
            for (j, a) in self.row(i) {
                if j != i {
                    lambda[j] = super::finite(lambda[j] - a.scalar(c) * q)?;
                }
                a.accum_scalar(ca, cs, -q * y[j])?;
            }
        }
        Ok(())
    }
    pub(super) fn forward(&self, b: &[Dual], c: &[Dual], y: &mut [Dual]) -> EvalResult<()> {
        for k in 0..self.n {
            let i = if self.lower { k } else { self.n - 1 - k };
            let mut r = b[i];
            for (j, a) in self.row(i) {
                if j != i {
                    r = sub(r, a.value(c).mul(y[j])).checked()?;
                }
            }
            y[i] = div(r, self.diag(i).value(c))?;
        }
        Ok(())
    }
    /// A^T lambda = w, then dL/dA_ij = -lambda_i y_j. Dual arithmetic
    /// differentiates both equations, including varying coefficient and seed directions.
    pub(super) fn reverse(
        &self,
        y: &[Dual],
        c: &[Dual],
        ca: &mut [Dual],
        cs: &mut [bool],
        lambda: &mut [Dual],
    ) -> EvalResult<()> {
        for k in 0..self.n {
            let i = if self.lower { self.n - 1 - k } else { k };
            let q = div(lambda[i], self.diag(i).value(c))?;
            lambda[i] = q;
            for (j, a) in self.row(i) {
                if j != i {
                    lambda[j] = sub(lambda[j], a.value(c).mul(q)).checked()?;
                }
                if let Coeff::Active(_) = a {
                    let t = q.mul(y[j]);
                    a.accumulate(ca, cs, Dual { v: -t.v, d: -t.d })?;
                }
            }
        }
        Ok(())
    }
}
