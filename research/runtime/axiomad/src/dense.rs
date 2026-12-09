//! Dense derivative helpers over the public JVP/VJP/HVP interface. No new AD
//! engine, implicit policy change, numerical symmetrization or finite differences.
use crate::{Error, Method, Result, Workspace};

/// Default upper bound on the number of entries in one dense derivative.
pub const MAX_DENSE_ENTRIES: usize = 1_000_000;
/// Prevent accidental thousands-to-millions of complete graph sweeps.
pub const MAX_DENSE_SWEEPS: usize = 4096;

/// Owned row-major derivative matrix. Jacobian rows are output coordinates;
/// columns are active input coordinates. Hessian rows and columns use the
/// same compact active-input order. Empty active input axes are supported.
#[derive(Clone, Debug, PartialEq)]
pub struct DenseMatrix {
    rows: usize,
    cols: usize,
    values: Vec<f64>,
}
impl DenseMatrix {
    fn zero(rows: usize, cols: usize, sweeps: usize) -> Result<Self> {
        let size = rows
            .checked_mul(cols)
            .filter(|&n| n <= MAX_DENSE_ENTRIES)
            .ok_or(Error::ResourceLimit("dense derivative entries"))?;
        if sweeps > MAX_DENSE_SWEEPS {
            return Err(Error::ResourceLimit("dense derivative sweeps"));
        }
        Ok(Self {
            rows,
            cols,
            values: vec![0.; size],
        })
    }
    pub fn rows(&self) -> usize {
        self.rows
    }
    pub fn cols(&self) -> usize {
        self.cols
    }
    pub fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
    pub fn into_vec(self) -> Vec<f64> {
        self.values
    }
    pub fn row(&self, i: usize) -> Option<&[f64]> {
        if i >= self.rows {
            return None;
        }
        let start = i * self.cols;
        Some(&self.values[start..start + self.cols])
    }
    pub fn get(&self, i: usize, j: usize) -> Option<f64> {
        self.row(i)?.get(j).copied()
    }
}

impl Workspace<'_> {
    /// Dense Jacobian using the smaller number of forward/reverse sweeps.
    /// An empty active axis requires only a primal-domain validation. A failed
    /// sweep rejects the complete matrix; no partially filled result escapes.
    pub fn jacobian(&mut self, inputs: &[f64]) -> Result<DenseMatrix> {
        self.plan().validate(Method::Jacobian, inputs)?;
        let (m, n) = (self.plan().output_len(), self.plan().active_len());
        let mut result = DenseMatrix::zero(m, n, m.min(n))?;
        if n == 0 {
            self.value(inputs)?;
        } else if n < m {
            let mut direction = vec![0.; n];
            for j in 0..n {
                direction[j] = 1.;
                let col = self.jvp(inputs, &direction)?.tangent;
                for (i, v) in col.into_iter().enumerate() {
                    result.values[i * n + j] = v;
                }
                direction[j] = 0.;
            }
        } else {
            let mut seed = vec![0.; m];
            for i in 0..m {
                seed[i] = 1.;
                let row = self.vjp(inputs, &seed)?.gradient;
                result.values[i * n..(i + 1) * n].copy_from_slice(&row);
                seed[i] = 0.;
            }
        }
        Ok(result)
    }
    /// Dense Hessian of a scalar objective, one HVP per active coordinate.
    /// No post-hoc averaging: each computed column is retained independently.
    pub fn hessian(&mut self, inputs: &[f64]) -> Result<DenseMatrix> {
        self.plan().validate(Method::Hessian, inputs)?;
        let n = self.plan().active_len();
        let mut result = DenseMatrix::zero(n, n, n)?;
        if n == 0 {
            self.value(inputs)?;
        } else {
            let mut direction = vec![0.; n];
            for j in 0..n {
                direction[j] = 1.;
                let col = self.hvp(inputs, &direction)?.product;
                for (i, v) in col.into_iter().enumerate() {
                    result.values[i * n + j] = v;
                }
                direction[j] = 0.;
            }
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dense_resource_limits_and_empty_rows() {
        assert!(DenseMatrix::zero(usize::MAX, 2, 1).is_err());
        assert!(DenseMatrix::zero(MAX_DENSE_ENTRIES + 1, 1, 1).is_err());
        assert!(DenseMatrix::zero(1, 1, MAX_DENSE_SWEEPS + 1).is_err());
        let empty = DenseMatrix::zero(2, 0, 0).unwrap();
        assert_eq!(empty.row(1), Some([].as_slice()));
        assert_eq!(empty.row(2), None);
        assert_eq!(empty.get(0, 0), None);
    }
}
