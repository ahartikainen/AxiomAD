"""Opt-in augmented QR prototype for fixed-data homoskedastic normal GLMs.

This is not a certified floating-point transform or part of the Stan importer.
NumPy is an optional research dependency. No Gram matrix or subtraction of
large squared norms. The residual is retained by the orthogonal factorization.
"""
import numpy as np


def _data(x, y):
    x, y = np.asarray(x, dtype=np.float64), np.asarray(y, dtype=np.float64)
    if x.ndim != 2 or y.shape != (x.shape[0],) or not x.shape[0] or not x.shape[1]:
        raise ValueError('invalid regression shape')
    if not np.all(np.isfinite(x)) or not np.all(np.isfinite(y)):
        raise ValueError('nonfinite data')
    return x, y


class AugmentedQR:
    def __init__(self, x, y):
        x, y = _data(x, y)
        self.n, self.p = x.shape
        if self.n <= self.p:
            raise ValueError('compression requires N > P')
        # [X y] = Q [R z; 0 rho]. Keeping rho avoids yTy-zTz cancellation.
        r = np.linalg.qr(np.column_stack((x, y)), mode='r')
        self.r = r[:self.p, :self.p].copy()
        self.z = r[:self.p, self.p].copy()
        self.rho = float(r[self.p, self.p])
        if not np.all(np.isfinite(r)):
            raise ValueError('nonfinite factorization')

    def value_gradient(self, beta, log_sigma):
        """Normalized log likelihood in (beta, log_sigma); NO transform Jacobian."""
        b = np.asarray(beta, dtype=np.float64)
        if b.shape != (self.p,) or not np.all(np.isfinite(b)) or not np.isfinite(log_sigma):
            raise ValueError('invalid parameters')
        sigma = np.exp(float(log_sigma))
        if not np.isfinite(sigma) or sigma <= 0:
            raise ValueError('invalid scale')
        u = (self.z-self.r@b)/sigma
        tail = self.rho/sigma
        ssq = float(u@u + tail*tail)
        value = -0.5*ssq-self.n*(float(log_sigma)+0.5*np.log(2*np.pi))
        g = np.r_[self.r.T@u/sigma, ssq-self.n]
        if not np.isfinite(value) or not np.all(np.isfinite(g)):
            raise ValueError('nonfinite likelihood or gradient')
        return value, g


def direct(x, y, beta, log_sigma):
    """Baseline for already validated data and moderate finite parameters."""
    sigma = np.exp(log_sigma)
    z = (y-x@beta)/sigma
    ssq = z@z
    return (-0.5*ssq-len(y)*(log_sigma+0.5*np.log(2*np.pi)),
            np.r_[x.T@z/sigma, ssq-len(y)])
