"""Independent exact-real derivative contracts for an explicit normal reduction.

The rational oracle excludes log values (transcendental), but evaluates all
first/second derivatives exactly. Masks are explicit; no Stan overload claim.
"""
from fractions import Fraction
import math


def normal_partials(y, mu, sigma, *, log_scale=True, direction=None):
    """Return exact quadratic value, gradient and optional HVP, in argument order.

    Original argument widths are preserved, including broadcast cotangent sums.
    For log_scale=True the derivatives include -log(sigma); the returned value
    is ALWAYS only the quadratic term. No normalizing constant derivatives.
    """
    args = tuple(tuple(map(Fraction, a)) for a in (y, mu, sigma))
    n = max(map(len, args))
    if n == 0 or any(len(a) not in (1, n) for a in args):
        raise ValueError('nonempty broadcast-compatible arguments required')
    if any(s <= 0 for s in args[2]):
        raise ValueError('positive scale required')
    if direction is not None:
        direction = tuple(tuple(map(Fraction, a)) for a in direction)
        if tuple(map(len, direction)) != tuple(map(len, args)):
            raise ValueError('direction shape mismatch')
    grad = [[Fraction(0)] * len(a) for a in args]
    hvp = [[Fraction(0)] * len(a) for a in args]
    value = Fraction(0)
    k = int(log_scale)
    for i in range(n):
        j = tuple(0 if len(a) == 1 else i for a in args)
        yi, m, s = (a[t] for a, t in zip(args, j, strict=True))
        z = (yi - m) / s
        value -= z*z/2
        for g, t, v in zip(grad, j, (-z/s, z/s, (z*z-k)/s), strict=True):
            g[t] += v
        if direction is not None:
            dy, dm, ds = (a[t] for a, t in zip(direction, j, strict=True))
            dz = (dy-dm-z*ds)/s
            dg = (-dz/s+z*ds/s**2, dz/s-z*ds/s**2,
                  2*z*dz/s-(z*z-k)*ds/s**2)
            for h, t, v in zip(hvp, j, dg, strict=True):
                h[t] += v
    return value, tuple(map(tuple, grad)), (tuple(map(tuple, hvp)) if direction is not None else None)


def normal_float_reference(y, mu, sigma, *, log_scale=True, constant=True):
    """Slow reference; exact quadratic/gradient of the supplied binary64 values."""
    value, g, _ = normal_partials(y, mu, sigma, log_scale=log_scale)
    n = max(map(len, (y, mu, sigma)))
    log = (n*math.log(sigma[0]) if len(sigma) == 1 else math.fsum(map(math.log, sigma))) if log_scale else 0.
    c = n * (math.log(2*math.pi)/2) if constant else 0.
    return float(value)-log-c, tuple(tuple(map(float, a)) for a in g)
