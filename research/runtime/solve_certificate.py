"""Exact-rational a posteriori bound for a single triangular solution.

Coefficients, right-hand side and reported solution denote their supplied
numbers exactly (float means its binary64 value). This certifies the primal
solution for that matrix, not its formation, AD or all future inputs.
"""
from dataclasses import dataclass
from fractions import Fraction
from axiomad_v2 import fraction, DomainError, InvalidProgram


@dataclass(frozen=True)
class SolveCertificate:
    accepted: bool
    residual: tuple
    error_bounds: tuple
    max_error: Fraction


def certify_triangle(rows, rhs, reported, *, lower=True, tolerance=1e-8):
    n = len(rhs)
    if n > 128 or len(rows) != n or len(reported) != n:
        raise InvalidProgram("triangle certificate size or shape")
    tol = fraction(tolerance)
    if tol < 0: raise ValueError("negative certificate tolerance")
    def bounded(x):
        q = fraction(x)
        if max(q.numerator.bit_length(), q.denominator.bit_length()) > 65536:
            raise DomainError("triangle certificate rational budget")
        return q
    b, z = list(map(bounded, rhs)), list(map(bounded, reported))
    packed = []
    for i, row in enumerate(rows):
        if len(row) != (i+1 if lower else n-i):
            raise InvalidProgram("triangle certificate row shape")
        vals = tuple(map(bounded, row))
        packed.append(dict(zip(range(0 if lower else i, i+1 if lower else n), vals, strict=True)))
        if not packed[i][i]: raise DomainError("singular triangle")
    residual = tuple(bounded(b[i]-sum(a*z[j] for j,a in packed[i].items())) for i in range(n))
    e = [Fraction(0)]*n
    for i in (range(n) if lower else reversed(range(n))):
        e[i] = bounded((abs(residual[i])+sum(abs(a)*e[j] for j,a in packed[i].items() if j!=i))/abs(packed[i][i]))
    maximum = max(e, default=Fraction(0))
    return SolveCertificate(maximum<=tol, residual, tuple(e), maximum)
