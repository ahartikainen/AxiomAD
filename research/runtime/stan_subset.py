"""Strictly allowlisted PosteriorDB source-specific V2 lowering.

This is not a Stan parser. Only the exact three source hashes from the
PosteriorDB 1.1.0 study are accepted. Outputs are unconstrained log targets
up to additive constants independent of the parameters, with the positive
scale transform's log-Jacobian included. Data are fixed at preparation.
"""
from dataclasses import dataclass
from fractions import Fraction
import hashlib

from axiomad_v2 import InvalidProgram, fraction, prepare

SOURCE_SHA256 = {
    "eight_schools_centered": "ccaf2d7beed22602f62f276cd4096194ab5de5b5c1d6bb2bae9a3655a3845c05",
    "eight_schools_noncentered": "b28d5326b1936cce0014c98c2591d1ba5c1d21987ea5a5d0d9c074c6d6ce9253",
    "blr": "e6407c4391ab11c0b59f17f3a04132df87aa69b7dae459e173036f16f9e8b161",
}
POSTERIORDB_REVISION = "299b77cfbf813ba581620622b2826592512b5d98"


def lit(x):
    q = Fraction(x)
    return f"l:{q.numerator}:{q.denominator}"


def par(i):
    return f"p:{i}"


def plus(a, b):
    return f"{a},{b},+"


def times(a, b):
    return f"{a},{b},*"


def neg(a):
    return f"{a},~"


class WireBuilder:
    def __init__(self, p):
        self.p = p
        self.data = []
        self.sizes = [1]  # constant input [1]
        self.lines = []

    def fixed(self, x):
        i = len(self.data)
        self.data.append(fraction(x))
        return f"d:{i}"

    def ref(self, r):
        return len(self.sizes)-1-r

    def emit(self, line, size):
        i = len(self.sizes)
        self.sizes.append(size)
        self.lines.append(line)
        return i

    def mat(self, r, rows):
        n, m = self.sizes[r], len(rows)
        if any(len(row) != n for row in rows):
            raise InvalidProgram("translator matrix shape")
        ts = ["mat", str(self.ref(r)), str(m), str(n)]
        ts.extend(c for row in rows for c in row)
        return self.emit(" ".join(ts), m)

    def vec(self, coefficients, r=0):
        return self.mat(r, [[c] for c in coefficients])

    def unary(self, r, op):
        return self.emit(f"unary {self.ref(r)} {op}", self.sizes[r])

    def add(self, a, b):
        if self.sizes[a] != self.sizes[b]:
            raise InvalidProgram("translator addition shape")
        return self.emit(f"add {self.ref(a)} {self.ref(b)}", self.sizes[a])

    def sum(self, r):
        return self.emit(f"sum {self.ref(r)}", 1)

    def sumsq(self, r):
        return self.sum(self.unary(r, "square"))

    def scale(self, r, c):
        if self.sizes[r] != 1:
            raise InvalidProgram("scale expects scalar")
        return self.mat(r, [[lit(c)]])

    def finish(self, r):
        text = "\n".join(["AXIOMAD 2", f"inputs {len(self.data)} {self.p} 1", *self.lines,
                          f"output {self.ref(r)}", ""])
        return text, tuple(self.data)


@dataclass(frozen=True)
class Lowered:
    model: str
    text: str
    data: tuple
    param_names: tuple

    def prepare(self):
        return prepare(self.text, self.data)


def _nat_data(data, key):
    v = data[key]
    if type(v) is not int or v < 0:
        raise InvalidProgram(f"invalid Stan integer data {key}")
    return v


def _eight_schools(model, data):
    j = _nat_data(data, "J")
    y = tuple(map(fraction, data["y"]))
    sig = tuple(map(fraction, data["sigma"]))
    if len(y) != j or len(sig) != j or any(s <= 0 for s in sig):
        raise InvalidProgram("eight schools data shape or nonpositive sigma")
    b = WireBuilder(j+2)
    mu, log_tau = par(j), par(j+1)
    t = b.vec([log_tau]); tau = b.unary(t, "exp")
    prior_mu = b.scale(b.sumsq(b.vec([times(mu, lit(Fraction(1, 5)))])), Fraction(-1, 2))
    tau5 = b.scale(tau, Fraction(1, 5))
    prior_tau = b.unary(b.unary(b.add(b.unary(tau5, "square"), 0), "log"), "neg")
    y_scaled = [b.fixed(v/s) for v, s in zip(y, sig, strict=True)]
    invsig = [b.fixed(1/s) for s in sig]
    if model == "eight_schools_centered":
        invtau = b.unary(b.unary(t, "neg"), "exp")
        centered = [plus(par(i), neg(mu)) for i in range(j)]
        prior_resid = b.vec(centered, invtau)
        prior_theta = b.add(b.scale(b.sumsq(prior_resid), Fraction(-1, 2)), b.scale(t, -j))
        obs = b.vec([plus(y_scaled[i], neg(times(par(i), invsig[i]))) for i in range(j)])
        prefix = "theta"
    else:
        prior_theta = b.scale(b.sumsq(b.vec([par(i) for i in range(j)])), Fraction(-1, 2))
        baseline = b.vec([plus(y_scaled[i], neg(times(mu, invsig[i]))) for i in range(j)])
        offset = b.vec([neg(times(par(i), invsig[i])) for i in range(j)], tau)
        obs = b.add(baseline, offset)
        prefix = "theta_trans"
    likelihood = b.scale(b.sumsq(obs), Fraction(-1, 2))
    target = b.add(b.add(b.add(prior_mu, prior_tau), b.add(prior_theta, likelihood)), t)
    text, fixed = b.finish(target)
    return Lowered(model, text, fixed, tuple(f"{prefix}[{i+1}]" for i in range(j)) + ("mu", "log_tau"))


def _blr(data):
    n, d = _nat_data(data, "N"), _nat_data(data, "D")
    y = tuple(map(fraction, data["y"]))
    x = tuple(tuple(map(fraction, row)) for row in data["X"])
    if len(x) != n or len(y) != n or any(len(row) != d for row in x):
        raise InvalidProgram("blr data shape")
    b = WireBuilder(d+1)
    log_sigma = b.vec([par(d)])
    sigma = b.unary(log_sigma, "exp")
    invsigma = b.unary(b.unary(log_sigma, "neg"), "exp")
    beta = b.vec([par(i) for i in range(d)])
    # A polynomial residual coefficient is multiplied directly by the
    # nonlinear inverse-scale node. Reject wider expressions rather than
    # silently introducing a cancellation-prone polarization identity.
    if d <= 48:
        coefficients = []
        for v, row in zip(y, x, strict=True):
            c = b.fixed(v)
            for i, a in enumerate(row):
                c = plus(c, neg(times(b.fixed(a), par(i))))
            coefficients.append(c)
        scaled = b.vec(coefficients, invsigma)
        rss = b.sumsq(scaled)
    else:
        # Do not silently use the potentially unstable polarization path.
        raise InvalidProgram("blr lowering currently supports D <= 48")
    prior_beta = b.scale(b.sumsq(beta), Fraction(-1, 200))
    prior_sigma = b.scale(b.sumsq(sigma), Fraction(-1, 200))
    likelihood = b.add(b.scale(rss, Fraction(-1, 2)), b.scale(log_sigma, -n))
    target = b.add(b.add(prior_beta, prior_sigma), b.add(likelihood, log_sigma))
    text, fixed = b.finish(target)
    return Lowered("blr", text, fixed, tuple(f"beta[{i+1}]" for i in range(d)) + ("log_sigma",))


def lower_named(model, data):
    """Explicit audited-model construction (no source parsing)."""
    if model == "blr":
        return _blr(data)
    if model in SOURCE_SHA256:
        return _eight_schools(model, data)
    raise InvalidProgram("unsupported Stan model")


def translate(source: bytes, data):
    """Reject every unknown or modified source instead of guessing semantics."""
    digest = hashlib.sha256(source).hexdigest()
    model = next((name for name, value in SOURCE_SHA256.items() if value == digest), None)
    if model is None:
        raise InvalidProgram("unrecognized Stan source hash")
    return lower_named(model, data)
