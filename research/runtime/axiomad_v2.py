"""Experimental portable V2 reference VM. No native compiler or executable loading.

The wire format represents the typed research IR. This independent scalar
lowering is deliberately not claimed to be a formally verified Rust/Python
refinement of the Lean compiler. It enables differential and certificate tests.
"""
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction
import math
import re

LIMIT = 1_000_000
LITERAL_LIMIT = 2**53 - 1
UNARY = {"neg", "square", "exp", "log", "inv", "softplus", "sigmoid"}


class InvalidProgram(ValueError):
    """Malformed portable input or invalid data shape."""


class DomainError(ValueError):
    """An operation is outside the runtime's supported numerical domain."""


def nat(text, limit=LIMIT):
    if not re.fullmatch(r"[0-9]+", text) or len(text) > 16:
        raise InvalidProgram(f"invalid natural number: {text!r}")
    n = int(text)
    if n > limit:
        raise InvalidProgram("resource limit")
    return n


def fraction(x):
    if isinstance(x, float) and not math.isfinite(x):
        raise DomainError("nonfinite input")
    return Fraction(x)


@dataclass(frozen=True, slots=True)
class Interval:
    """Exact rational endpoints; Decimal exp/ln endpoint contract is separate."""

    lo: Fraction
    hi: Fraction

    @classmethod
    def point(cls, x):
        q = fraction(x)
        return cls(q, q)

    def __add__(self, b):
        return Interval(self.lo + b.lo, self.hi + b.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, b):
        z = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(z), max(z))

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise DomainError("interval reciprocal crosses zero")
        return Interval(1/self.hi, 1/self.lo)

    def transcendental(self, op):
        if op == "log" and self.lo <= 0:
            raise DomainError("interval log requires a positive lower bound")
        # Deliberately bounded experimental policy: avoid unbounded decimal
        # exponent/rational allocations. Endpoints are rounded outward before
        # evaluating the monotonically increasing function. Decimal exp/ln
        # are correctly rounded to nearest; a further ulp is conservative.
        if max(abs(self.lo), abs(self.hi)) > 10**100 or (
            op == "exp" and max(abs(self.lo), abs(self.hi)) > 100
        ) or (op == "log" and self.lo < Fraction(1, 10**100)):
            raise DomainError("transcendental certificate outside supported range")
        result = []
        for x, rounding in ((self.lo, ROUND_FLOOR), (self.hi, ROUND_CEILING)):
            outer = Context(prec=60, rounding=rounding)
            arg = outer.divide(Decimal(x.numerator), Decimal(x.denominator))
            ctx = Context(prec=60, rounding=ROUND_HALF_EVEN)
            y = ctx.exp(arg) if op == "exp" else ctx.ln(arg)
            endpoint = ctx.next_minus(y) if rounding == ROUND_FLOOR else ctx.next_plus(y)
            if not endpoint.is_finite():
                raise DomainError("nonfinite certificate endpoint")
            # Decimal.next_minus(0) can have a huge negative exponent. Zero
            # is exact for log(1), so no widening is needed for that argument.
            if op == "log" and arg == 1:
                endpoint = Decimal(0)
            result.append(Fraction(endpoint))
        return Interval(*result)

    def error(self, approximate):
        x = fraction(approximate)
        return max(abs(x-self.lo), abs(x-self.hi))


@dataclass(frozen=True, slots=True)
class Node:
    op: str
    a: int = -1
    b: int = -1
    literal: Fraction | None = None

    def reads(self):
        if self.op in {"add", "mul"}:
            return (self.a, self.b)
        if self.op in UNARY:
            return (self.a,)
        return ()


class Builder:
    """Ordered exact-key CSE plus exact fixed-coefficient folding."""

    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.folded = 0
        self.shared = 0

    def emit(self, op, a=-1, b=-1, literal=None):
        if op in {"add", "mul", "neg", "square"}:
            x = self.nodes[a].literal
            y = self.nodes[b].literal if b >= 0 else None
            if x is not None and (b < 0 or y is not None):
                v = {"add": lambda: x+y, "mul": lambda: x*y,
                     "neg": lambda: -x, "square": lambda: x*x}[op]()
                self.folded += 1
                return self.const(v)
        node = Node(op, a, b, literal)
        if node in self.memo:
            self.shared += 1
            return self.memo[node]
        if len(self.nodes) >= LIMIT:
            raise InvalidProgram("scalar node limit")
        j = len(self.nodes)
        self.nodes.append(node)
        self.memo[node] = j
        return j

    def const(self, v):
        return self.emit("const", literal=fraction(v))

    def coeff(self, text, data, params):
        stack = []
        tokens = text.split(",")
        if len(tokens) > 256:
            raise InvalidProgram("coefficient token limit")
        for tok in tokens:
            fields = tok.split(":")
            if len(fields) == 3 and fields[0] == "l":
                if not re.fullmatch(r"-?[0-9]+", fields[1]):
                    raise InvalidProgram("invalid literal")
                a = nat(fields[1].removeprefix("-"), LITERAL_LIMIT)
                if fields[1].startswith("-"):
                    a = -a
                b = nat(fields[2], LITERAL_LIMIT)
                if not b:
                    raise InvalidProgram("zero denominator")
                stack.append(self.const(Fraction(a, b)))
            elif len(fields) == 2 and fields[0] in {"d", "p"}:
                i = nat(fields[1]); pool = data if fields[0] == "d" else params
                if i >= len(pool):
                    raise InvalidProgram("coefficient address out of range")
                stack.append(pool[i])
            elif tok in {"+", "*"} and len(stack) >= 2:
                b, a = stack.pop(), stack.pop()
                stack.append(self.emit("add" if tok == "+" else "mul", a, b))
            elif tok == "~" and stack:
                stack.append(self.emit("neg", stack.pop()))
            else:
                raise InvalidProgram(f"invalid coefficient token: {tok!r}")
        if len(stack) != 1:
            raise InvalidProgram("invalid coefficient stack")
        return stack[0]

    def sum(self, ids):
        acc = self.const(0)
        for i in ids:
            acc = self.emit("add", acc, i)
        return acc


@dataclass(frozen=True, slots=True)
class Plan:
    nodes: tuple
    param_ids: tuple
    input_ids: tuple
    input_shapes: tuple
    output_ids: tuple
    shared: int
    folded: int
    last_use: tuple

    def run(self, params, inputs, direction=None, seed=None, input_direction=None,
            seed_direction=None, *, backend="float", checkpoint=None):
        """Primal, JVP, VJP and derivative of VJP; optional block replay.

        Checkpointing retains live scalar frontiers at block boundaries.
        Logical slot counts are measured, not native allocation byte counts.
        """
        return execute(self, params, inputs, direction, seed, input_direction,
                       seed_direction, backend, checkpoint)


def prepare(text, data):
    lines = [line for line in text.split("\n") if line]
    if len(lines) < 3 or len(lines) > 100002 or lines[0] != "AXIOMAD 2":
        raise InvalidProgram("unsupported version or malformed header")
    header = lines[1].split(" ")
    if len(header) < 3 or header[0] != "inputs":
        raise InvalidProgram("invalid input header")
    d, p = nat(header[1]), nat(header[2])
    shapes = tuple(nat(x) for x in header[3:])
    if len(data) != d or p + sum(shapes) > LIMIT:
        raise InvalidProgram("data shape or input limit")
    b = Builder()
    params = tuple(b.emit("param", i) for i in range(p))
    input_ids = tuple(b.emit("input", i) for i in range(sum(shapes)))
    fixed = tuple(b.const(x) for x in data)
    regs = []
    k = 0
    for n in shapes:
        regs.append(input_ids[k:k+n]); k += n

    def ref(s):
        i = nat(s)
        if i >= len(regs):
            raise InvalidProgram("invalid register reference")
        return regs[-1-i]

    # Input shapes are most-recent-first in the wire format.
    regs.reverse()
    output = None
    for line in lines[2:]:
        ts = line.split(" ")
        if output is not None:
            raise InvalidProgram("instructions after output")
        op = ts[0]
        if op == "output" and len(ts) == 2:
            output = ref(ts[1]); continue
        if op == "copy" and len(ts) == 2:
            v = ref(ts[1])
        elif op == "sum" and len(ts) == 2:
            v = (b.sum(ref(ts[1])),)
        elif op == "unary" and len(ts) == 3 and ts[2] in UNARY:
            v = tuple(b.emit(ts[2], a) for a in ref(ts[1]))
        elif op == "add" and len(ts) == 3:
            a, c = ref(ts[1]), ref(ts[2])
            if len(a) != len(c):
                raise InvalidProgram("add shape mismatch")
            v = tuple(b.emit("add", x, y) for x, y in zip(a, c, strict=True))
        elif op == "mat" and len(ts) >= 4:
            src = ref(ts[1]); m, n = nat(ts[2]), nat(ts[3])
            if n != len(src) or m*n > LIMIT or len(ts) != 4+m*n:
                raise InvalidProgram("matrix shape mismatch")
            rows = []
            for i in range(m):
                terms = []
                for j, a in enumerate(src):
                    c = b.coeff(ts[4+i*n+j], fixed, params)
                    # Only exact fixed zeros are skipped. The earlier vector
                    # instructions, including partial guards, still execute.
                    if b.nodes[c].literal != 0:
                        terms.append(b.emit("mul", c, a))
                rows.append(b.sum(terms))
            v = tuple(rows)
        else:
            raise InvalidProgram(f"invalid instruction: {line!r}")
        regs.append(v)
    if output is None:
        raise InvalidProgram("missing output")
    last = list(range(len(b.nodes)))
    for i, node in enumerate(b.nodes):
        for r in node.reads():
            last[r] = i
    for r in output:
        last[r] = len(b.nodes)
    return Plan(tuple(b.nodes), params, input_ids, shapes, output, b.shared, b.folded, tuple(last))


@dataclass(frozen=True, slots=True)
class Dual:
    value: object
    tangent: object

    def __add__(self, b):
        return Dual(self.value+b.value, self.tangent+b.tangent)

    def __neg__(self):
        return Dual(-self.value, -self.tangent)

    def __mul__(self, b):
        return Dual(self.value*b.value, self.tangent*b.value+self.value*b.tangent)


@dataclass(frozen=True, slots=True)
class Result:
    value: tuple
    jvp: tuple
    gradient: tuple
    hvp: tuple
    input_gradient: tuple
    input_hvp: tuple
    stats: dict


def _inverse(x):
    if isinstance(x, Interval):
        return x.inverse()
    if x == 0:
        raise DomainError("reciprocal of zero")
    return 1/x


def _trans(op, x):
    if isinstance(x, Interval):
        return x.transcendental(op)
    if isinstance(x, Fraction):
        raise DomainError("transcendental not supported by rational backend")
    if op == "log" and x <= 0:
        raise DomainError("log requires positive argument")
    try:
        return math.exp(x) if op == "exp" else math.log(x)
    except (ValueError, OverflowError) as exc:
        raise DomainError(str(exc)) from exc


def unary(op, x, one, two, zero):
    a, d = x.value, x.tangent
    if op == "neg":
        y, s, c = -a, -one, zero
    elif op == "square":
        y, s, c = a*a, two*a, two
    elif op == "exp":
        y = s = c = _trans(op, a)
    elif op == "log":
        y = _trans(op, a); s = _inverse(a); c = -(s*s)
    elif op == "inv":
        y = _inverse(a); s = -(y*y); c = two*y*y*y
    elif op in {"softplus", "sigmoid"}:
        if isinstance(a, Interval):
            # Independent exact-real formulas; the bounded interval exp/ln
            # contract still applies (extreme arguments may reject).
            p = _inverse(one + _trans("exp", -a))
            q = _inverse(one + _trans("exp", a))
            v = _trans("log", one + _trans("exp", a)) if op == "softplus" else p
        elif isinstance(a, Fraction):
            raise DomainError("transcendental not supported by rational backend")
        else:
            e = math.exp(-abs(a)); den = 1+e
            p, q = (1/den, e/den) if a >= 0 else (e/den, 1/den)
            v = max(0., a) + math.log1p(e) if op == "softplus" else p
        if op == "softplus": y, s, c = v, p, p*q
        else: y, s, c = v, p*q, p*q*(q + (-p))
    else:
        raise AssertionError(op)
    return Dual(y, s*d), Dual(s, c*d)


def execute(plan, params, inputs, direction, seed, input_direction, seed_direction,
            backend, checkpoint):
    if backend == "float":
        def cast(x):
            try:
                v = float(x)
            except (OverflowError, ValueError) as exc:
                raise DomainError(str(exc)) from exc
            if not math.isfinite(v):
                raise DomainError("nonfinite numerical value")
            return v
    elif backend == "rational":
        cast = fraction
    elif backend == "interval":
        cast = Interval.point
    else:
        raise ValueError("unknown backend")
    if len(params) != len(plan.param_ids) or tuple(map(len, inputs)) != plan.input_shapes:
        raise InvalidProgram("parameter or input shape mismatch")
    if direction is None:
        direction = [0]*len(params)
    if input_direction is None:
        input_direction = [[0]*n for n in plan.input_shapes]
    if seed is None:
        if len(plan.output_ids) != 1:
            raise InvalidProgram("non-scalar output requires explicit seed")
        seed = [1]
    if seed_direction is None:
        seed_direction = [0]*len(seed)
    if (len(direction) != len(params) or tuple(map(len, input_direction)) != plan.input_shapes
            or len(seed) != len(plan.output_ids) or len(seed_direction) != len(seed)):
        raise InvalidProgram("direction or seed shape mismatch")
    zero, one, two = cast(0), cast(1), cast(2)
    z = Dual(zero, zero)
    xp = [Dual(cast(a), cast(b)) for a, b in zip(params, direction, strict=True)]
    xv = [Dual(cast(a), cast(b)) for aa, bb in zip(inputs, input_direction, strict=True)
          for a, b in zip(aa, bb, strict=True)]
    seeds = [Dual(cast(a), cast(b)) for a, b in zip(seed, seed_direction, strict=True)]
    count = len(plan.nodes)
    block = (count or 1) if checkpoint is None else checkpoint
    if not isinstance(block, int) or block <= 0:
        raise ValueError("checkpoint must be a positive integer")
    block = min(block, max(1, count))
    stats = {"nodes": count, "forward_evals": 0, "replay_evals": 0,
             "saved_duals": 0, "peak_primal_duals": 0, "peak_adjoint_duals": 0}

    def check(v):
        if backend == "float" and not (math.isfinite(v.value) and math.isfinite(v.tangent)):
            raise DomainError("nonfinite primal or tangent")
        return v

    def node_value(i, values):
        a = plan.nodes[i]; op = a.op
        if op == "const":
            return Dual(cast(a.literal), zero)
        if op == "param":
            return xp[a.a]
        if op == "input":
            return xv[a.a]
        if op == "add":
            return check(values[a.a]+values[a.b])
        if op == "mul":
            return check(values[a.a]*values[a.b])
        value, slope = unary(op, values[a.a], one, two, zero)
        check(slope)
        return check(value)

    def measure(saved, values):
        stats["peak_primal_duals"] = max(stats["peak_primal_duals"], saved+len(values))

    starts = list(range(0, count, block))
    saved, values, snapshots = 0, {}, []
    for start in starts:
        if checkpoint is not None:
            snapshots.append(dict(values)); saved += len(values)
        end = min(start+block, count)
        for i in range(start, end):
            values[i] = node_value(i, values); stats["forward_evals"] += 1
            measure(saved, values)
            if checkpoint is not None:
                for r in set((*plan.nodes[i].reads(), i)):
                    if plan.last_use[r] == i:
                        values.pop(r)
    stats["saved_duals"] = saved
    out = tuple(values[i] for i in plan.output_ids)
    adj = {}

    def accum(i, v):
        adj[i] = check(adj.get(i, z)+v)
        stats["peak_adjoint_duals"] = max(stats["peak_adjoint_duals"], len(adj))

    for i, w in zip(plan.output_ids, seeds, strict=True):
        accum(i, w)
    pg = [z]*len(xp); ig = [z]*len(xv)
    for start in reversed(starts):
        end = min(start+block, count)
        if checkpoint is not None:
            values = snapshots.pop(); saved -= len(values)
            for i in range(start, end):
                values[i] = node_value(i, values); stats["replay_evals"] += 1
                measure(saved, values)
        for i in range(end-1, start-1, -1):
            w = adj.pop(i, None)
            if w is None:
                continue
            n = plan.nodes[i]
            if n.op == "param":
                pg[n.a] = w
            elif n.op == "input":
                ig[n.a] = w
            elif n.op == "add":
                accum(n.a, w); accum(n.b, w)
            elif n.op == "mul":
                accum(n.a, w*values[n.b]); accum(n.b, w*values[n.a])
            elif n.op in UNARY:
                _, slope = unary(n.op, values[n.a], one, two, zero)
                accum(n.a, w*slope)
    return Result(tuple(v.value for v in out), tuple(v.tangent for v in out),
                  tuple(v.value for v in pg), tuple(v.tangent for v in pg),
                  tuple(v.value for v in ig), tuple(v.tangent for v in ig), stats)


def certify(plan, params, inputs, direction=None, seed=None, *, tolerance=1e-8):
    """A posteriori certificate for all outputs of the tested scalar graph.

    Float results are interpreted as exact binary rational numbers. The
    independent interval evaluation encloses the ideal scalar arithmetic
    under the Decimal endpoint contract. This is not a Lean proof of this
    Python implementation or of the machine's exp/log implementation.
    """
    approx = plan.run(params, inputs, direction, seed)
    enclosure = plan.run(params, inputs, direction, seed, backend="interval")
    fields = ("value", "jvp", "gradient", "hvp", "input_gradient", "input_hvp")
    errors = {name: tuple(box.error(v) for box, v in zip(getattr(enclosure, name),
                 getattr(approx, name), strict=True)) for name in fields}
    tol = fraction(tolerance)
    return approx, errors, all(e <= tol for es in errors.values() for e in es)
