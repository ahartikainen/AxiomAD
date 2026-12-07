"""Pointwise a posteriori certification of actual native results.

The independent reference encloses exact-real values and differential
quantities, with the existing Decimal exp/ln endpoint contract. This is a
conditional numerical certificate, not an IEEE proof or a fast error estimator.
"""
from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import tempfile

from axiomad_v2 import DomainError, InvalidProgram
from structured_reference import prepare_ideal

FIELDS = ("value", "jvp", "gradient", "hvp", "input_gradient", "input_hvp")


@dataclass(frozen=True)
class Certificate:
    accepted: bool
    max_error: Fraction
    errors: dict


def check_result(enclosure, result, tolerance):
    tol = Fraction(tolerance)
    if tol < 0:
        raise ValueError("negative certificate tolerance")
    errors = {}
    for field in FIELDS:
        values = result[field]
        boxes = getattr(enclosure, field)
        if len(values) != len(boxes):
            raise InvalidProgram("native output shape mismatch")
        if any(type(x) not in (int, float) or not math.isfinite(x) for x in values):
            raise DomainError("nonfinite or nonnumeric native output")
        errors[field] = tuple(box.error(float(x)) for box, x in zip(boxes, values, strict=True))
    largest = max((x for values in errors.values() for x in values), default=Fraction(0))
    return Certificate(largest <= tol, largest, errors)


def certified_run(binary, text, data, params, inputs, direction, seed, input_direction,
                  seed_direction, *, tolerance=1e-8, try_reassociate=True):
    """Return (chosen policy or None, native result or None, attempt report).

    Accept only after checking all six output vectors against the same ideal
    reference. If reassociation fails, try ordered; if neither passes, return
    no result. Fixed and active numeric inputs denote their binary64 values.
    No result is accepted if reference preparation/evaluation fails.
    """
    def floats(xs):
        out = list(map(float, xs))
        if not all(map(math.isfinite, out)):
            raise DomainError("nonfinite certificate input")
        return out
    data, params, direction, seed, seed_direction = map(floats, (data, params, direction, seed, seed_direction))
    inputs, input_direction = [[floats(x) for x in rows] for rows in (inputs, input_direction)]
    tol = Fraction(tolerance)
    if tol < 0:
        raise ValueError("negative certificate tolerance")
    plan = prepare_ideal(text, data)
    enclosure = plan.run(params, inputs, direction, seed, input_direction, seed_direction, backend="interval")
    flat = lambda rows: [x for row in rows for x in row]
    numeric = (data, params, flat(inputs), direction, seed, flat(input_direction), seed_direction)
    attempts = []
    with tempfile.TemporaryDirectory() as td:
        path = Path(td)/"program.axd"; path.write_text(text, encoding="ascii")
        for policy in (("reassociate", "ordered") if try_reassociate else ("ordered",)):
            args = [str(Path(binary).resolve()), policy, str(path), *[",".join(map(repr, x)) for x in numeric]]
            try:
                out = subprocess.run(args, capture_output=True, text=True, timeout=30, check=True)
                result = json.loads(out.stdout)
                cert = check_result(enclosure, result, tol)
            except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
                attempts.append((policy, str(exc))); continue
            attempts.append((policy, cert))
            if cert.accepted:
                return policy, result, attempts
    return None, None, attempts
