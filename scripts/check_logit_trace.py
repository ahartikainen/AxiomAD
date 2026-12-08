#!/usr/bin/env python3
"""Independent, high-precision sampled comparison, not a formal machine proof.

Decode the reported binary64 words exactly. Decimal precision is deliberately
large enough for log(1+exp(-512)) without cancellation at the tail.
"""
import argparse
import csv
import json
import struct
from decimal import Decimal, localcontext


def decode(word):
    return Decimal.from_float(struct.unpack(">d", bytes.fromhex(word))[0])


def check(path):
    report = {}
    with open(path, newline="", encoding="utf-8") as source, localcontext() as ctx:
        ctx.prec = 320
        for row in csv.DictReader(source):
            x = decode(row["eta_bits"])
            n = Decimal(row["rows"])
            y = Decimal(row["y"])
            if not x.is_finite() or abs(x) > 512 or y not in (0, 1) or n not in (4, 8):
                raise ValueError(f"invalid trace input: {row}")
            sign = 2 * y - 1
            margin = sign * x
            q = (-abs(margin)).exp()
            inv = 1 / (1 + q)
            log = (1 + q).ln()
            value = min(margin, 0) - log
            score = sign * (q * inv if margin >= 0 else inv)
            curvature = -q * inv * inv
            key = row["backend"]
            layout = row.get("layout", "row-major")
            width = {"Avx2": 4, "Avx512": 8}.get(key)
            if layout == "blocked" and width is not None:
                width = 8
            if layout not in ("row-major", "blocked") or width != n:
                raise ValueError(f"invalid packet backend or width: {row}")
            rec = report.setdefault(key, {"points": 0, "max_relative": [Decimal(0)] * 3})
            for i, (field, exact) in enumerate(zip(("value_bits", "gradient_bits", "hvp_bits"), (value, score, curvature))):
                observed = decode(row[field])
                exact *= n
                if not observed.is_finite():
                    raise ValueError(f"nonfinite result: {row}")
                error = abs(observed-exact) / abs(exact)
                if error > Decimal("8e-15"):
                    raise ValueError(f"sample outside tolerance: {field} {error} {row}")
                rec["max_relative"][i] = max(rec["max_relative"][i], error)
            rec["points"] += 1
    if not report:
        raise ValueError("trace contains no supported SIMD samples")
    return {k: {"points": v["points"], "max_relative": [float(x) for x in v["max_relative"]]} for k,v in report.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace")
    args = parser.parse_args()
    print(json.dumps(check(args.trace), indent=2, sort_keys=True))
