#!/usr/bin/env python3
"""Independent exact-integer oracle for finite binary64 add, sub, and FMA.

Uses bit_length and quotient/remainder rounding, not the native midpoint search.
"""
import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess

SIGN = 1 << 63
MASK = (1 << 52) - 1
INF = 2047 << 52


def finite(w):
    return w & INF != INF


def integer(w):
    """Signed binary64 in units of 2**-1074."""
    e = (w >> 52) & 2047
    f = w & MASK
    n = f if e == 0 else ((1 << 52) + f) << (e - 1)
    return -n if w & SIGN else n


def quantize(n, zero_sign):
    """Round signed integer in units of 2**-2148 to nearest-even binary64."""
    negative = n < 0 or (n == 0 and zero_sign)
    m = abs(n)
    shift = max(1074, m.bit_length() - 53)
    q, rem = divmod(m, 1 << shift)
    half = 1 << (shift - 1)
    q += rem > half or (rem == half and q & 1)
    if q == 1 << 53:
        q >>= 1
        shift += 1
    if q < 1 << 52:
        w = q
    elif shift - 1074 + 1 >= 2047:
        w = INF
    else:
        w = ((shift - 1074 + 1) << 52) | (q & MASK)
    return w | (SIGN if negative else 0)


def expected(op, a, b, c):
    if not finite(a) or not finite(b) or (op == "fma" and not finite(c)):
        return None
    if op == "sub":
        b ^= SIGN
    if op == "fma":
        return quantize(integer(a) * integer(b) + (integer(c) << 1074),
                        bool((a ^ b) & c & SIGN))
    return quantize((integer(a) + integer(b)) << 1074, bool(a & b & SIGN))


def fixtures(count, seed):
    rng = random.Random(seed)
    edge = [0, SIGN, 1, SIGN | 1, MASK, MASK + 1, 0x3fe0000000000000,
            0x3ff0000000000000, 0x3ff0000000000001, 0x4000000000000000,
            INF - 1, SIGN | (INF - 1), INF, SIGN | INF, INF | 1]
    for a, b in itertools.product(edge, repeat=2):
        yield "add", a, b, 0
        yield "sub", a, b, 0
        for c in edge:
            yield "fma", a, b, c
    for e in range(2047):
        a = (e << 52) | (rng.getrandbits(64) & (SIGN | MASK))
        for b in [1, SIGN | 1, INF - 1, a ^ SIGN, rng.getrandbits(64)]:
            yield "add", a, b, 0
            yield "sub", a, b, 0
            yield "fma", a, b, rng.getrandbits(64)
    for _ in range(count):
        a, b, c = (rng.getrandbits(64) for _ in range(3))
        for op in ("add", "sub", "fma"):
            yield op, a, b, c


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("probe", type=Path)
    p.add_argument("--count", type=int, default=10000)
    p.add_argument("--seed", type=int, default=971098)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    cases = list(fixtures(args.count, args.seed))
    data = "".join(f"{op} {a:016x} {b:016x} {c:016x}\n" for op, a, b, c in cases)
    result = subprocess.run([str(args.probe.resolve())], input=data, text=True,
                            capture_output=True, check=True, timeout=300)
    lines = result.stdout.splitlines()
    if len(lines) != len(cases):
        raise ValueError(f"incorrect output count: {len(lines)} != {len(cases)}")
    stats = {op: {"accepted": 0, "nonfinite_rejected": 0, "infinity": 0} for op in ("add", "sub", "fma")}
    for (op, a, b, c), line in zip(cases, lines):
        actual = None if line == "none" else int(line, 16)
        wanted = expected(op, a, b, c)
        if actual != wanted:
            raise AssertionError((op, hex(a), hex(b), hex(c), actual, wanted))
        stats[op]["accepted" if wanted is not None else "nonfinite_rejected"] += 1
        if wanted is not None and wanted & ~SIGN == INF:
            stats[op]["infinity"] += 1
    report = {"status": "passed", "cases": len(cases), "seed": args.seed, "operations": stats}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
