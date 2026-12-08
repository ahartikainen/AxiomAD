#!/usr/bin/env python3
"""Independent exact-rational challenge of the finite binary64 certificate API.

The oracle derives neighboring values from Python's binary64 decoder, compares
exact fractions (squared midpoints for sqrt), and does not use Rust's scaled
integer comparator. Hardware results are candidates, never the oracle.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import random
import struct
import subprocess

SIGN = 1 << 63
MAX = 0x7FEFFFFFFFFFFFFF
MASK = SIGN - 1
NAMES = ("neg", "square", "reciprocal", "add", "sub", "mul", "div", "sqrt", "fma")
ARITY = (1, 1, 1, 2, 2, 2, 2, 1, 3)


def value(word):
    return struct.unpack(">d", word.to_bytes(8, "big"))[0]


def word(x):
    return int.from_bytes(struct.pack(">d", x), "big")


def fraction(w):
    return Fraction.from_float(value(w))


def oracle(op, a, b, c, out):
    if op >= len(NAMES) or (out & MASK) > MAX:
        return False
    if any((w & MASK) > MAX for w in (a, b, c)[:ARITY[op]]):
        return False
    if op == 0:
        return out == a ^ SIGN
    x = fraction(a)
    y = fraction(b) if ARITY[op] >= 2 else Fraction(0)
    z = fraction(c) if ARITY[op] == 3 else Fraction(0)
    sa, sb, sc = (bool(w & SIGN) for w in (a, b, c))
    if op == 1:
        exact, zero_sign = x * x, False
    elif op == 2:
        if not x:
            return False
        exact, zero_sign = 1 / x, sa
    elif op == 3:
        exact, zero_sign = x + y, sa and sb
    elif op == 4:
        exact, zero_sign = x - y, sa and not sb
    elif op == 5:
        exact, zero_sign = x * y, sa != sb
    elif op == 6:
        if not y:
            return False
        exact, zero_sign = x / y, sa != sb
    elif op == 7:
        if x < 0:
            return False
        exact, zero_sign = x, sa
    else:
        exact, zero_sign = x * y + z, (sa != sb) and sc
    sign = exact < 0 if exact else zero_sign
    if bool(out & SIGN) != sign:
        return False
    k = out & MASK
    middle = fraction(k)
    lower = (fraction(k - 1) + middle) / 2 if k else Fraction(0)
    upper = (middle + (fraction(k + 1) if k < MAX else Fraction(2)**1024)) / 2
    if op == 7:
        lower, upper = lower**2, upper**2
    exact = abs(exact)
    return lower < exact < upper or (not k & 1 and exact in (lower, upper))


def candidate(op, a, b, c):
    x, y, z = map(value, (a, b, c))
    try:
        if op == 0:
            return a ^ SIGN
        if op == 1:
            return word(x * x)
        if op == 2:
            return word(1 / x)
        if op == 3:
            return word(x + y)
        if op == 4:
            return word(x - y)
        if op == 5:
            return word(x * y)
        if op == 6:
            return word(x / y)
        if op == 7:
            return word(math.sqrt(x))
        if op == 8:
            # Exact FMA candidate, rounded only at conversion to binary64.
            if hasattr(math, "fma"):
                return word(math.fma(x, y, z))
            v = fraction(a) * fraction(b) + fraction(c)
            if not v:
                return SIGN if bool(a & SIGN) != bool(b & SIGN) and c & SIGN else 0
            return word(float(v))
    except (ValueError, ZeroDivisionError, OverflowError):
        return word(math.nan)
    return 0


def corpus(count, seed):
    rng = random.Random(seed)
    values = [0, 1, 2, 3, (1 << 52) - 1, 1 << 52, (1 << 52) + 1,
              word(0.5), word(1.0), word(1.0) + 1, word(1.0) - 1,
              word(2.0), word(2.0) - 1, word(3.0), MAX - 1, MAX,
              MAX + 1, MAX + 2, MASK]
    values = values + [v | SIGN for v in values]
    for op, arity in enumerate(ARITY):
        inputs = [(a, b, c) for a in values for b in (values if arity >= 2 else [0])
                  for c in ([0, word(-1.0), b ^ SIGN, 1] if arity == 3 else [0])]
        for i in range(count):
            if i % 2:
                # Nearby exponents plus deliberately different signs and
                # cancellation; makes add/FMA alignment-admissible cases common.
                a = word(math.ldexp(rng.uniform(-2, 2), rng.randint(-480, 480)))
                b = word(math.ldexp(rng.uniform(-2, 2), rng.randint(-12, 12)))
                c = word(value(a) * rng.uniform(-2, 2))
            else:
                a, b, c = (rng.getrandbits(64) for _ in range(3))
            inputs.append((a, b, c))
        for a,b,c in inputs:
            o = candidate(op,a,b,c)
            for k in {o, o ^ 1, o ^ SIGN, (o + 1) % (1 << 64), (o - 1) % (1 << 64)}:
                yield op, a, b, c, k
    yield 9, 0, 0, 0, 0
    yield 255, 0, 0, 0, 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--count", type=int, default=3000)
    p.add_argument("--seed", type=int, default=68)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    rows = list(corpus(args.count, args.seed))
    data = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    proc = subprocess.run([str(args.binary.resolve())], input=data, text=True, capture_output=True, check=True)
    answers = proc.stdout.splitlines()
    assert len(rows) == len(answers) and set(answers) <= {"0", "1"}
    stats = {name: Counter() for name in (*NAMES, "invalid_tag")}
    errors = []
    for row, answer in zip(rows, answers):
        op = row[0]
        expected = oracle(*row)
        got = answer == "1"
        name = NAMES[op] if op < len(NAMES) else "invalid_tag"
        key = ("accepted" if got else "rejected") + ("_correct" if expected else "_incorrect")
        stats[name][key] += 1
        if (got and not expected) or (expected and not got and op not in (3, 4, 8)):
            errors.append({"row": row, "accepted": got, "oracle": expected})
    report = {"seed": args.seed, "cases": len(rows), "by_operation": stats,
              "false_acceptances": sum(s["accepted_incorrect"] for s in stats.values()),
              "unexpected_outcomes": len(errors), "first_errors": errors[:20]}
    text = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(text + "\n")
    print(text)
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
