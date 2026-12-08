#!/usr/bin/env python3
"""Check actual storage-guard decisions against exact dyadic rational arithmetic."""
import argparse
import csv
from fractions import Fraction
import json
import math
from pathlib import Path
import struct


def decode(word):
    return struct.unpack('>d', bytes.fromhex(word))[0]


def check(path):
    counts = dict(records=0, accepted=0, conservative_rejections=0, false_acceptances=0)
    with path.open(newline='') as stream:
        for row in csv.DictReader(stream):
            x, y, a, r = (decode(row[key]) for key in ('original','candidate','absolute','relative'))
            accepted = {'0': False, '1': True}[row['accepted']]
            allowed = False
            if all(math.isfinite(z) for z in (x,y,a,r)) and a >= 0 and r >= 0:
                if x == 0:
                    allowed = row['original'] == row['candidate']
                else:
                    allowed = abs(Fraction(x)-Fraction(y)) <= Fraction(a)+Fraction(r)*abs(Fraction(x))
            counts['records'] += 1
            counts['accepted'] += accepted
            counts['conservative_rejections'] += allowed and not accepted
            counts['false_acceptances'] += accepted and not allowed
    if counts['records'] != 59015:
        raise ValueError('incomplete storage fixture')
    return counts


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('trace', type=Path)
    result = check(p.parse_args().trace)
    print(json.dumps(result, indent=2))
    raise SystemExit(int(result['false_acceptances'] != 0))
