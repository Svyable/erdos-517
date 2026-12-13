#!/usr/bin/env python3
"""Exact rational replay for the confluent residue-lane image.

Independent of the Lean proof: builds the value+derivative evaluation
matrix at z=+-1 over Q (fractions.Fraction), computes exact rank by
Gaussian elimination, and checks the rank formula
    rank = min(2, #distinct even exponents) + min(2, #distinct odd exponents)
for all exponent subsets of {0..9} of size <= 5, plus the exact
two-even-exponent image characterization and singleton lock on random
rational targets (deterministic seed).  Guards raise explicitly so the
checker still fails under `python3 -O`.
"""
import itertools
import random
import sys
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def confluent_matrix(exps):
    """Rows: value at 1, value at -1, derivative at 1, derivative at -1."""
    rows = []
    for z in (1, -1):
        rows.append([Fraction(z) ** j for j in exps])
    for z in (1, -1):
        row = []
        for j in exps:
            row.append(Fraction(j) * Fraction(z) ** (j - 1) if j >= 1
                       else Fraction(0))
        rows.append(row)
    return rows


def rank(mat):
    m = [row[:] for row in mat]
    if not m or not m[0]:
        return 0
    r = 0
    cols = len(m[0])
    for c in range(cols):
        piv = None
        for i in range(r, len(m)):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            break
    return r


def eval_target(exps, coeffs):
    mat = confluent_matrix(exps)
    return [sum(mat[i][j] * coeffs[j] for j in range(len(exps)))
            for i in range(4)]


def main():
    checked = 0
    for size in range(0, 6):
        for exps in itertools.combinations(range(10), size):
            evens = len({j for j in exps if j % 2 == 0})
            odds = len({j for j in exps if j % 2 == 1})
            expected = min(2, evens) + min(2, odds)
            got = rank(confluent_matrix(list(exps)))
            require(got == expected,
                    f"rank formula fails exps={exps} got={got} exp={expected}")
            checked += 1
    # Two even exponents: exact image (v, v, d, -d), exact coefficients.
    rng = random.Random(517)
    trials = 0
    for _ in range(300):
        a = 2 * rng.randrange(0, 20)
        b = a + 2 * rng.randrange(1, 20)
        v = Fraction(rng.randrange(-50, 51), rng.randrange(1, 12))
        d = Fraction(rng.randrange(-50, 51), rng.randrange(1, 12))
        ca = (b * v - d) / (b - a)
        cb = (d - a * v) / (b - a)
        out = eval_target([a, b], [ca, cb])
        require(out == [v, v, d, -d],
                f"two-even image fails a={a} b={b} out={out}")
        # Falsifier targets: value-opposite and derivative-equal.
        require(rank(confluent_matrix([a, b])) == 2, "rank must be 2")
        trials += 1
    # Singleton lock: image exactly (v, v, a v, -a v).
    for a in range(0, 40, 2):
        v = Fraction(rng.randrange(-30, 31), 7)
        out = eval_target([a], [v])
        require(out == [v, v, a * v, -a * v], f"singleton lock fails a={a}")
    # Negative controls: Hall slot count overcounts.
    require(rank(confluent_matrix([2, 4])) == 2,
            "{2,4} confluent rank must be 2, not 4")
    require(rank(confluent_matrix([2])) == 1,
            "{2} confluent rank must be 1, not 2")
    require(rank(confluent_matrix([0, 2, 4, 6])) == 2,
            "four even exponents still rank 2 at +-1")
    print(f"OK rank subsets={checked} two-even trials={trials} singleton=20")
    return 0


if __name__ == "__main__":
    sys.exit(main())
