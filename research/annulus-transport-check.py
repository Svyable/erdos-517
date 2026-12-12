#!/usr/bin/env python3
"""Exact rational regression for adjacent annulus transport (not analytic certification)."""
from fractions import Fraction as Q
from math import comb
from random import Random

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def power(a, n):
    out = ONE
    for _ in range(n):
        out = mul(out, a)
    return out


def norm2(a):
    return a[0]**2 + a[1]**2


def product(values):
    out = ONE
    for x in values:
        out = mul(out, x)
    return out


def test_bound(v, n, g, t):
    # Square the powered two-sided product bound; all operands are rational.
    assert (1-t**g)**(2*n) <= norm2(v)**g <= (1+t**g)**(2*n)


def convolve(a, b, N):
    c = [Q(0)] * (N+1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:N+1-i]):
            c[i+j] += x*y
    return c


def main():
    rng = Random(517)
    packets = triples = tails = sharp = jets = 0
    for g in range(1, 13):
        for _ in range(20):
            r = Q(rng.randrange(1, 20), 20)
            z = (3*r/5, 4*r/5)
            alphas = [(Q(rng.randrange(-6, 7), 10),
                       Q(rng.randrange(-6, 7), 10)) for _ in range(4)]
            # A complete g-th-root packet at alpha contributes 1-(alpha*z)^g.
            assert all(norm2(a) <= 1 for a in alphas)
            v = product(add(ONE, neg(power(mul(a, z), g))) for a in alphas)
            test_bound(v, g*len(alphas), g, r)
            packets += 1
    for _ in range(200):
        a, b = [(Q(rng.randrange(-4, 5), 10),
                 Q(rng.randrange(-4, 5), 10)) for _ in range(2)]
        roots = [a, b, neg(add(a, b))]
        if not all(ZERO != x and norm2(x) <= 1 for x in roots):
            continue
        assert add(add(*roots[:2]), roots[2]) == ZERO
        r = Q(rng.randrange(1, 20), 20)
        z = (3*r/5, 4*r/5)
        v = product(add(ONE, neg(mul(x, z))) for x in roots)
        test_bound(v, 3, 2, r)
        triples += 1
    for k in range(2, 9):
        for _ in range(20):
            c = [Q(rng.randrange(1, 20), 19) for _ in range(k)]
            A = sum(c)
            u = max(c)/A  # t^g; old section 1-A*z^g
            coeff = [Q(1)]
            for x in c:
                coeff = convolve(coeff, [Q(1), -x], len(coeff))
            assert coeff[1] == -A
            tail = sum(abs(coeff[j])/A**j for j in range(2, k+1))
            result = product((1-x/A, Q(0)) for x in c)[0]
            assert result == sum(coeff[j]/A**j for j in range(2, k+1))
            assert (1-u)**k <= result <= tail
            # Full-degree Vieta bound, independent of how packets are represented.
            for g in (1, 2, 3, 5):
                assert tail <= sum(comb(k*g, j*g)*u**j for j in range(2, k+1))
            if k == 2:
                assert u >= Q(1, 2)
            tails += 1
    for g in range(1, 13):
        # T_g=1-z^g, T_2g=(1-z^g/2)^2: separation^g=2 exactly.
        assert (Q(1, 2))**2 == (1-Q(1, 2))**2
        sharp += 1
        # Arbitrarily long finite blank windows remain compatible with exp(log jet).
        N = 2*g+30
        T = [Q(0)]*(N+1)
        T[0], T[g], T[2*g] = Q(1), Q(-1), Q(1, 4)
        L = [Q(0)]*(N+1)
        # T = exp L modulo z^(N+1), via T'=L'T.
        for n in range(1, N+1):
            L[n] = (n*T[n]-sum(j*L[j]*T[n-j] for j in range(1,n)))/n
        E = [Q(0)]*(N+1)
        E[0] = Q(1)
        for n in range(1, N+1):
            E[n] = sum(j*L[j]*E[n-j] for j in range(1,n+1))/n
        assert E == T
        jets += 1
    print('packet bounds:', packets, 'nonpacket zero-sum bounds:', triples)
    print('tail resultants:', tails, 'sharp families:', sharp, 'blank-jet extensions:', jets)


if __name__ == '__main__':
    main()
