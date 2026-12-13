#!/usr/bin/env python3
"""Exact rational regressions for uniform radial Fourier defects.
These test finite grids, not the continuum or the entire-function theorem.
"""
from fractions import Fraction as Q
from math import gcd
from random import Random


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def quarter(i, N):
    return sum(4*i > j*N for j in (1, 2, 3))


def envelope(N, c, r):
    w = {i: Q(abs(a))*r**i for i, a in c.items() if a}
    E = sum(v*v for v in w.values())
    H = {q: Q(0) for q in range(N//2+1, N+1)}
    for i in w:
        for j in w:
            q = j-i
            if q in H:
                require((quarter(i, N), quarter(j, N)) in ((0,2),(0,3),(1,3)), 'quarter partition')
                H[q] += 2*w[i]*w[j]/E
    require(all(0 <= h <= 1 for h in H.values()), 'matching bound')
    return H


def check(N, c, radii):
    k = sum(a != 0 for a in c.values())
    maxima = {q: Q(0) for q in range(N//2+1, N+1)}
    for r in radii:
        H = envelope(N, c, r)
        for q, h in H.items():
            maxima[q] = max(maxima[q], h)
        rev = {N-i:a for i,a in c.items()}
        require(H == envelope(N,rev,1/r), 'padded reversal')
    require(sum(maxima.values()) <= 2*k, 'uniform envelope on sampled radii')
    require(sum(h*h for h in maxima.values()) <= 2*k, 'second moment on sampled radii')
    return maxima


def log_null(N, B):
    # x=r^N=1-2^-L. The exact cyclic product is (1-x^(q/g))^g.
    # Test product < 2^(-B q), equivalent to sampled log mean < -B log 2.
    L = B*N + N.bit_length() + 1
    x = Q(1) - Q(1,2**L)
    count = 0
    for q in range(N//2+1,N):
        require(N%q != 0, 'collision-free two-term residue')
        g = gcd(N,q)
        product = (1-x**(q//g))**g
        require(0 < product < Q(1,2**(B*q)), 'arbitrarily negative sampled log')
        count += 1
    return count


def main():
    rng = Random(517)
    radii = [Q(1,8),Q(1,3),Q(1,2),Q(3,4),Q(1),Q(4,3),Q(2),Q(3),Q(8)]
    cases = 0
    for N in range(1,81):
        for _ in range(8):
            k = rng.randint(1,min(N+1,12))
            c = {i:rng.choice([-1,1])*2**rng.randrange(0,25) for i in rng.sample(range(N+1),k)}
            check(N,c,radii)
            cases += 1
    # Sharp local pair: all r have a collision at q=N but max is 1.
    require(check(16,{0:1,16:-1},radii)[16] == 1, 'sharp matching boundary')
    require(all(v == 0 for v in check(17,{8:1},radii).values()), 'monomial boundary')
    # Construct an exact crossover far outside the standard radius grid.
    N=32
    c={0:2**320,N:1}
    require(check(N,c,[Q(2)**10])[N] == 1, 'extreme radial concentration')
    # Two separate quarter-pair crossovers; all moduli may be tested adaptively.
    check(100,{0:1,25:2**60,75:2**10,100:1},radii+[Q(2)**2,Q(1,4)])
    log_checks=sum(log_null(N,B) for N in (3,4,5,8,13,21,34,55) for B in (1,3,9))
    print(f'PASS: {cases} seeded prefix cases, 4 explicit controls, {log_checks} exact log-null modulus checks; normal/optimized safe')


if __name__ == '__main__':
    main()
