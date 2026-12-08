#!/usr/bin/env python3
"""Exact replay for Hankel pole-count sanity checks; does not test tail limits."""
from fractions import Fraction as F
from math import factorial, prod

def determinant(mat):
    a = [list(map(F, row)) for row in mat]
    out, k = F(1), len(a)
    for i in range(k):
        j = next((j for j in range(i, k) if a[j][i]), None)
        if j is None:
            return F(0)
        if j != i:
            a[i], a[j] = a[j], a[i]
            out = -out
        pivot = a[i][i]
        out *= pivot
        for j in range(i+1, k):
            r = a[j][i] / pivot
            for q in range(i+1, k):
                a[j][q] -= r*a[i][q]
            a[j][i] = 0
    return out

def hankel(u, k, n):
    return determinant([[u(n+i+j) for j in range(k)] for i in range(k)])

def log_deriv(a, n):
    assert a(0) == 1
    u = []
    for k in range(n):
        u.append((k+1)*a(k+1)-sum(a(j)*u[k-j] for j in range(1,k+1)))
    return u

if __name__ == "__main__":
    # (1-2z)^2 (1-3z), two distinct roots.
    p = [1,-7,16,-12]
    a = lambda k: p[k] if k < len(p) else 0
    coeffs = log_deriv(a,48)
    assert coeffs == [-4*2**n-3*3**n for n in range(48)]
    for n in range(32):
        assert hankel(coeffs.__getitem__,2,n) == 12*6**n
        assert hankel(coeffs.__getitem__,3,n) == 0

    # F = exp(exp(z)-1) is zero-free, but log derivative exp(z)
    # has every leading shifted Hankel determinant nonzero.
    for k in range(1,10):
        for n in range(16):
            want = F((-1)**(k*(k-1)//2)*prod(factorial(j) for j in range(1,k)),
                     prod(factorial(n+i+k-1) for i in range(k)))
            assert want != 0
            assert hankel(lambda s: F(1,factorial(s)),k,n) == want

    print("64 polynomial checks and 144 nonvanishing factorial determinants passed.")
