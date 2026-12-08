#!/usr/bin/env python3
"""Exact smoke checks for the spectral blank-window lemma; not the proof."""
from fractions import Fraction as F
from random import Random
from math import factorial

def check(p, q, limit):
    m, d = len(p)-1, len(q)
    assert p[-1] and q[-1] and d > 0
    a = [F(1)] # normalize constant term of Q to zero
    for k in range(1, limit+d):
        a.append(sum((j*q[j-1]*a[k-j] for j in range(1,min(k,d)+1)),F(0))/k)
    b = [sum((p[j]*a[k-j] for j in range(min(k,m)+1)),F(0)) for k in range(limit+d)]
    # Form T,U,V,W directly by matching the padded coefficient window.
    T = [[F(p[m+i-j]) if i<=j<=i+m else F(0) for j in range(d)] for i in range(d)]
    U = [[F(p[m+i-d-j]) if i<=d+j<=i+m else F(0) for j in range(m)] for i in range(d)]
    L = [[F((d+i-j)*q[d+i-j-1]) if 1<=d+i-j<=d else F(0)
          for j in range(d+m)] for i in range(m)]
    # Eliminate T, writing x=R*y with R=-T^{-1}U.
    R = [[F(0) for _ in range(m)] for _ in range(d)]
    for i in reversed(range(d)):
        for j in range(m):
            R[i][j] = (-U[i][j]-sum(T[i][k]*R[k][j] for k in range(i+1,d)))/T[i][i]
    # Recurrence says n*y_i=(m-d-i)*y_i + L_i*(x,y).
    H = [[(m-d-i if i==j else 0)+L[i][d+j]+sum(L[i][k]*R[k][j] for k in range(d))
          for j in range(m)] for i in range(m)]
    bad = [n for n in range(limit) if not any(b[n:n+d])]
    assert len(bad)<=m
    for n in bad:
        y = [a[k] if k>=0 else F(0) for k in range(n-m+d,n+d)]
        assert any(y)
        assert all(sum(H[i][j]*y[j] for j in range(m))==n*y[i] for i in range(m))
    return bad

if __name__ == "__main__":
    rng = Random(517)
    for _ in range(120):
        d,m = rng.randint(1,5),rng.randint(0,7)
        p = [rng.randint(-2,2) for _ in range(m)] + [rng.choice([-2,-1,1,2])]
        q = [rng.randint(-2,2) for _ in range(d-1)] + [rng.choice([-2,-1,1,2])]
        check(p,q,35)
    for d in range(1,6):
        for J in range(1,5):
            p = [F((-1)**(k//d),factorial(k//d)) if k%d==0 else F(0) for k in range(d*J+1)]
            assert check(p,[0]*(d-1)+[1],d*(J+3))==list(range(1,d*J+1))
    print("120 exact test cases and 20 sharp constructions passed.")
