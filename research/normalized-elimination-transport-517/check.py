from fractions import Fraction as Q
from math import comb, isqrt, prod
from itertools import combinations


def require(cond):
    if not cond:
        raise AssertionError('certificate failed')


def weight(i, E):
    return prod((Q(j-i, j) / Q(j-1, j)**i for j in E), start=Q(1))


steps = masks = packets = 0
for j in range(2, 75):
    for i in range(j):
        w = weight(i, [j])
        require(0 < w <= 1)
        require(1-w <= Q(3*i*(i-1), 2*j*j))
        if i+1 < j:
            require(w-weight(i+1, [j]) == Q(i, j*j)/Q(j-1, j)**(i+1))
        steps += 1
for m in range(1, 13):
    tail = range(m+1, m+8)
    for k in range(8):
        for E in combinations(tail, k):
            b = sum((Q(1,j*j) for j in E), Q(0))
            for i in range(m+1):
                w = weight(i, E)
                require(0 < w <= 1)
                require(1-w <= min(Q(1), Q(3*i*(i-1),2)*b))
                require(w == weight(i,E[:k//2])*weight(i,E[k//2:]))
                masks += 1
            delta = max((Q(sum(j<=t for j in E),t) for t in tail), default=Q(0))
            require(b <= 2*delta/m)
for m in [4,9,16,25,36,64,100,144,256,400]:
    L = isqrt(m)
    E = list(range(m+1,m+L+1))
    dilation = prod((Q(j,j-1) for j in E), start=Q(1))
    w = weight(m,E)
    require(dilation == Q(m+L,m))
    require(w == dilation**m / comb(m+L,L))
    require(comb(m+L,L) >= Q(m,L)**L)
    require(w*2**m > 3)
    packets += 1
# A=1+z/R with R=1: both top monomials dominate on |z|=2.
# Even a single high repair changes the top multiplier; empty repair fixes it.
require(weight(12,[]) == 1 and weight(12,[24]) < Q(9,10))
require(weight(1,[13,14]) == 1 and weight(0,[13,14]) == 1)
print(f'{steps} one-step, {masks} mask/weight, {packets} packet certificates passed; boundary and perturbation passed')
