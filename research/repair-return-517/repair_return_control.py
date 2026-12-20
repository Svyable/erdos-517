from fractions import Fraction as Q
from math import comb, gcd
from itertools import combinations


def mul(a, b, lo, hi):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            if lo <= i+j <= hi:
                c[i+j] = c.get(i+j, Q(0)) + x*y
    return {i:x for i,x in c.items() if x}


def inverse(b, N):
    c = [Q(1)]
    for j in range(1, N+1):
        c.append(-sum(v*c[j-d] for d,v in b.items() if 0<d<=j))
    return {i:x for i,x in enumerate(c) if x}


def check(b, u, K):
    # b(w) is normalized reciprocal section; u(z) is normalized repair.
    H = K*max(u)
    inv = inverse(b,H)
    one = {0:Q(1)}
    assert mul(b,inv,0,H)==one
    # Independent finite Laurent evaluation and reciprocal-power convolution.
    laurent = mul(u,{-i:v for i,v in inv.items()},-H,H)
    lp = ip = up = one
    semigroup = {0}
    for j in range(1,H+1):
        if any(j-d in semigroup for d in b if d>0):
            semigroup.add(j)
    shifts = {0}
    coeff = []
    first_return = None
    for k in range(1,K+1):
        lp = mul(lp,laurent,-H,H)
        ip = mul(ip,inv,0,H)
        up = mul(up,u,0,H)
        shifts = {i+s for i in shifts for s in u}
        v = sum(x*ip.get(j,0) for j,x in up.items())
        assert v==lp.get(0,0)
        if not (shifts & semigroup):
            assert v==0
        elif first_return is None:
            first_return=k
        coeff.append((-1)**k*v/Q(k))
    return first_return, coeff


count=0
for n in range(2,13):
    for s in range(1,9):
        k0=n//gcd(n,s)
        first,c=check({0:Q(1),n:Q(-1)},{s:Q(-1)},k0)
        assert first==k0 and all(x==0 for x in c[:-1])
        assert c[-1]==Q(comb(k0+k0*s//n-1,k0*s//n),k0)
        count+=1
# Multiple repair shifts, mixed coefficients and sparse top deficits.
for n in range(3,9):
    for d in range(1,n):
        for ss in combinations(range(1,5),2):
            check({0:Q(1),d:Q(2,3),n:Q(-1,2)},
                  {ss[0]:Q(1,3),ss[1]:Q(-2,5)},5)
            count+=1
# Semigroup return is necessary, not sufficient: signed cancellation.
first,c=check({0:Q(1),1:Q(1),3:Q(1)},{1:Q(1),2:Q(1)},3)
assert first==1 and c[0]==0
# Square-support arithmetic obstruction: bounded p cannot return.
for j in range(2,151):
    s=2*j+1
    D=[j*j-i*i for i in range(j)]
    P=0
    while 9*(P+1)**2+(P+1)<2*j:
        P+=1
    semigroup={0}
    for m in range(1,P*s+1):
        if any(m-d in semigroup for d in D if d<=m):
            semigroup.add(m)
    assert all(p*s not in semigroup for p in range(1,P+1))
print('REPAIR_RETURN_CONTROL_PASS',count,'Laurent fixtures; 149 square masks; cancellation control')
