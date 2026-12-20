from fractions import Fraction as Q
from itertools import product
from math import gcd

# Exact Gaussian-rational arithmetic.
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,t): return (a[0]*t,a[1]*t)
def div(a,b):
    d=b[0]**2+b[1]**2
    assert d>0
    return scale(mul(a,(b[0],-b[1])),1/d)
def power(a,n):
    b=(Q(1),Q(0))
    for _ in range(n): b=mul(b,a)
    return b

def logder(packets,z):
    # z T'(z)/T(z) for T=prod(1-c z^g).
    v=(Q(0),Q(0))
    for g,c in packets:
        w=scale(power(z,g),-c)
        v=add(v,scale(div(w,add((Q(1),Q(0)),w)),g))
    return v[0]

ncheck=0
for g,h,c,d,r,unit,s in product(range(1,5),range(1,5),[Q(1),Q(-2)],[Q(3),Q(-1)], [Q(3,2),Q(2),Q(3),Q(5)],[(Q(1),Q(0)),(Q(0),Q(1)),(Q(3,5),Q(4,5))],range(1,5)):
    z=scale(unit,r)
    n=g+h; gap=min(g,h); v=r**(-gap)
    old=logder([(g,c),(h,d)],z)
    assert old<=n/(1-v)
    ncheck+=1
    if v<=Q(s,2*n+s):
        # Test monomial and a genuine multi-term repair block.
        for blocks in [[],[(2,Q(-1))],[(1,Q(2)),(3,Q(-1))]]:
            new=n+s+logder(blocks,z)
            assert new-old>=Q(s,2)
            ncheck+=1

# Exact cyclic filter: formal character orbit has zero trace unless trivial.
# For a nontrivial character, multiplying by its value shifts the multiset;
# the geometric-series identity then annihilates the trace in C.
fchecks=0
for q in range(1,65):
    for m in range(1,65):
        K=q//gcd(q,m)
        for k in range(1,65):
            assert ((m*k)%q==0)==(k%K==0)
            fchecks+=1
# Exact finite partial-sum majorant and triangular-area implication.
for K in range(1,65):
    acc=Q(0)
    for j in range(1,101):
        acc+=Q(1,(K*j)**2)
        assert acc<=Q(2,K*K)
for s,l in product(range(1,20),[Q(1,3),Q(1),Q(7,3),Q(5)]):
    # Integral of l-s*t from 0 to l/s, exact antiderivative.
    end=l/s
    area=l*end-Q(s,2)*end**2
    assert area==l*l/(2*s)
    for K in range(1,10):
        if l>Q(4,K): assert area>Q(8,s*K*K)
# Beyond-first-breach negative Jensen example T=1-2z^q, Q=(1-z^q)^2.
# Let r^q=7/4. The radius threshold is r^q>=3/2.
y=Q(7,4)
assert y>Q(3,2) and y<2
assert y*y/(2*y-1)>1  # |U/T|>1 at positive real point
assert y/2==Q(7,8)<1  # exp(J_Q-J_T), genuine negative Jensen drop
print('BREACH_TRANSPORT_CONTROL_PASS',ncheck,'derivative checks;',fchecks,'character checks; exact sums, area and breach controls')
