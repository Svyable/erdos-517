from fractions import Fraction as F
from random import Random

def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def abs2(z): return z[0]**2+z[1]**2

def check(roots,radii,Q,L):
    # roots normalized so distinguished root is 1, all radii exact.
    p=[(F(len(roots)),F(0))]
    powers=[(F(1),F(0)) for _ in roots]
    for m in range(1,2*Q*L+1):
        powers=[mul(a,b) for a,b in zip(powers,roots)]
        p.append((sum(z[0] for z in powers),sum(z[1] for z in powers)))
    counts=[0]*len(p)
    total=F(0)
    for q in range(Q,2*Q+1):
        edge=sum(2*t**q/(1+t**q) for t in radii[1:])
        weighted_real=sum(F(L+1-k,L+1)*p[k*q][0] for k in range(1,L+1))
        assert 2*weighted_real>=L-edge
        energy=sum(F(L+1-k,L+1)*abs2(p[k*q]) for k in range(1,L+1))
        assert 2*L*energy>=max(F(0),L-edge)**2
        total+=energy
        for k in range(1,L+1): counts[k*q]+=1
    transport=sum(c*abs2(z) for c,z in zip(counts,p))
    edgeQ=sum(2*t**Q/(1+t**Q) for t in radii[1:])
    assert transport>=total>=F(Q+1,2*L)*max(F(0),L-edgeQ)**2

rng=Random(517)
phases=[(F(1),F(0)),(F(-1),F(0)),(F(0),F(1)),(F(0),F(-1)),(F(3,5),F(4,5)),(F(-3,5),F(4,5)),(F(5,13),F(-12,13))]
for _ in range(160):
    ts=[F(1)]+[F(rng.randint(1,12),12) for _ in range(rng.randint(0,14))]
    roots=[(F(1),F(0))]+[tuple(t*x for x in rng.choice(phases)) for t in ts[1:]]
    check(roots,ts,rng.randint(1,6),rng.randint(1,12))
print('160 exact rational reflected-moment and transport cases passed')
