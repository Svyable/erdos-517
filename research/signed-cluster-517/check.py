from fractions import Fraction as F
from itertools import product

def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def sq(a): return a[0]**2+a[1]**2
def abs1(a): return abs(a[0])+abs(a[1])
def mom(roots,j):
    out=(F(0),F(0))
    for z in roots:
        p=(F(1),F(0))
        for _ in range(j): p=mul(p,z)
        out=plus(out,p)
    return out
def refl(z):
    n=sq(z)
    return z if n<=1 else (z[0]/n,z[1]/n)

count=0
for k,w,c,b in product(range(1,5),range(4),[F(1,2),F(1),F(2)],[F(1,3),F(1),F(3)]):
    old=[(b,F(0))]*w
    added=[(c,F(0)),(-c,F(0)),(F(0),c),(F(0),-c)]*k
    q=old+added; m=len(q); g=4
    assert all(mom(q,j)==mom(old,j) for j in range(1,g))
    q=list(map(refl,q)); old=list(map(refl,old))
    pq=[mom(q,j) for j in range(1,25)]
    pb=[mom(old,j) for j in range(1,25)]
    ds=[sub(a,b) for a,b in zip(pq,pb)]
    # Rational upper bound on the absolute low moments.
    L=min(m*g,m+w*(g-1)+2*sum(abs1(d) for d in ds[:g-1]))
    A=m*L; B=w*w*g
    for h in range(1,6):
        ix=range(h*g-1,(h+1)*g-1)
        assert sum(sq(pq[i]) for i in ix)<=A
        assert sum(sq(pb[i]) for i in ix)<=B
        D=sum(sq(ds[i]) for i in ix)
        assert D<=A+B or (D-A-B)**2<=4*A*B
        count+=3
# Pair-cluster budget.
for K in range(2,101):
    for k in range(2,K+1):
        m=k**3+1; g=k**3-(k-1)**3
        A=m*(m+g-1); B=g
        # sqrt(A)+sqrt(B) <= 2*g*(k+1)
        C=(2*g*(k+1))**2
        assert C>=A+B and (C-A-B)**2>=4*A*B
        count+=1
    assert sum(k**3+1 for k in range(2,K+1))>=F(K**4,4)
    count+=1
print('SIGNED_CLUSTER_EXACT_PASS',count)
