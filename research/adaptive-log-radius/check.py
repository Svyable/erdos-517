#!/usr/bin/env python3
"""Exact checks for ordered dyadic prefix/interval energy and radial damping.
Gaussian rational arithmetic; no float or assertions removed by -O.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil

Z = (F(0), F(0)); U = [(F(1),F(0)),(F(0),F(1)),(F(-1),F(0)),(F(0),F(-1))]
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,t): return (a[0]*t,a[1]*t)
def norm2(a): return a[0]**2+a[1]**2
def sumc(a): return (sum(x[0] for x in a),sum(x[1] for x in a))
def req(ok, detail):
    if not ok: raise AssertionError(detail)

def levels(n,L):
    out=[[(0,n)]]
    for _ in range(L):
        nxt=[]
        for lo,hi in out[-1]:
            mid=(lo+hi)//2
            nxt.extend([(lo,mid),(mid,hi)])
        out.append(nxt)
    return out

def prefix_parts(n,t,L):
    lo,hi=0,n; parts=[]
    for l in range(L+1):
        if t==lo: return parts,(lo,lo)
        if t==hi: return parts+[(l,lo,hi)],(hi,hi)
        if l==L: return parts,(lo,t)
        mid=(lo+hi)//2
        if t<=mid: hi=mid
        else:
            if mid>lo: parts.append((l+1,lo,mid))
            lo=mid
    raise AssertionError('unreachable')

def check_prefix(n,L):
    lev=levels(n,L); b=(n+2**L-1)//2**L
    for t in range(n+1):
        parts,rem=prefix_parts(n,t,L)
        req(len({l for l,_,_ in parts})==len(parts),'one block per level')
        req(all((a,z) in lev[l] for l,a,z in parts),'actual tree block')
        req(rem[1]-rem[0]<=b,'bounded unresolved tail')
        req([i for _,a,z in parts for i in range(a,z)]+list(range(*rem))==list(range(t)), 'exact prefix')
    return n+1

def coeffs(roots):
    c=[U[0]]
    for r,u in roots:
        alpha=scale(U[u],r); out=[Z]*(len(c)+1)
        for i,x in enumerate(c):
            out[i]=add(out[i],scale(mul(alpha,x),-1))
            out[i+1]=add(out[i+1],x)
        c=out
    return c

def moments(roots,j,r):
    return sumc([scale(U[(u*j)%4],min(r/s,s/r)**j) for s,u in roots])

def check_case(roots,N):
    roots=sorted(roots); d=len(roots); k=sum(c!=Z for c in coeffs(roots)); tests=0
    for L in range(5):
        lev=levels(d,L); b=(d+2**L-1)//2**L
        for h in (1,2,3):
            M=h*N; E=[F(0)]*(L+1); interval_energy=F(0); prefix_energy=F(0); adaptive_energy=F(0)
            for j in range(M//2+1,M+1):
                x=[U[(u*j)%4] for _,u in roots]
                p=[Z]
                for z in x:p.append(add(p[-1],z))
                maxp=max(map(norm2,p)); maxi=max(norm2(add(p[t],scale(p[s],-1))) for s in range(d+1) for t in range(s,d+1))
                ej=[sum(norm2(add(p[z],scale(p[a],-1))) for a,z in row) for row in lev]
                req(maxp<=2*(L+1)*sum(ej)+2*b*b,'prefix square bound')
                req(maxi<=4*maxp,'interval square bound')
                for l,v in enumerate(ej): E[l]+=v
                prefix_energy+=maxp; interval_energy+=maxi
                # A different maximizing radius may be used at every frequency.
                rs=sorted({F(1,2),F(1),F(2),F(3),F(4)}|{s for s,_ in roots})
                maxb=max(norm2(moments(roots,j,r)) for r in rs)
                req(maxb<=maxi,'radial mixture is bounded by interval maximum')
                adaptive_energy+=maxb
            req(all(e<=6*M*d*(k+1) for e in E),'Fejer level row-sum energy')
            req(prefix_energy<=2*(L+1)*sum(E)+2*M*b*b,'summed prefix bound')
            req(interval_energy<=48*M*d*(k+1)*(L+1)**2+8*M*b*b,'adaptive interval energy')
            req(adaptive_energy<=interval_energy,'adaptive radial energy')
            tests+=1
    return tests

def main():
    prefixes=sum(check_prefix(n,L) for n in range(33) for L in range(7))
    fixtures=[]
    # Sparse binomial products and mixed radii, with multiplicity and cancellations.
    for r,s in product((F(1),F(2),F(3,2)),repeat=2):
        fixtures.append([(r,u) for u in range(4)]+[(s,0),(s,2)])
        fixtures.append([(r,0),(r,0),(s,1),(s,3)])
    fixtures += [[(F(1),0)]*8,[(F(1),u) for u in range(4)],[],[(F(2),3)]]
    tests=sum(check_case(roots,max(1,len(roots))+pad) for roots in fixtures for pad in (0,3))
    # Exact analytic wall's alias amplitude: 1-z^n, q<n, variance at r=1
    # has first nonzero harmonic h=n/gcd(q,n), but phase zero is singular.
    from math import gcd
    aliases=0
    for n in range(2,31):
        for q in range(n//2+1,n):
            g=gcd(n,q); h=n//g
            req((h*q)%n==0 and all((j*q)%n for j in range(1,h)),'first alias')
            aliases+=1
    print(f'PASS: {prefixes} exact dyadic prefix partitions; {tests} frequency-block bounds; {aliases} binomial alias controls')
if __name__=='__main__': main()
