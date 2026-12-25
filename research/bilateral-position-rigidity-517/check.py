"""Exact integer factorial-scaled coefficient controls. No floating point."""
from itertools import product
from random import Random

def need(p,msg):
    if not p:
        raise RuntimeError(msg)

def coeff(P,H,N=100):
    E=[1]+[0]*N
    for n in range(1,N+1):
        f=1
        for j in range(1,min(len(H)-1,n)+1):
            E[n]+=H[j]*f*E[n-j]
            f*=n-j
    F=[0]*(N+1)
    for n in range(N+1):
        f=1
        for j in range(min(len(P)-1,n)+1):
            F[n]+=P[j]*f*E[n-j]
            f*=n-j
    return F

def run(P,H,N=100):
    d,m=len(H)-1,len(P)-1
    B=[0]*(d+m+1)
    for j in range(1,m+1): B[j]+=j*P[j]
    for i,h in enumerate(H):
        for j,p0 in enumerate(P): B[i+j]+=h*p0
    p=next(i for i in range(1,len(B)) if B[i])
    F=coeff(P,H,N)
    S=[i for i,a in enumerate(F) if a]
    G=[v-u for u,v in zip(S,S[1:])]
    need(sum(max(g-d,0) for g in G)<=m,"spectral blank budget")
    seen=set()
    triples=0
    for i,(x,y,z) in enumerate(zip(G,G[1:],G[2:])):
        if max(x,y,z)>d: continue
        triples+=1
        if x+y>m+d and z>p:
            n=S[i+2]
            need(y>m and B[y] and B[p],"predecessor isolation")
            need(y not in seen,"repeated exceptional gap")
            seen.add(y)
            b=B[p+y] if p+y<len(B) else 0
            pp=P[p] if p<len(P) else 0
            need(n*(P[0]*b-pp*B[y])+B[p]*B[y]==0,"position root")
    if max(m,p)<=d:
        T=2*d+max(m,p)
        for L in range(1,len(G)//3+1):
            need(S[3*L]<=S[0]+L*T+d*(d-max(m,p))+m,"finite span")
    return triples

models=triples=0
for d in range(1,8):
    for H in product((-1,0,1),repeat=d):
        if not H[-1]: continue
        triples+=run([1],[0]+list(H),96)
        models+=1

R=Random(517)
for d in range(2,9):
    for m in range(4):
        for _ in range(100):
            P=[1]+[R.randrange(-2,3) for j in range(m)]
            H=[0]+[R.randrange(-2,3) for j in range(d)]
            if m and not P[-1]: P[-1]=1
            if not H[-1]: H[-1]=1
            triples+=run(P,H)
            models+=1

# Exact equality for the bilateral high-tail tariff, F=exp(z^m-z^(2m)/2).
for m in range(1,16):
    H=[0]*(2*m+1)
    H[m]=m
    H[2*m]=-m
    F=coeff([1],H,3*m)
    need(F[0]==1 and F[m]>0 and F[2*m]==0 and F[3*m]<0,"equality gap")
    need([n for n,v in enumerate(F) if v]==[0,m,3*m],"equality exact support")
# Dropping predecessor isolation: H=z+z^2-2z^3, a0=a1=a2=1,a3=0,a4=-1/4.
F=coeff([1],[0,1,1,-2],4)
need(F==[1,1,2,0,-6],"dropped isolation exact jets")
need(2*1+1*1!=0,"dropping isolation falsely imposes position root")
print("exact models",models,"regular triples",triples,"bilateral equality and isolation controls PASS")
