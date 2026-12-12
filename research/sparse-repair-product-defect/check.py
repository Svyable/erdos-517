from fractions import Fraction as F
from itertools import permutations
from math import gcd, isqrt


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def mul(a, b, n):
    c = [F(0)] * (n + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:n+1-i]):
            c[i+j] += x*y
    return c


def logder(a, n):
    # m*[z^m] log A, by A H = z A'.
    a = list(a) + [F(0)] * (n+1-len(a))
    h = [F(0)] * (n+1)
    require(a[0] == 1, 'unit')
    for m in range(1, n+1):
        h[m] = m*a[m]-sum(a[j]*h[m-j] for j in range(1,m))
    return h


def exp_from_logder(h):
    c = [F(1)]
    for m in range(1,len(h)):
        c.append(sum(h[j]*c[m-j] for j in range(1,m+1))/m)
    return c


def cyclic_norm(a, q, n):
    # Independent determinant of multiplication by A(z) in z^q=x.
    mat = [[[F(0)]*(n+1) for _ in range(q)] for _ in range(q)]
    for col in range(q):
        for j,c in enumerate(a):
            row=(j+col)%q; power=(j+col)//q
            if power<=n: mat[row][col][power]+=c
    out=[F(0)]*(n+1)
    for perm in permutations(range(q)):
        inv=sum(perm[i]>perm[j] for i in range(q) for j in range(i+1,q))
        term=[F(1)]
        for col,row in enumerate(perm):
            term=mul(term,mat[row][col],n)
        for j,v in enumerate(term): out[j]+=(-1)**inv*v
    return out


def upper_rms(a,q):
    groups=[F(0)]*q
    for j,c in enumerate(a): groups[j%q]+=abs(c)
    v=sum(x*x for x in groups)
    scale=10**6
    # ceil(sqrt(v)*scale) using integer arithmetic only.
    t=isqrt(v.numerator*scale**2//v.denominator)
    if F(t*t,scale**2)<v: t+=1
    return F(t,scale)


def fixture(T,R,P,q):
    n=len(T)-1; M=q*n
    T=list(T)+[F(0)]*(M+1-len(T))
    U=[a+b for a,b in zip(T,R)]
    t=cyclic_norm(T,q,n); u=cyclic_norm(U,q,n)
    h=logder(U,M); p=logder(P,M)
    require(u==exp_from_logder([h[q*j] for j in range(n+1)]), 'determinant/log recurrence')
    require(t==exp_from_logder([logder(T,M)[q*j] for j in range(n+1)]), 'section norm')
    ell=(n+q)//q; L=n-ell+1
    require(all(u[j]==t[j] for j in range(ell)), 'exact projection onset')
    require(sum(t)==0, 'root on circle')
    A=upper_rms(T,q); B=upper_rms(R,q)
    H=F(1)+sum(F(1,j) for j in range(1,L))
    for x in (1,-1):
        error=abs(sum((u[j]-t[j])*x**j for j in range(n+1)))
        require(error<=H*((A+B)**q-A**q), 'projected product perturbation')
    D=len(P)-1
    C=1+2*F(3)**D # conservative bound on exact C at r=1
    small=all(abs(h[q*j]-p[q*j])<=F(1,C)**j for j in range(1,n+1))
    if small:
        minP=F(1) if D==0 else F(2**q-1)**D # P=(1-2z)^D
        require(abs(sum(u))>minP/2, 'root evaluation defect')
        require(H*((A+B)**q-A**q)>minP/2, 'repair dichotomy')
    return int(small)


def main():
    fixtures=small=walls=0
    for n in range(1,6):
        for q in range(2,5):
            for h in (-2,-1,0,1,2):
                T=[F(1)]+[F(h,3)]*(n-1)+[F(-1)-F(h,3)*(n-1)]
                if T[-1]==0: continue
                for offset in {n+1,q*n}:
                    for v in (F(0),F(1,7),F(-3,2)):
                        R=[F(0)]*(q*n+1); R[offset]=v
                        for P in ([F(1)],[F(1),F(-2)]):
                            small+=fixture(T,R,P,q); fixtures+=1
    for n in range(1,13):
        for q in range(2,16):
            if gcd(n,q)!=1: continue
            M=q*n; T=[F(1)]+[F(0)]*(M); T[n]=-1
            U=T.copy(); U[M]=F(1,q)
            h=logder(U,M)
            require(all(h[q*j]==0 for j in range(1,n+1)), 'single repair kills all filtered moments')
            require(exp_from_logder(h)==U, 'exact zero-free exponential jet')
            h0=logder(T,M)
            require(h0[M]==-n, 'unrepaired witness')
            V=U.copy(); V[M]+=F(1,2*q)
            require(logder(V,M)[M]==F(n,2), 'nonzero repair perturbation')
            walls+=1
    simultaneous=0
    for n in (2,4,8,16):
        Q=n; M=(2*Q-1)*n
        h=[F(0)]*(M+1)
        for j in range(1,Q): h[n*j]=-n
        a=exp_from_logder(h)
        require(a[n]==-1 and all(a[j]==0 for j in range(1,n)), 'initial binomial section')
        require(all(a[j]==0 for j in range(1,M+1) if j%n), 'all-support lattice')
        require(all(a[j]==0 for j in range(n+1,Q*n)), 'long blank window')
        for q in range(Q,2*Q):
            if gcd(q,n)!=1: continue
            require(all(h[q*j]==0 for j in range(1,n+1)), 'simultaneous zero filtered moments')
            simultaneous+=1
    print(f'PASS: {fixtures} determinant/projection fixtures ({small} small-moment cases); {walls} exact single-repair walls; {simultaneous} simultaneous modulus controls')

if __name__=='__main__': main()
