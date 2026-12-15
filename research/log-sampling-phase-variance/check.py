from fractions import Fraction as Q
from math import comb, gcd


def ck(ok, label):
    if not ok:
        raise AssertionError(label)


def polynomial(factors):
    # factors (m,R,sign,multiplicity) encode (1-sign*(z/R)^m)^a
    p = {0: Q(1)}
    for m, R, sign, a in factors:
        out = {}
        for i, v in p.items():
            for j in range(a+1):
                t = i+m*j
                out[t] = out.get(t, Q(0)) + v*comb(a,j)*Q(-sign,R**m)**j
        p = {i:v for i,v in out.items() if v}
    return p


def angles(factors):
    return sorted(Q(2*j+(sign == -1),2*m) % 1
                  for m, R, sign, a in factors for j in range(m) for _ in range(a))


def moment(factors, r, j):
    return sum(a*m*min(r/R,R/r)**j*sign**(j//m)
               for m,R,sign,a in factors if j%m==0)


def run(factors):
    p = polynomial(factors)
    N, k = max(p), len(p)
    ang = angles(factors)
    ck(len(ang)==N, 'degree')
    double = ang+[t+1 for t in ang]
    # Count closed arcs at the exact Fejer-bin widths. Every maximum
    # closed-arc count is attained with its left endpoint at a root.
    for M in (N,2*N,4*N):
        w=Q(1,2*M)
        for i,t in enumerate(ang):
            count=sum(u<=t+w for u in double[i:i+N])
            ck(count<=N*w+k, ('sector',N,k,M,count))
    qs=range(N//2+1,N+1)
    H=8
    for r in (Q(1,2),Q(1),Q(3,2),Q(2),Q(4)):
        E=Q(0)
        for h in range(1,H+1):
            block=sum(Q(1,2*(h*q)**2)*moment(factors,r,h*q)**2 for q in qs)
            ck(block<=Q(24*(k+1),h), 'damped energy block')
            E+=block
        ck(E<=24*(k+1)*sum(Q(1,h) for h in range(1,H+1)), 'truncated variance')
        # Exact finite harmonic tail bound; no floating point or quadrature.
        for q in qs:
            tail=sum(Q(1,2*(h*q)**2)*moment(factors,r,h*q)**2 for h in range(H+1,2*H+1))
            ck(tail<=Q(2,H), 'tail')
    return 5*H


def main():
    fixtures=[]
    for m in (2,3,5,8,13):
        for a in (1,2,4):
            fixtures.append([(m,1,1,a)])
            fixtures.append([(m,1,1,a),(m,1,-1,a)])
            fixtures.append([(m,1,1,a),(m+1,2,-1,1)])
    count=sum(run(f) for f in fixtures)
    # Exact wall: a dense power has at least 1/2 variance at every q.
    for N in (2,8,25):
        f=[(1,1,1,N)]
        for q in range(N//2+1,N+1):
            ck(Q(1,2*q*q)*moment(f,Q(1),q)**2>=Q(1,2),'dense wall')
    # Sparse binomial: first nonzero alias is h=N/gcd(N,q).
    for N in (7,12,25):
        f=[(N,1,1,1)]
        for q in range(N//2+1,N+1):
            h0=N//gcd(N,q)
            ck(all(moment(f,Q(1),h*q)==0 for h in range(1,h0)), 'alias zeros')
            ck(Q(1,2*(h0*q)**2)*moment(f,Q(1),h0*q)**2==Q(gcd(N,q)**2,2*q*q),'alias amplitude')
    # Finite Jensen identity underlying the radial layer cake.
    w=[Q(1,6),Q(1,3),Q(1,2)]; x=[Q(-3),Q(2),Q(7)]
    mu=sum(a*b for a,b in zip(w,x))
    ck(sum(a*(b-mu)**2 for a,b in zip(w,x))==sum(a*b*b for a,b in zip(w,x))-mu*mu,'Jensen')
    print(f'PASS {len(fixtures)} factorized polynomial fixtures, {count} exact radial-frequency blocks; sector, alias, dense-wall, tail and Jensen controls')


if __name__=='__main__':
    main()
