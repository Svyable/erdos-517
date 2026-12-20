"""Exact rational algebra checks, not a kernel or analytic proof."""
from fractions import Fraction as Q
from random import Random

checks = 0

def ok(b):
    global checks
    assert b, checks
    checks += 1


def radial(a, d, h, x0, x):
    # h = d*g_d, the unscaled coefficient of the genuine entire log symbol
    n = len(a)
    m = [z*z for z in a]
    b = [a[i]*a[i+d] if i+d<n else Q(0) for i in range(n)]
    defect = [h*m[i]-(i+d)*b[i] for i in range(n)]
    ev = lambda v, s: sum(c*s**i for i,c in enumerate(v))
    j = sum(m[i]*(x**(i+d)-x0**(i+d))/(i+d) for i in range(n))
    integ = sum(defect[i]*(x**(i+d)-x0**(i+d))/(i+d) for i in range(n))
    ok(integ == h*j - x**d*ev(b,x) + x0**d*ev(b,x0))
    # Fourier/Parseval of the radial-parameter numerator: missing hits
    ok(sum(c*c*x**(2*i) for i,c in enumerate(defect)) >=
       sum(h*h*m[i]**2*x**(2*i) for i in range(n) if i+d>=n or a[i+d]==0))
    # Exact endpoint hit bound, after cancelling the radius power.
    source = sum(m[i]*x**i for i in range(n) if i+d<n and a[i+d])
    target = sum(m[j]*x**j for j in range(d,n) if a[j-d])
    ok(x**d*ev(b,x)**2 <= source*target)


def coeffs(t, J):
    q = [Q(1)]
    for k in range(1,J+1):
        q.append(q[-1]*t/k)
    return q


def lattice(d,t,J,alpha):
    q=coeffs(t,J)
    a={k*d:v for k,v in enumerate(q)}
    if alpha:
        a.update({k*d+1:alpha*v for k,v in enumerate(q)})
    M=sum(v*v for v in a.values())
    p={i:v*v/M for i,v in a.items()}
    K=lambda j: sum(v*(i+j)*a.get(i+j,Q(0)) for i,v in a.items())/M
    correction=alpha**2*sum(q[k]*q[k+1] for k in range(J))/M
    ok(K(d)==d*t*(1-(1+alpha**2)*q[-1]**2/M)+correction)
    ok(0<=correction<=t*alpha**2/(1+alpha**2))
    for j in range(1,2*d):
        if j not in {1,d-1,d,d+1,2*d-1} or (not alpha and j!=d):
            ok(K(j)==0)
    # Exact pair kernel of #139 with all positive shifts 1..2d-1.
    m=2*d-1
    L=Q(0)
    for i in a:
        for j in a:
            gap=j-i
            if 0<gap<m:
                L+=Q(gap**2*min(i,m-gap),m*m)*p[i]*p[j]
    ok(L>=Q(d*d*(d-1),m*m)*p[d]*p[2*d])
    if d<=7:
        direct=Q(0)
        for s in range(max(a)+1):
            hits=[u for u in range(1,m+1) if s+u in a]
            for u in hits:
                for v in hits:
                    if u<v:
                        direct+=Q((v-u)**2,m*m)*p[s+u]*p[s+v]
        ok(direct==L)


rng=Random(517)
for _ in range(180):
    a=[Q(rng.randrange(-5,6),rng.randrange(1,5)) if rng.randrange(3) else Q(0)
       for _ in range(rng.randrange(2,20))]
    a[0]=Q(1)
    for d in range(1,7):
        radial(a,d,Q(rng.randrange(-7,8),3),Q(1,4),Q(9,4))
for d in range(3,31):
    for t in (Q(1),Q(3,2),Q(3)):
        for alpha in (Q(0),Q(1,2)):
            lattice(d,t,8,alpha)
# Endpoint sign for the true infinite S(t)=sum q_k^2:
# S(1) <= sum 1/k! <= 3, and S(3)>=sum_{k=0}^2 q_k^2>20.
ok(sum(v*v for v in coeffs(Q(3),2))>20)
ok(sum(v*v for v in coeffs(Q(1),8))<3)
print(f'EXCESS_RADIAL_REPLAY_PASS {checks} exact rational assertions')
