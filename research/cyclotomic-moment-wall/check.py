from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm
from random import Random


def require(condition):
    if not condition:
        raise RuntimeError('exact check failed')


def trim(a):
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def divide(a, b):
    a = trim(list(a))
    q = [0] * max(1, (len(a) - len(b) + 1))
    while len(a) >= len(b) and any(a):
        k = len(a) - len(b)
        c = a[-1]
        q[k] = c
        for i, v in enumerate(b):
            a[i+k] -= c*v
        trim(a)
    return trim(q), a


@lru_cache(None)
def cyclo(n):
    a = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            a, rem = divide(a, cyclo(d))
            require(rem == [0])
    return a


def weights(q):
    units = [t for t in range(q) if gcd(t, q) == 1]
    # Exact trace of the primitive character via the cyclotomic quotient.
    w = []
    for t in range(q):
        a = [0]*q
        for v in units:
            a[v*t % q] += 1
        _, rem = divide(a, cyclo(q))
        require(len(rem) == 1)
        w.append(len(units)+rem[0])
    require(min(w) >= 0 and sum(w) == q*len(units))
    return w, len(units)


def packet_trace(q, phi, j, m):
    if m % j:
        return 0
    a = m//j
    return j*q*(phi if a % q == 0 else int(gcd(a, q) == 1))


def mul(a,b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def explicit_polynomial(q,j,r,sign,rep,w):
    out = [F(1)]
    # Group t by the order of zeta^t; w is constant on each such group.
    for d in range(1,q+1):
        if q % d:
            continue
        t = 0 if d == 1 else q//d
        # product (1 - u*zeta^t*z^j) is the reversed cyclotomic.
        p = [F(0)]*(j*(len(cyclo(d))-1)+1)
        u = sign*r**j
        for k,c in enumerate(reversed(cyclo(d))):
            p[j*k] = c*u**k
        for _ in range(rep*w[t]):
            out = mul(out,p)
    return out


def moments(t, count):
    require(t[0] == 1)
    p = [F(0)]
    for m in range(1,count+1):
        c = m*t[m] if m < len(t) else 0
        p.append(-c-sum(t[k]*p[m-k] for k in range(1,min(m,len(t)))))
    return p


def main():
    traces = solves = intervals = poly_checks = 0
    for q in (2,3,5,6,7,10,15,21,30,35,42,70):
        w,phi = weights(q)
        for j in (1,2,3):
            jq = j*q
            for m in range(-jq,jq+1):
                a = [0]*jq
                for t,wt in enumerate(w):
                    for k in range(j):
                        a[m*(t+q*k)%jq] += wt
                _,rem = divide(a,cyclo(jq))
                require(rem == [packet_trace(q,phi,j,m)])
                traces += 1
            for start in (-jq-1,0,1,jq+1):
                for length in (1,jq-1,jq,jq+1,3*jq+2):
                    hits = sum(packet_trace(q,phi,j,m)!=0 for m in range(start,start+length))
                    require(hits <= (F(length,jq)+1)*(phi+1))
                    intervals += 1
    rng = Random(517)
    for j in range(1,13):
        for lam in (F(1,2),F(3,4),F(99,100)):
            a,b = lam**j,lam**(-j)
            for _ in range(12):
                # Real and imaginary coordinates are solved independently.
                targets = [(F(rng.randint(-100,100),rng.randint(1,9)),F(rng.randint(-100,100),rng.randint(1,9))) for _ in range(2)]
                xy = []
                for u,v in targets:
                    y = (v-u)/(b-a)
                    x = u-a*y
                    require(x+a*y == u and x+b*y == v)
                    xy.append((x,y))
                for i in (0,1):
                    x,y = xy[0][i],xy[1][i]
                    M = max(1,abs(x.numerator),abs(y.numerator))
                    x,y = x/(2*M),y/(2*M)
                    norm = x*x+y*y
                    require(norm <= 1)
                    if norm:
                        t2 = (1-norm)/norm
                        require(t2 >= 0 and (1+t2)*norm == 1)
                solves += 1
    # Actual polynomial: two radial layers with integer multiplicities and inverse cancellation.
    # r-layer phase +1 twice; s-layer phase -1 once, s=r/2.
    for q in (2,3,5,6):
        w,phi = weights(q)
        r = F(1,3)
        t = mul(explicit_polynomial(q,1,r,1,2,w),explicit_polynomial(q,1,r/2,-1,1,w))
        d = len(t)-1
        require(d==3*q*phi and t[-2]==0 and t[1]!=0)
        p = moments(t,2*d)
        rev = [x/t[-1] for x in reversed(t)]
        inv = moments(rev,2*d)
        for m in range(1,2*d+1):
            h = packet_trace(q,phi,1,m)
            require(p[m] == h*(2*r**m+(-r/2)**m))
            require(inv[m] == h*(2*r**(-m)+(-r/2)**(-m)))
            poly_checks += 1
        require(inv[1]==0 and p[1]==q*3*r/2)
    print(f'{traces} cyclotomic packet moments; {intervals} interval bounds; {solves} two-radius/phase systems; {poly_checks} actual polynomial moment pairs')


if __name__ == '__main__':
    main()
