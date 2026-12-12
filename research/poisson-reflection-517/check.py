from fractions import Fraction as Q


def require(p):
    if not p:
        raise AssertionError('exact fixture failed')


def parity(sign, exponent):
    return sign if exponent % 2 else 1


def fixture(b, q, m, pairs):
    # Each packet contains q equally spaced nodes. sign=-1 is a pi/q rotation.
    packets = []
    for u, v in pairs:
        packets.extend([(u, 1, 1), (v, b ** (q * (v-u)), -1)])
    h = 2*q-1
    n = q*sum(w for _, w, _ in packets)

    def moment(j):
        if j % q:
            return Q(0)
        return q*sum(w*Q(b)**(-u*j)*parity(s, j//q)
                     for u, w, s in packets)

    for j in range(1, h+1):
        require(moment(j) == 0)
    require(moment(-q) != 0)

    # The exact complex Gram matrix is real and block diagonal by j mod q.
    # For h=2q-1 its blocks have size <=2, so principal minors suffice.
    for ell in range(m):
        scale = Q(b)**(2*ell-m)
        bound = max(Q(1), Q(ell, m-ell))*n
        selected = [(u, w, s) for u, w, s in packets if u >= ell]

        def gram(j, k):
            if (j-k) % q:
                return Q(0)
            return q*sum(w*(scale*Q(b)**(-u))**(j+k)
                         *parity(s, (j-k)//q) for u, w, s in selected)

        for j in range(1, h+1):
            require(bound-gram(j, j) >= 0)
            k = j+q
            if k <= h:
                require((bound-gram(j,j))*(bound-gram(k,k)) >= gram(j,k)**2)

    # Exact energy, using log b <= b-1 and 2+pi/2 < 4 to rationalize the bounds.
    energy = sum((Q(b)**(-m*j)*(moment(-j)-moment(j))/j)**2
                 for j in range(1, h+1))
    require(energy > 0)
    require(energy <= 16*n*n*(m*(b-1))**2)
    require(energy <= 18*n*m*q*sum(u*w for u,w,_ in packets)*(b-1)**2)
    return h, m


cases = 0
for b in range(2, 5):
    for q in range(1, 9):
        for m in range(1, 5):
            for pairs in [[(0,m)], [(0,m),(0,1),(m//2,m)]]:
                fixture(b,q,m,pairs)
                cases += 1

# Exact pointwise algebra, including equality boundaries.
checks = 0
for i in range(9):
    for j in range(i, 9):
        r, s = Q(i,8), Q(j,8)
        for k in range(-8, 9):
            c = Q(k,8)
            lhs = (1+r*r-2*r*c)*(1-s)**2
            rhs = (1+s*s-2*s*c)*(1-r)**2
            require(rhs-lhs == 2*(1-c)*(s-r)*(1-r*s) >= 0)
            checks += 1
        for b in range(1, 6):
            N = lambda x: (1+b*x)*(1-x)
            D = lambda x: (1-b*x)*(1+x)
            require(N(s)*D(r)-N(r)*D(s) == 2*(s-r)*(b-1)*(1+b*s*r) >= 0)
            checks += 1

# Sharp-order family with q=1, W=log((B+1)/B); nW <= n/B.
# Exact scaled defect is A-B^2/A; ratio to n/B is B/A -> 1.
for B in [1, 2, 10, 100, 1000, 10000]:
    A = B+1
    n = A+B
    require((Q(A)-Q(B*B,A))/Q(n,B) == Q(B,A))
    checks += 1

print(f'{cases} exact packet fixtures; {checks} exact algebra/sharpness checks passed')
