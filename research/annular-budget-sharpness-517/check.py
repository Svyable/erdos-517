from fractions import Fraction as Q
from math import factorial


def moments(b, B):
    """Newton sums of reciprocal roots, b[0]=1, through B."""
    assert b[0] == 1
    p = [Q(0)] * (B + 1)
    for j in range(1, B + 1):
        p[j] = -(j * b[j] if j < len(b) else 0) - sum(
            b[i] * p[j-i] for i in range(1, min(j, len(b)))
        )
    return p


def exp_jet(g, B):
    c = [Q(1)] + [Q(0)] * B
    for j in range(1, B + 1):
        c[j] = sum(i * g[i] * c[j-i] for i in range(1, j+1)) / j
    return c


def poly_from_roots(xs):
    b = [Q(1)]
    for x in xs:
        b = [a - x*c for a,c in zip(b+[Q(0)], [Q(0)]+b)]
    return b


roots = [Q(2), Q(-3,2), Q(1,4), Q(1,4)]
assert moments(poly_from_roots(roots), 12)[1:] == [sum(x**j for x in roots) for j in range(1,13)]
checks = 0
for d in range(1,5):
    for k in range(1,5):
        M = d*k
        A = [Q(0)]*(M+1)
        for i in range(k+1):
            A[d*i] = Q(1,factorial(i))
        # Mixed and pure low-frequency fixtures; preserve constant and degree.
        for perturb in (Q(0), Q(1,7)):
            a = A[:]
            a[1] += perturb
            for R in (Q(1),Q(2),Q(5,2)):
                for gap in (0,1,3,9):
                    n = M+gap+1
                    T = a + [Q(0)]*gap + [R**(-n)]
                    p = moments(T, n+5)
                    pa = moments(a,n)
                    rev = [x/T[-1] for x in T[::-1]]
                    direct = moments(rev,n)
                    assert direct[1:gap+1] == [Q(0)]*gap
                    assert direct[gap+1] == -(gap+1)*a[-1]*R**n
                    assert p[:n] == pa[:n]
                    assert p[n]-pa[n] == -n*R**(-n)
                    assert rev[-1] == R**n
                    logT = [Q(0)] + [-p[j]/j for j in range(1,n+6)]
                    assert exp_jet(logT,n+5) == T+[Q(0)]*5
                    # Null/perturbation: fill the top gap at n-1.
                    if gap:
                        U = T[:]
                        U[-2] = Q(1,13)
                        urev = [x/U[-1] for x in U[::-1]]
                        assert moments(urev,1)[1] == -R**n/13
                    checks += 1

# Depth budget in abstract exact shifts, including repeated extrema and W=0.
for shifts in ([0],[-2,0,2],[-3,-3,1,5],[-1,-1,-1,3],[0,0,0]):
    assert sum(shifts) == 0
    n=len(shifts); U=max(shifts); V=min(shifts)
    # shift_i = n*log(|alpha_i|/R); depths are (U-shift_i)/n.
    depths = [Q(U-x,n) for x in shifts]
    W=Q(U-V,n)
    assert sum(depths)==U and n*W*sum(depths)==(U-V)*U
print(f'{checks} exact nested moment/log-jet fixtures; rational-root calibration and 5 depth budgets passed')
