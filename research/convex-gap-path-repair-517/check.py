from fractions import Fraction as Q
from itertools import product

checks = 0
# Entire F=P exp(G), exact Taylor recurrence and path bound at r=1.
for p in [(1,), (1, 1), (1, -2, 1), (2, -1, 3)]:
    for g in [(0, 1), (0, 0, 1), (0, 1, -1), (0, 0, 0, 1), (0, -1, 0, 2)]:
        N = 20
        h = [i*x for i, x in enumerate(g)]
        e = [Q(1)]
        for n in range(1, N+1):
            e.append(sum(h[j]*e[n-j] for j in range(1, min(n, len(h)-1)+1))/n)
        a = [sum(p[j]*e[n-j] for j in range(min(n, len(p)-1)+1)) for n in range(N+1)]
        ph = [sum(p[j]*h[n-j] for j in range(len(p)) if 0 <= n-j < len(h)) for n in range(len(p)+len(h)-1)]
        for n in range(1, N+1):
            assert n*p[0]*a[n] == sum(((2*j-n)*(p[j] if j < len(p) else 0)+(ph[j] if j < len(ph) else 0))*a[n-j] for j in range(1, n+1))
            checks += 1
        for C in range(0, 10):
            v = [Q(abs(p[j]) if j < len(p) else 0, abs(p[0]))+Q(abs(ph[j]), (C+1)*abs(p[0])) for j in range(1, len(ph))]
            for d, q in product(range(5), [1, 2, 3]):
                K = max((x*q**max(0, j-d) for j, x in enumerate(v, 1)), default=Q(0))
                L = sum(abs(x) for x in a[:C+1])
                prev = max(i for i in range(C+1) if a[i])
                cost = 0
                i = 0
                for n in range(C+1, N+1):
                    if not a[n]:
                        continue
                    cost += max(0, n-prev-d)
                    prev = n
                    i += 1
                    assert abs(a[n])*q**cost <= L*K*(1+K)**(i-1)
                    checks += 1
# Convex hinge is superadditive on nonnegative gap partitions.
for d, x, y in product(range(9), range(15), range(15)):
    assert max(0, x+y-d) >= max(0, x-d)+max(0, y-d)
    checks += 1
assert checks == 45355
print('exact assertions:', checks)
