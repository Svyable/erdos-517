"""Exact rational controls for the shared symbol rectangle bound."""
from fractions import Fraction as Q

a = [Q(1), Q(17,4), Q(365,32), Q(1), Q(1), Q(1), Q(3,4)]
h = [Q(0)]
for n in range(1, len(a)):
    h.append(n*a[n] - sum(h[n-j]*a[j] for j in range(1,n)))
assert h[1:3] == [Q(17,4), Q(19,4)]
g = [Q(0)] + [h[n]/n for n in range(1,len(a))]
# Rebuild exp(G) by its differential recursion, not a free row fit.
b = [Q(1)]
for n in range(1,len(a)):
    b.append(sum(j*g[j]*b[n-j] for j in range(1,n+1))/n)
assert a == b
s,u,v = 3,2,1
R = lambda d,i: (i+d)*a[i+d]-h[d]*a[i]
r = [R(v,s+u), R(u,s+v), R(u,s), R(v,s)]
assert r == [Q(1,4),Q(-1,4),Q(1,4),Q(-1,4)]
lhs = (u-v)**2 * a[s+u]**2 * a[s+v]**2
rhs = (2*a[s]**2 + a[s+u]**2 + a[s+v]**2)*sum(t*t for t in r)
assert lhs == rhs == 1
print("SHARED_RECTANGLE_SHARP_JET_PASS", g)
