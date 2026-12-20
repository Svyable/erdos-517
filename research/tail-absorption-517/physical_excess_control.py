from fractions import Fraction as Q


def check(T):
    N = 8*T
    a = [Q(1), Q(T)]
    for n in range(1, N):
        a.append((T*a[n]-Q(2*T,3)*a[n-1])/(n+1))
    E = sum(x*x for x in a)
    E0 = sum(x*x/Q(4)**n for n,x in enumerate(a))
    S = sum(x*x*(1-Q(1,4)**(n+1))/(n+1) for n,x in enumerate(a))
    B = sum(x*y for x,y in zip(a,a[1:]))
    # Cauchy on |y|=2: |a_n| <= 2^(5T-n).
    tail = Q(2)**(10*T-2*N)/3
    bt = 2*tail
    assert E > 0 and B > bt
    j = (T*S/(E+tail), T*(S+tail)/E)
    c = ((B-bt)/(E+tail), (B+bt)/E)
    e = tuple(Q(2,3)*x for x in c)
    b = (E0+tail)/(2*E)
    # Floats are for display only. All enclosure checks use exact fractions.
    print(T, 'hJ', tuple(map(float,j)), 'e/h', tuple(map(float,e)), 'boundary',float(b))
    assert j[0] > Q(5,4) and j[1] < Q(7,4)
    assert e[0] > Q(2,5) and e[1] < Q(3,5)
    assert b < Q(1,100)
    assert j[0] > 1+b
    assert j[0] * (1-(1+b)/j[0])**2 > Q(1,100)


# exp(10/3)<32 from e<11/4; sum k>=3 1/k! <= (1/6)*sum 4^-j=2/9.
assert Q(5,2)+Q(2,9) < Q(11,4)
assert Q(11,4)**10 < 32**3
for T in (12,24,48):
    check(T)

# Exact locked prefixes of the zero-free repair. The logarithmic recurrence
# includes every term of Q_C and the two lattice modes.
for m in (3,5,8,13):
    for N in (2,4,9):
        C = m*N+1
        for T in (3,12):
            h = [Q(0)]+[(-1)**(j+1)*Q(1,2)**j for j in range(1,C+1)]
            h[m] += m*T
            if 2*m <= C:
                h[2*m] -= Q(2*m*T,3)
            f = [Q(1)]
            for n in range(1,C+1):
                f.append(sum(h[j]*f[n-j] for j in range(1,n+1))/n)
            a = [Q(1),Q(T)]
            for n in range(1,N):
                a.append((T*a[n]-Q(2*T,3)*a[n-1])/(n+1))
            for n,x in enumerate(f):
                k,j = divmod(n,m)
                expected = a[k] if j==0 else a[k]/2 if j==1 else 0
                assert x == expected
            assert f[1] == Q(1,2) and all(x==0 for x in f[2:m])
            assert sum(x!=0 for x in f) <= 2*(N+1)
print('PHYSICAL_EXCESS_CONTROL_PASS')
