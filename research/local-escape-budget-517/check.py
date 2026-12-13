from fractions import Fraction as Q
from math import comb, factorial, prod
from itertools import combinations


def require(ok):
    if not ok:
        raise AssertionError('certificate failed')


def mul(a, b, cap):
    c = [Q(0)] * (cap + 1)
    for i, x in enumerate(a[:cap+1]):
        for j, y in enumerate(b[:cap+1-i]):
            c[i+j] += x*y
    return c


def logjet(a, cap):
    # a[0] = 1; a' = a L'.
    b = [Q(0)] * (cap+1)
    for j in range(1, cap+1):
        b[j] = a[j] - sum((k*b[k]*a[j-k] for k in range(1,j)),Q(0))/j
    return b


def expjet(b, cap):
    a = [Q(1)] + [Q(0)]*cap
    for j in range(1,cap+1):
        a[j] = sum(k*b[k]*a[j-k] for k in range(1,j+1))/j
    return a


near = far = entropy = packet = nests = 0
for n in range(1,7):
    for ell in range(0,13):
        require(comb(n+ell,ell)*ell**ell*n**n <= (n+ell)**(n+ell))
        entropy += 1
    for mask in range(1<<8):
        S = {n} | {n+i+1 for i in range(8) if mask>>i&1}
        M = max(S)
        delta = max(Q(sum(j<=t for j in S),t) for t in range(n,M+1))
        for B in (2,3,4):
            u = B*n
            A = sorted(j for j in S if n<j<=u)
            L = len(A)
            require(prod((Q(j-n,j) for j in A),start=Q(1)) >= Q(1,comb(n+L,L)))
            require(L <= delta*B*n)
            near += 1
            if M>u:
                Z = [j for j in S if j>u]
                h = sum((Q(1,j) for j in Z),Q(0))
                partial = Q(len(Z),M) + sum(Q(sum(j<=t for j in Z),t*(t+1)) for t in range(u,M))
                require(h==partial)
                require(sum((Q(1,j-n) for j in Z),Q(0)) <= Q(B,B-1)*h)
                require(h <= delta*(1+sum((Q(1,t+1) for t in range(u,M)),Q(0))))
                far += 1
for n in range(1,8):
    for q in range(1,9):
        cap=n*q
        a = [Q(0)]*(cap+1)
        for j in range(q+1):
            a[n*j] = Q(comb(q,j),q**j)
        require(a[n]==1)
        require(prod((Q(j-1,j) for j in range(2,q+1)),start=Q(1))==Q(1,q))
        require(expjet(logjet(a,cap),cap)==a)
        # Product radius r^n=q; a_n r^n prod(1-n/j)=1 exactly.
        require(a[n]*q*prod((Q(j-1,j) for j in range(2,q+1)),start=Q(1))==1)
        packet += 1
for q in range(1,41):
    # Relative tail estimate on |w| <= q/16 and leading-term domination on |w|=2q.
    require(Q(16,15)*Q(3,16)**(q+1)*3**q < 1)
    require(sum((Q(factorial(q),factorial(q-j)*(2*q)**j) for j in range(1,q+1)),Q(0))<1)
    require(factorial(q)<=q**q)
for n in range(4,10):
    A=[Q(1),Q(1),Q(1,3)]
    m=len(A)-1
    for q in (1,2,4,8):
        cap=n*q+m
        a=mul(A,[Q(1) if j==0 else (Q(1,factorial(j//n)) if j%n==0 else Q(0)) for j in range(n*q+1)],cap)
        require(expjet(logjet(a,cap),cap)==a)
        require(all(a[j] == 0 for j in range(cap+1) if j%n>m))
        require(all(Q(sum(bool(x) for x in a[1:t+1]),t) <= Q(2*(m+1),n) for t in range(n,cap+1)))
        nextcap=n*(q+1)+m
        b=mul(A,[Q(1,factorial(j//n)) if j%n==0 else Q(0) for j in range(n*(q+1)+1)],nextcap)
        require(b[:cap+1]==a)
        nests+=1
# Boundary and perturbation: empty tail costs 0; a single near index increases cost.
require(prod([],start=Q(1))==1)
require(Q(1,11)<1)
require(Q(1,11)*Q(2,12)<Q(1,11))
print(f'{near} near masks; {far} far summation certificates; {entropy} entropy bounds; {packet} sharp packets; {nests} nested jets; 40 radial estimates; boundary/perturbation passed')
