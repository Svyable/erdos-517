from fractions import Fraction as Q
from math import prod


def ck(p):
    if not p:
        raise AssertionError('certificate failed')


def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def poly(roots):
    t=[Q(1)]
    for a in roots: t=mul(t,[Q(1),-1/a])
    return t


def logjet(t,N):
    # Independent coefficient division: t * (log t)' = t'.
    c=[Q(0)]*(N+1)
    for m in range(1,N+1):
        c[m]=(Q(m*t[m] if m<len(t) else 0)-sum(t[i]*(m-i)*c[m-i] for i in range(1,min(m,len(t)-1)+1)))/m
    return c


def fall(m,k): return prod(range(m-k+1,m+1))


def deriv(t,a,j):
    return sum(t[i]*fall(i,j)*a**i for i in range(j,len(t)))


def case(tr,pr,M,repair):
    t,p=poly(tr),poly(pr); d=len(t)-1; N=2*M+1
    roots={a:tr.count(a)-pr.count(a) for a in set(tr+pr)}
    roots={a:c for a,c in roots.items() if c}
    r=min(map(abs,roots)); s=min(tr.count(a) for a in roots if abs(a)==r)
    C={a:-c*deriv(t,a,s) for a,c in roots.items() if abs(a)==r and tr.count(a)==s}
    E=sum(x*x for x in C.values()); B=sum(map(abs,C.values()))
    D=sum(2*abs(x*y)/abs(1-r/a*r/b) for a,x in C.items() for b,y in C.items() if a!=b)
    U=t+[Q(0)]*(N+1-len(t))
    for i,v in repair.items(): U[i]=v
    lp=logjet(p,N); lt=logjet(t,N); lu=logjet(U,N)
    h=mul(t,[x-y for x,y in zip(lt,lp)])
    u=mul(t,[x-y for x,y in zip(lu,lp)])
    A=M+1; L=N-A+1
    eps=Q(0)
    for a,c in roots.items():
        for j in range(d+1):
            if abs(a)==r and j<=s: continue
            v=abs(c*deriv(t,a,j))
            ratio=Q(N**(s-j)) if j<s else Q(1,(A-d)**(j-s))
            eps+=v*(r/abs(a))**A*ratio
    energy=Q(0); spectral=Q(0); K=0
    for m in range(A,N+1):
        exact=-sum(c*a**(-m)*sum(deriv(t,a,j)/fall(m,j+1) for j in range(d+1)) for a,c in roots.items())
        ck(exact==h[m]); ck(u[m]-h[m]==U[m])
        scale=fall(m,s+1)*r**m
        am=sum(x*(r/a)**m for a,x in C.items())
        ck(abs(scale*h[m]-am)<=eps)
        ck(abs(am)<=B)
        spectral+=am*am; energy+=(scale*u[m])**2
        K+=bool(U[m])
    ck(spectral>=L*E-D)
    ck(K*B*B+2*energy+2*L*eps*eps>=L*E-D)
    return L


def main():
    fixtures=[([1],[]),([1,-1],[]),([1,1,-1],[]),([1,-1,2],[]),([2,2,-3],[2]),([2,3,3],[1]),([1,2,3],[1]),([2,-2,3,3],[2,3])]
    count=rows=0
    for tr,pr in fixtures:
        tr=list(map(Q,tr)); pr=list(map(Q,pr))
        for M in (len(tr),len(tr)+3,2*len(tr)+10,40):
            for repair in ({},{M+1:Q(1,7)},{M+1:Q(-2,5),2*M+1:Q(1,11)}):
                rows+=case(tr,pr,M,repair); count+=1
    # Two equal nearest roots: phase cancellation on odd m; half density sharp.
    ck(poly([Q(1),Q(-1)])==[1,0,-1])
    h=mul([Q(1),Q(0),Q(-1)],logjet([Q(1),Q(0),Q(-1)],60))
    ck(all(bool(h[m])==(m%2==0) for m in range(3,61)))
    # Unique nearest logarithmic singularity, not a root of T (P-only pole).
    ck(case([Q(2),Q(3)],[Q(1)],30,{})==31)
    print(f'PASS {count} exact jets; {rows} normalized coefficient rows; cancellation and P-only controls')


if __name__=='__main__': main()
