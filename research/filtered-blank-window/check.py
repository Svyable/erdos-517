from fractions import Fraction as F
from random import Random


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def product(roots):
    a = [F(1)]
    for b in roots:
        a = [x-b*y for x,y in zip(a+[F(0)],[F(0)]+a)]
    return a


def expjet(h):
    # h[j] = j times the jth logarithm coefficient.
    e = [F(1)]
    for j in range(1,len(h)):
        e.append(sum(h[i]*e[j-i] for i in range(1,j+1))/j)
    return e


def fixture(b,c,Q):
    n,D=len(b),len(c)
    r=sorted(1/abs(x) for x in b)[D]
    require(all(r*abs(x)>=2 for x in c),'radius separation')
    witnesses=set()
    for q in range(Q,2*Q):
        T=product([x**q for x in b]); P=product([x**q for x in c])
        h=[F(0)]+[sum(x**(q*j) for x in c)-sum(x**(q*j) for x in b)
                   for j in range(1,n+1)]
        e=expjet(h)
        require(T==[sum(P[i]*e[j-i] for i in range(min(D,j)+1))
                    for j in range(n+1)],'exact filtered jet')
        B=F(1)
        for x in c:
            v=(r*abs(x))**q
            B*= (v+1)/(v-1)
        C=1+B
        require(C<=1+3**D,'uniform constant')
        js=[j for j in range(1,n+1) if abs(h[j])*r**(q*j)*C**j>1]
        require(bool(js),'strict moment witness')
        j=js[0]; witnesses.add(q*j)
        require(abs(h[j])*(2*r)**(q*j)>=(F(2)**q/C)**j,'growth witness')
    require(n*len(witnesses)>=Q,'deterministic collision capacity')
    return 1,Q


def main():
    rng=Random(517); cases=rows=0
    for D in range(4):
        for n in range(D+1,D+7):
            for _ in range(8):
                # D arbitrary near roots, n-D escaping roots; repeats and signs allowed.
                c=[F(rng.choice([-1,1])*rng.randint(2,5)) for _ in range(D)]
                b=[F(rng.choice([-1,1])*rng.randint(2,7)) for _ in range(D)]
                b += [F(rng.choice([-1,1]),rng.randint(2,8)) for _ in range(n-D)]
                x,y=fixture(b,c,rng.randint(1,8)); cases+=x; rows+=y
    # Sharp exponent scale: T=1-z, G=-sum_{j<=M} z^j/j.
    for M in range(1,65):
        h=[F(0)]+[F(-1)]*M
        require(expjet(h)==[F(1),F(-1)]+[F(0)]*(M-1),'blank jet')
        require(sum(2**j for j in range(1,M+1))==2**(M+1)-2,'sharp growth')
    # q*n>M: exp(-z) matches 1-z only through M=1, no q=2 moment.
    require(expjet([F(0),F(-1),F(0)])[2]==F(1,2),'cutoff falsifier')
    print(f'PASS: {cases} fixtures, {rows} moduli, 64 sharp blank jets, cutoff falsifier')


if __name__=='__main__':
    main()
