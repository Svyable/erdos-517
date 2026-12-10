"""Exhaustive exact rational replay of fixed-degree reflection."""
from fractions import Fraction as Q
from itertools import product

def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p

def reflect(n, p):
    p = trim(p)
    assert len(p)-1 <= n
    return trim([Q(0)]*(n+1-len(p))+p[::-1])

def eliminate(n, p):
    return trim([Q(c)*(1-Q(j,n)) for j,c in enumerate(p)]) if n else trim(p)

def deriv(p):
    return trim([j*c for j,c in enumerate(p) if j]+[Q(0)])

def main():
    count = padded = monomials = 0
    for n in range(1,7):
        for p in product(range(-1,2),repeat=n+1):
            if not p[-1]:
                continue
            r = reflect(n,p)
            e = eliminate(n,p)
            lhs = reflect(n,e)
            rhs = trim([Q(0)]+[Q(c)/n for c in deriv(r)])
            assert lhs == rhs, (p,lhs,rhs)
            padded += p[0] == 0
            monomials += sum(c != 0 for c in p) == 1
            count += 1
    assert eliminate(0,[Q(3)]) == [Q(3)]
    assert (count,padded,monomials) == (2184,728,12)
    print('exact reflection identities:',count,'zero constant:',padded,'monomials:',monomials)

if __name__ == '__main__':
    main()
