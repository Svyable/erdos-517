from fractions import Fraction as Q
from math import ceil


def ck(ok, tag):
    if not ok:
        raise AssertionError(tag)


def at(a, i):
    return a[i] if 0 <= i < len(a) else Q(0)


def mul(a, b, N):
    return [sum((at(a, j)*at(b, i-j) for j in range(min(i+1, len(a)))), Q(0))
            for i in range(N+1)]


def logjet(a, N):
    ck(a[0] == 1, 'unit')
    g = [Q(0)]
    for m in range(1, N+1):
        g.append(at(a, m)-sum((Q(j,m)*g[j]*at(a,m-j) for j in range(1,m)), Q(0)))
    return g


def expjet(g, N):
    a = [Q(1)]
    for m in range(1, N+1):
        a.append(sum((Q(j,m)*at(g,j)*a[m-j] for j in range(1,m+1)), Q(0)))
    return a


def subtract(a,b):
    return [x-y for x,y in zip(a,b)]


def trial(T,P,M,mode):
    d,D = len(T)-1,len(P)-1
    w,L = d+D,2*d+D+1
    N = max(2*M+1,d+w)
    h = subtract(logjet(T,N),logjet(P,N))
    b = mul(T,h,N)
    A = mul(P,T,w)
    B = mul(P,[i*T[i] for i in range(d+1)],w)
    R = max(1,ceil(2*L*sum(abs(A[i])+abs(B[i]) for i in range(w))/abs(A[w])))
    ck(B[w]==d*A[w], 'leading recurrence')
    ck(2*L*sum((abs(A[i])+abs(B[i]))*R**i for i in range(w)) <= abs(A[w])*R**w,
       'reverse contraction')
    seed = max(abs(b[i])*R**i for i in range(d+1,d+w+1))
    ck(seed>0, 'nonzero seed')
    for m in range(2*d+D+1,N+1):
        ck(sum(((m-i)*A[i]-B[i])*b[m-i] for i in range(w+1)) == 0, 'recurrence')
        ck(2*abs(b[m-w])*R**(m-w) <= max(abs(b[i])*R**i for i in range(m-w+1,m+1)),
           'reverse inequality')
    if mode == 0:
        g=h[:2*M+2]
    elif mode == 1:
        g=h[:M+1]+[Q(0)]*(M+1)
    else:
        U=[at(T,i) for i in range(2*M+2)]
        U[M+1]=Q(1,7)
        U[2*M+1]=Q(-2,11)
        g=subtract(logjet(U,2*M+1),logjet(P,2*M+1))
    F=mul(P,expjet(g,2*M+1),2*M+1)
    ck(all(F[i]==at(T,i) for i in range(M+1)), 'exact prefix')
    u=mul(T,g,2*M+1)
    ck(all(F[i]==u[i]-b[i] for i in range(M+1,2*M+2)), 'linearized repair')
    K=sum(F[i]!=0 for i in range(M+1,2*M+2))
    J=(M+1)//w
    empty=[]
    for j in range(J):
        lo=M+1+j*w
        I=range(lo,lo+w)
        ck(max(abs(b[i])*R**i for i in I)>=2**j*seed, 'block amplification')
        if all(F[i]==0 for i in I):
            empty.append(j)
            ck(sum(abs(u[i])**2*R**(2*i) for i in I)>=4**j*seed**2, 'empty block price')
    E=sum(abs(at(g,i))**2*R**(2*i) for i in range(M+1-d,2*M+2))
    LT=sum(abs(t)*R**i for i,t in enumerate(T))
    ck(sum(abs(u[i])**2*R**(2*i) for i in range(M+1,2*M+2))<=LT**2*E, 'convolution energy')
    ck(len(empty)>=max(0,J-K), 'distinct repairs')
    ck(4**max(0,J-K)*seed**2<=seed**2+3*LT**2*E, 'geometric floor')
    if mode==0:
        ck(K==0, 'blank repair')
    if mode==2:
        ck(K==2, 'two imposed repairs')
    return J,len(empty)


def main():
    fixtures=[([1,-1],[1]),([1,0,-1],[1]),([1,0,0,-1],[1]),
              ([1,-2,1],[1,-1]),([1,-3,3,-1],[1,1]),
              ([1,0,2,-1,1],[1,0,1]),([1,2,-1,0,1],[1,-1,1]),
              ([1,0,0,0,1],[1,2,0,1])]
    trials=blocks=empty=0
    for T,P in fixtures:
        T,P=list(map(Q,T)),list(map(Q,P))
        d=len(T)-1
        for M in (d,2*d+1,4*d+3,8*d+3):
            for mode in range(3):
                j,k=trial(T,P,M,mode)
                trials+=1; blocks+=j; empty+=k
    # Sharp order of block width in the log-correction-free region of a binomial.
    sharp=0
    for d in range(1,9):
        T=[Q(1)]+[Q(0)]*(d-1)+[Q(-1)]
        M=8*d
        g=logjet(T,M)
        F=expjet(g,2*M+1)
        for lo in range(M+d+1,2*M+2-d,d):
            ck(sum(F[i]!=0 for i in range(lo,lo+d))==1,'binomial width')
            sharp+=1
    # Linearization is sharp at 2M+1, not at 2M+2.
    for M in range(1,13):
        N=2*M+2
        T=[Q(1),Q(-1)]
        U=[at(T,i) for i in range(N+1)]; U[M+1]=Q(1)
        defect=mul(T,subtract(logjet(U,N),logjet(T,N)),N)
        ck(defect[N]==Q(-1,2) and U[N]==0,'quadratic cutoff')
    ck(all(x==0 for x in subtract(logjet([Q(1),Q(2)],8),logjet([Q(1),Q(2)],8))),
       'T=P seed failure')
    print(f'PASS {trials} exact jets, {blocks} complete blocks, {empty} empty blocks, '
          f'{sharp} binomial-width checks, 12 sharp cutoff checks, T=P null')


if __name__=='__main__':
    main()
