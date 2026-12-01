from math import comb
import numpy as np


def fwht(v):
    v = v.copy()
    h=1
    while h<v.size:
        a=v.reshape(-1,2,h)
        u=a[:,0].copy()
        a[:,0]+=a[:,1]
        a[:,1]=u-a[:,1]
        h*=2
    return v


for n in range(4,20,2):
    m=n//2
    N=1<<n
    v=np.arange(N,dtype=np.uint32)
    w=np.bitwise_count(v)
    jumps=np.bitwise_count((v^(v>>1))&((1<<(n-1))-1))
    t=fwht((jumps<=n-4).astype(np.int64))
    A=2+n*(n-1)
    for d in range(m):
        b=fwht((w<=d).astype(np.int64))
        V=fwht(t*b)//N
        ball=sum(comb(n,i) for i in range(d+1))
        for h in range(m+1):
            l=h//2
            if d==m-1:
                C=(2+4*comb(m,2)-2*l*(m-l) if h%2==0 else 2*(comb(m,2)+(l+1)*(m-l)))
                bound=ball-(A-C)//2
            elif d==m-2:
                bad=(l*(m-l) if h%2==0 else comb(m-l,2)+comb(l+1,2))
                bound=ball-bad
            else:
                bound=ball
            assert V[(1<<h)-1]==bound and max(V[w==h])==bound,(n,h,d,bound)
    print(n,'all centers, radii, and predicted maxima',flush=True)
for n in range(5,20,2):
    m=n//2
    N=1<<n
    v=np.arange(N,dtype=np.uint32)
    w=np.bitwise_count(v)
    jumps=np.bitwise_count((v^(v>>1))&((1<<(n-1))-1))
    t=fwht((jumps<=n-4).astype(np.int64))
    for d in range(m+1):
        V=fwht(t*fwht((w<=d).astype(np.int64)))//N
        ball=sum(comb(n,i) for i in range(d+1))
        loss=(2+n*(n-1))//2 if d==m else (comb(m+1,2) if d==m-1 else 0)
        assert int(max(V))==ball-loss
        assert all(V[(1<<h)-1]==ball-loss for h in range(m+1))
    print(n,'all centers, radii, and predicted maxima',flush=True)
