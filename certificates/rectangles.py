"""Integer interval certificates for three odd phases. No inputs or floating point required."""
from math import isqrt
from itertools import product
from functools import lru_cache
import numpy as np

S = 10**9

class I:
    """Endpoints are integers in units of 1/S. Scalar operands are whole numbers."""
    def __init__(self, l, h=None):
        self.l, self.h = int(l), int(l if h is None else h)
        assert self.l <= self.h
    def __neg__(self):
        return I(-self.h,-self.l)
    def __add__(self, x):
        x = to_i(x)
        return I(self.l+x.l, self.h+x.h)
    __radd__ = __add__
    def __sub__(self, x):
        return self+(-x)
    def __rsub__(self, x):
        return x+(-self)
    def __mul__(self, x):
        x = to_i(x)
        p = [a*b for a in (self.l,self.h) for b in (x.l,x.h)]
        return I(min(p)//S, -(-max(p)//S))
    __rmul__ = __mul__
    def __truediv__(self, x):
        x = to_i(x)
        assert x.l>0
        return I(min(self.l*S//b for b in (x.l,x.h)),
                 max(-(-self.h*S//b) for b in (x.l,x.h)))
    def root(self):
        return I(isqrt(self.l*S),isqrt(self.h*S)+1)
    def __repr__(self):
        return str((self.l,self.h))

def to_i(x):
    return x if isinstance(x,I) else I(x*S)

@lru_cache(None)
def masks(n):
    return [m for m in product((0,1),repeat=n)
            if all(m[i]+m[i-1]<=1 for i in range(n))]

def motif(b,q,n):
    """Infinite marginals and their log b derivatives for the two odd motifs."""
    assert n>=3 and n%2
    seq=[]
    for first in (1,0):
        w=[b if i%2!=first else b*q for i in range(n)]
        Z,dZ=I(0),I(0)
        A,da=[I(0)]*n,[I(0)]*n
        for m in masks(n):
            v=I(S)
            for i,t in enumerate(m):
                if t:
                    v=v*w[i]
            Z,dZ=Z+v,dZ+sum(m)*v
            for i,t in enumerate(m):
                if t:
                    A[i],da[i]=A[i]+v,da[i]+sum(m)*v
        H=I(-S)
        for x in w:
            H=H*x
        R=(Z*Z-4*H).root()
        dR=(Z*dZ-2*n*H)/R
        p=[(1+(2*a-Z)/R)/2 for a in A]
        dp=[((2*da[i]-dZ)-(2*p[i]-1)*dR)/(2*R) for i in range(n)]
        f=[1-p[i]-p[i-1] for i in range(n)]
        df=[-dp[i]-dp[i-1] for i in range(n)]
        seq.append((p,dp,f,df))
    return seq

def center(b,q,n,d):
    seq=motif(b,q,n)
    p,dp,f,df=seq[0]
    y,dy,g,dg=seq[1]
    a=[(-1)**i for i in range(n)]
    t=[1 if x.l>d.h else -1 for x in f]
    assert all((t[i]*(x-d)).l>0 and (t[i]*(d-g[i])).l>0 for i,x in enumerate(f))
    c=sum(a[i]*(p[i]+y[i])+t[i]*(f[i]+g[i]-2*d)/2 for i in range(n))/2
    assert all((a[i]*(p[i]-c)).l>0 and (a[i]*(c-y[i])).l>0 for i in range(n))
    D=sum(a[i]*(p[i]-y[i])+t[i]*(f[i]-g[i])/2 for i in range(n))/n
    deriv=sum(a[i]*(dp[i]-dy[i])+t[i]*(df[i]-dg[i])/2 for i in range(n))/n
    assert deriv.l>0
    return c,D,deriv,[[s*(a[i]*(P[i]-c)+t[i]*(F[i]-d)/2)-D/2
                         for i in range(n)] for s,(P,_,F,_) in zip((1,-1),seq)]

@lru_cache(None)
def indices(r):
    # low order bits encode the ray on the right, nearest bit most significant
    R=1<<r
    rev=np.array([int(format(i,'0%db'%r)[::-1],2) for i in range(R)])
    return rev

def rays(b,q,r):
    assert 0<b.l<=b.h<=101*S//100 and 0<=q.l<=q.h<=S
    # enclose arbitrary directional odds with the correct dependence on the bits
    lo=np.array([0],dtype=np.int64)
    hi=np.array([b.h],dtype=np.int64)
    a=b*q
    for j in range(r):
        lo,hi=(np.concatenate([w.l*S//(S+hi) for w in (a,b)]),
               np.concatenate([-((-w.h*S)//(S+lo)) for w in (a,b)]))
    return lo,hi

def local(b,q,r,c,d):
    assert 0<=c.l<=c.h<=S and 0<=d.l<=d.h<=S
    ends=rays(b,q,r)
    U=0
    for X,Y in product(ends,repeat=2):
        x=X[indices(r),None]
        y=Y[None,:]
        den=S+x+y
        p=y*S//den
        f=(S*S)//den
        u=np.maximum(p+1-c.l,c.h-p)
        v=np.maximum(f+1-d.l,d.h-f)
        U=np.maximum(U, u+(v+1)//2)
    assert np.max(U)<=2*S
    return U.ravel()

def graph(W,good=None,cost=0,steps=300):
    """Longest paths, charging each bad to good transition."""
    assert steps<=1000 and 0<=cost<=10*S and np.max(np.abs(W))<=4*S
    v=np.zeros_like(W)
    h=len(W)//2
    for j in range(steps):
        m=np.maximum(v[::2],v[1::2])
        x=v.copy()
        if cost:
            k=v+good*cost
            z=np.maximum(k[::2],k[1::2])
            for sl in (slice(h),slice(h,None)):
                x[sl]=np.maximum(v[sl],W[sl]+np.where(good[sl],m,z))
        else:
            for sl in (slice(h),slice(h,None)):
                x[sl]=np.maximum(v[sl],W[sl]+m)
        if np.array_equal(v,x):
            return j
        v=x
    return -1

def sharp(b,q,n,d,r,steps=300):
    c,D,deriv,rows=center(b,q,n,d)
    W=local(b,q,r,c,d)-D.l//2
    good=np.zeros_like(W,dtype=bool)
    cost=0
    lo,hi=rays(b,q,r)
    width=0
    for first,row in zip((1,0),rows):
        ids=[]
        for i in range(n):
            u=0
            for j in range(i-r,i+r):
                u=2*u+(first^(j%n%2))
            assert not good[u]
            good[u]=True
            ids.append(u)
            for m in (indices(r)[u>>r],u%2**r):
                width=max(width,int(hi[m]-lo[m]))
        for i,u in enumerate(ids):
            assert ids[(i+1)%n] in ((2*u)%len(W),(2*u+1)%len(W))
        for i,u in enumerate(ids):
            W[u]=row[i].h
        surplus=int(W[ids].sum())
        assert surplus>=0
        W[ids[0]]-=surplus
        cost=max(cost,surplus)
    assert all(sum(good[(2*u+j)%len(W)] for j in (0,1))==1 for u in np.flatnonzero(good))
    charge=cost+7*width
    W[~good]+=1
    return graph(W,good,charge,steps),D,c,deriv,cost,width

def loose(b,q,n,d,r,target,steps=100):
    seq=motif(b,q,n)
    (p,_,f,_),(y,_,g,_)=seq
    c=sum((-1)**i*(p[i]+y[i])+(1 if f[i].l>g[i].l else -1)*(f[i]+g[i]-2*d)/2
          for i in range(n))/2
    return graph(local(b,q,r,c,d)-(target//2-1),steps=steps)

def rectangle(Q,n,h,r,eps,unit):
    # rectangle 1<=B<=1+eps/S, |q-Q/S|<=eps/S
    d=I(h)
    bottom=S-14*eps
    tight=prefix=ordinary=0
    longest=0
    least=S
    for l in range(bottom,S+eps,unit):
        for k in range(Q-eps,Q+eps,unit):
            j,_,_,deriv,_,_=sharp(I(l,min(l+unit,S+eps)),
                                  I(k,min(k+unit,Q+eps)),n,d,r,80)
            assert j>=0,(Q,l,k)
            least=min(least,deriv.l)
            longest=max(longest,j)
            tight+=1
    # fixed lower bound follows by box inclusion at b=1
    target=center(I(S),I(Q+eps),n,d)[1].l
    assert target>400000000
    deficit=S-bottom
    cutoff=450000000 if n==7 else S//3
    if n==7:
        assert Q-eps>=150000000 and target>410000000
    while deficit<S-cutoff:
        U=S-deficit
        L=max(cutoff,U-min(deficit//2,S//20))
        b,q=I(U),I((Q-eps)*L//U)
        dh=I(h+deficit//4)
        j=loose(b,q,n,dh,r,target,65)
        if j<0:
            j,D,_,_,_,_=sharp(b,q,n,dh,r,80)
            assert j>=0 and D.h<target,(Q,L,U,D,target)
            prefix+=1
        else:
            ordinary+=1
        longest=max(longest,j)
        deficit=S-L
    print(f'n={n} Q={Q} eps={eps} r={r} tight={tight} derivative_min={least}')
    print(f'  target={target} sharp_below={prefix} loose={ordinary} iterations_max={longest}')
    print(f'  center D={center(I(S),I(Q),n,d)[1]}')

if __name__=='__main__':
    assert __debug__
    print('Scale',S)
    rectangle(40000000,3,529000000,6,50000,8000)
    rectangle(120000000,5,502500000,7,10000,4000)
    rectangle(160000000,7,500650000,8,100,100)

