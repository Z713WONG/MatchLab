"""Unit ceiling. Outward interval arithmetic and exact integer potentials."""
import numpy as np, time
M=2**44
assert __debug__
from fractions import Fraction as F
up=lambda x: np.nextafter(x,np.inf); dn=lambda x: np.nextafter(x,-np.inf)
class V:                                   # vector interval
    __slots__=("l","h")
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=np.asarray(l if h is None else h,float)
    def __add__(a,b): b=iv(b); return V(dn(a.l+b.l),up(a.h+b.h))
    __radd__=__add__
    def __neg__(a): return V(-a.h,-a.l)
    def __sub__(a,b): return a+(-iv(b))
    def __rsub__(a,b): return iv(b)+(-a)
    def __mul__(a,b):
        b=iv(b); p=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
        return V(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b); assert np.all(b.l>0); p=[a.l/b.l,a.l/b.h,a.h/b.l,a.h/b.h]
        return V(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    def __rtruediv__(a,b): return iv(b)/a
    def __getitem__(a,i): return V(a.l[i],a.h[i])
def iv(x): return x if isinstance(x,V) else V(x)
def vabs(a):
    return V(np.where((a.l<=0)&(a.h>=0),0.0,np.minimum(abs(a.l),abs(a.h))),np.maximum(abs(a.l),abs(a.h)))
def cat(a,b): return V(np.concatenate([a.l,b.l]),np.concatenate([a.h,b.h]))
def rays(b,q,r):
    """odds x and db-derivative dx for every r-bit ray (nearest bit most significant); dx in [0,1]"""
    x=V([0.0],[float(b.h)]); dx=V([0.0],[1.0]); one=V(1.0)
    for j in range(r):
        o=1.0/(x+1.0); g=o*(1.0-b*dx*o)
        g=V(np.maximum(g.l,0.0),np.minimum(g.h,1.0))
        x,dx=cat(b*q*o,b*o),cat(q*g,g)
    return x,dx
def ray_word(b,q,bits,r):
    """odds after reading bits (nearest first), vectorised over rows"""
    n=bits.shape[0]; x=V(np.zeros(n),np.full(n,float(b.h))); dx=V(np.zeros(n),np.ones(n))
    for j in range(r-1,-1,-1):
        o=1.0/(x+1.0); g=o*(1.0-b*dx*o); g=V(np.maximum(g.l,0.0),np.minimum(g.h,1.0))
        bt=bits[:,j]==1; m=V(np.where(bt,1.0,float(q.l)),np.where(bt,1.0,float(q.h)))
        x,dx=b*m*o,m*g
    return x,dx
def score(x,y,c,d):
    """upper bound of S over the box: S is a max of linear-fractional functions, so corners suffice"""
    best=None
    for X in (x.l,x.h):
        for Y in (y.l,y.h):
            D=V(X)+V(Y)+1.0; s=vabs(V(Y)/D-c).h+0.5*vabs(1.0/D-d).h
            best=s if best is None else np.maximum(best,s)
    return up(up(best))
def dscore(x,y,dx,dy,c,d):
    """lower bound of dS/db"""
    o=1.0/(x+y+1.0); p=y*o; f=o; s=dx+dy
    dp=o*(dy-p*s); df=-(o*o*s)
    def ab(u,du):
        lo=np.where(u.l>0,du.l,np.where(u.h<0,-du.h,np.minimum(du.l,-du.h))); return lo
    return dn(dn(ab(p-c,dp)+0.5*ab(f-d,df)))
def periodic(b,q,bits,reps=40):
    n=len(bits); B=np.array([[bits[(i-1-j)%n] for j in range(reps)] for i in range(n)]); A=np.array([[bits[(i+j)%n] for j in range(reps)] for i in range(n)])
    x,_=ray_word(b,q,B,reps); y,_=ray_word(b,q,A,reps); o=1.0/(x+y+1.0); return y*o,o
def rev(r):
    i=np.arange(1<<r); o=np.zeros_like(i)
    for k in range(r): o=(o<<1)|((i>>k)&1)
    return o
def full_weights(b,q,r,c,d):
    x,dx=rays(b,q,r); rv=rev(r); R=1<<r
    W=np.empty((R,R))
    for i in range(0,R,128):
        W[i:i+128]=score(x[rv[i:i+128,None]],x[None,:],c,d)
    return W.ravel()
def relax(W,root,steps=600):
    """full de Bruijn graph; longest path to root. Returns v with W_i <= v_i - v_j on all arcs or None"""
    v=np.full_like(W,-100*M); v[root]=0; h=len(W)//2
    for j in range(steps):
        m=np.maximum(v[::2],v[1::2]); new=np.maximum(v,np.concatenate([W[:h]+m,W[h:]+m]))
        assert np.max(abs(new))<200*M
        if np.array_equal(new,v): break
        v=new
    else: return None
    return v
def word8(n=8):
    s=[];c=1
    for k in range(2):
        for i in range(n): s.append(c); c^=1
        c^=1
    return s
def certificate(q0,eq,c0,tmax,r=8,rf=14,eps=3e-6,theta=2e-3,kappa=0.02,verbose=True):
    q=V(dn(float(q0-eq)),up(float(q0+eq))); one=V(1.0); c=iv(float(c0))
    bits=word8(); n=16
    p,f=periodic(one,q,bits); d=V(min(f.l[4],f.l[12]),max(f.h[4],f.h[12]))     # d(q)=f_4(q)
    s=vabs(p-c)+0.5*vabs(f-d); T=V(0.0)
    # C_8/2 = mean S over the orbit, exact because c,d separate (checked), f_4=f_12=d
    hi=np.array(bits)==1
    assert np.all((p-c).l[hi]>0) and np.all((p-c).h[~hi]<0)
    for i in range(1,8):
        if i!=4: assert (f.l[i]>d.h)!=(f.l[i+8]>d.h) and (f.h[i]<d.l)!=(f.h[i+8]<d.l)
    assert (f.l[0]>d.h)!=(f.l[8]>d.h) and (f.h[0]<d.l)!=(f.h[8]<d.l)
    for i in range(n): T=T+s[i]
    T=T/16.0
    strip=V(dn(1.0-tmax),1.0)
    t0=time.time()
    W=full_weights(strip,q,r,c,d)-float(T.l)+1e-13
    # potentials from the b=1 cell are enough for the strip if eps absorbs the difference
    root=int(''.join(map(str,[bits[(j-r)%n] for j in range(2*r)])),2)
    weight=np.ceil(up(W-eps)*M).astype(np.int64)
    v=relax(weight,root)
    if v is None: return "coarse graph has a cycle above eps"
    h=len(W)//2; N=len(W); idx=np.arange(N)
    slack=np.stack([v-v[(2*idx)%N]-weight,v-v[(2*idx+1)%N]-weight],1); assert slack.min()>=0
    cheap=slack<=theta*M                    # arc u->(2u+bit)
    # core words of length 2rf : all 2r+1 subwords cheap
    L=2*r; cur=idx.copy()                 # words of current length, stored as ints
    for ln in range(L,2*rf):
        tail=cur&(N-1); nxt=[]
        for bit in (0,1):
            nxt.append((cur[cheap[tail,bit]]<<1)|bit)
        cur=np.concatenate(nxt)
    core=np.sort(cur); m=len(core)
    B=np.empty((m,2*rf),np.int8)
    for t in range(2*rf): B[:,t]=(core>>(2*rf-1-t))&1
    left=B[:,:rf][:,::-1]; right=B[:,rf:]
    x,_=ray_word(one,q,left,rf); y,_=ray_word(one,q,right,rf)
    W0=score(x,y,c,d)-float(T.l)+1e-13
    X,dX=ray_word(strip,q,left,rf); Y,dY=ray_word(strip,q,right,rf)
    D=dscore(X,Y,dX,dY,c,d)
    # arcs inside the core
    mask=(1<<(2*rf))-1; succ=[]
    for bit in (0,1):
        t=((core<<1)|bit)&mask; k=np.searchsorted(core,t); k[k==m]=0
        ok=(core[k]==t)&cheap[core&(N-1),bit]; succ.append((k,ok))
    # good cycle
    ids=[]
    for i in range(n):
        u=0
        for j in range(i-rf,i+rf): u=2*u+bits[j%n]
        k=np.searchsorted(core,u); assert core[k]==u,"good word not in core"; ids.append(k)
    good=np.zeros(m,bool); good[ids]=True; assert good.sum()==n
    W0[~good]+=1e-12
    W0=np.ceil(W0*M).astype(np.int64)
    W0[ids]=np.ceil((s-T).h*M).astype(np.int64)
    surplus=int(W0[ids].sum()); assert surplus>=0; W0[ids[0]]-=surplus
    width=max(np.max((x.h-x.l)[ids]),np.max((y.h-y.l)[ids])); cost=int(np.ceil((7*width+1e-13)*M))+surplus
    for a,i in enumerate(ids):            # unique good successor
        assert sum(int(ok[i]) and good[k[i]] for k,ok in succ)==1
    def longest(w,charge,start=None,steps=3000):
        z=np.zeros(m,np.int64)
        if start is not None: z.fill(-100*M); z[start]=0
        for j in range(steps):
            new=z.copy()
            for k,ok in succ:
                e=np.where(good[k]&~good,charge,0); new=np.maximum(new,np.where(ok,w+e+z[k],-100*M))
            assert new.max()<100*M
            if np.array_equal(new,z): return new,j
            z=new
        return None,(new-z).max()
    v0,j0=longest(W0,cost,ids[0])
    if v0 is None: return f"fine graph has positive cycle, growth {j0}"
    D1=np.ceil(up(kappa-D)*M).astype(np.int64)
    v1,j1=longest(D1,0)
    if v1 is None: return f"derivative potential fails, growth {j1}"
    # final check of the arc inequalities
    for k,ok in succ:
        e=np.where(good[k]&~good,cost,0)
        assert np.max((W0+e+v0[k]-v0)[ok])<=0 and np.max((D1+v1[k]-v1)[ok])<=0
    assert v0.min()>-50*M
    vp=v[(core>>(rf-r))&(N-1)]
    osc=max(np.ptp(v0-vp),np.ptp(v0-vp+tmax*v1))/M
    cost=cost/M
    margin=theta-(osc+cost+eps+2*rf*eps)
    if verbose:
        print(f"q0={float(q0)} eq={float(eq):.1e} tmax={tmax}: T in [{T.l:.13f},{T.h:.13f}] core {m} words, width {width:.2e} cost {cost:.2e} iters {j0},{j1} osc {osc:.2e} margin {margin:.2e} time {time.time()-t0:.1f}")
    return margin
def reference_rays(w, reps=60):
    """w: periodic weights (edges). x_i: odds of ray to the left at site i (edges i-1,i-2,...), y_i: right (edges i,i+1..)"""
    n=len(w); x=np.zeros(n); y=np.zeros(n)
    v=0.0
    for k in range(reps*n):
        i=k%n; v=w[(i-1)%n]/(1+v); x[i]=v
    v=0.0
    for k in range(reps*n):
        i=(-k)%n; v=w[i]/(1+v); y[i]=v
    return x,y
def marg(bits,b,q):
    w=np.where(np.array(bits)==1,b,b*q); x,y=reference_rays(w,max(6,80//len(bits)+2)); D=1+x+y
    return y/D, 1/D          # right-edge marginal, vacancy at site i
def word(gaps):
    s=[];c=1
    for g in gaps:
        for i in range(g): s.append(c); c^=1
        c^=1

    return s
def comp_word(gaps):
    """bits with walls separated by gaps; if phase does not close, double"""
    tot=0; s=[]; c=1
    for rep in range(2):
        for g in gaps:
            for i in range(g): s.append(c); c^=1
            c^=1
        if c==1: break
    return s
q0,eq=F(182598,10**6),F(1,10**9); q=V(dn(float(q0-eq)),up(float(q0+eq)))
def target():
    p,f=periodic(V(1.0),q,word8()); n=16; T=V(0.0); c=V(0.15217331); d=V(min(f.l[4],f.l[12]),max(f.h[4],f.h[12]))
    s=vabs(p-c)+0.5*vabs(f-d)
    for i in range(n): T=T+s[i]
    return float((T/16.0).l)
T=target()
def centres(b):
    o=[]
    for n in (7,9):
        X=comp_word([n]); Y=[1-t for t in X]; Q=float(q0)
        p,f=marg(X,b,Q); y,g=marg(Y,b,Q); s=np.where(np.array(X)==1,1,-1); t=np.sign(f-g)
        o.append((.5*np.sum(s*(p+y)+t/2*(f+g)),.5*np.sum(t)))
    d=(o[0][0]-o[1][0])/(o[0][1]-o[1][1]); return round(o[0][0]-o[0][1]*d,9),round(d,9)
def positive_free(W,steps=300):
    v=np.zeros_like(W); h=len(W)//2
    for j in range(steps):
        m=np.maximum(v[::2],v[1::2]); new=np.maximum(v,np.concatenate([W[:h]+m,W[h:]+m]))
        assert new.max()<2**52
        if np.array_equal(new,v): return j
        v=new
    return -1
def coarse(L,U,r):
    c,d=centres((L+U)/2); W=full_weights(V(L,U),q,r,V(c),V(d))-T+1e-12
    return positive_free(np.ceil(W*1e12))        # exact integer arithmetic below 2^53


if __name__=="__main__":
    assert T>0.2039
    # Increasing deficits. Shared endpoints and outward enclosures.
    for start,end,r,ratio in [(1e-5,1e-4,11,1.3),(1e-4,1e-3,9,1.2),(1e-3,.6667,7,1.2)]:
        t=start
        while t<end:
            h=min(end,t*ratio)
            assert coarse(dn(1-h),up(1-t),r)>=0,(t,h)
            t=h
        print("covered deficits",start,end,flush=True)
    assert certificate(q0,eq,F(15217331,10**8),1e-5,9,13,4e-6,1.2e-3)>1e-8
