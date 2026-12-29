"""Integer enclosures. No nonstandard dependencies."""
from math import isqrt
from fractions import Fraction as F
from itertools import product
N=12
P,R={0,1,4,6},{0,1,3,7}
U=set(range(N))
Z=10**34

def corr(s):
    return [sum((i+j)%N in s for i in s) for j in range(N)]

def orbit(s):
    return {frozenset((e*i+j)%N for i in s) for e in (-1,1) for j in U}

def trace_data(s):
    # Separate terms of the trace by power of q and occupation at i.
    counts=[[0]*7 for _ in range(N+1)]
    for x in product((0,1),repeat=N):
        if any(a and x[i-1] for i,a in enumerate(x)): continue
        k=sum(a for i,a in enumerate(x) if i not in s)
        counts[N][k]+=1
        for i,a in enumerate(x): counts[i][k]+=a
    return counts

data={frozenset(s): trace_data(s) for s in (P,R,U-P,U-R)}
def bounds(s,a,b,h):
    c=data[frozenset(s)]
    def vals(x):
        p=[x**k*h**(6-k) for k in range(7)]
        return [sum(i*j for i,j in zip(row,p)) for row in c]
    l,r=vals(a),vals(b)
    k=N-len(s)
    def root(x,y):
        return isqrt((x*x-4*y**k*h**(12-k))*Z**2)
    d0,d1=root(l[-1],b),root(r[-1],a)+1
    assert 0<d0<d1
    # Bounds on Z*(2p_i-1), rounded outward
    def ratio(x,lower):
        den=d0 if (x<0)==lower else d1
        return (x*Z**2)//den if lower else -((-x*Z**2)//den)
    return [(ratio(2*x-r[-1],True),ratio(2*y-l[-1],False))
            for x,y in zip(l[:-1],r[:-1])]

def mag(x):
    a,b=x
    return max(0,a,-b),max(-a,b)
def score(s,a,b,h):
    ds=[(l-v,r-u) for (l,r),(u,v) in zip(bounds(s,a,b,h),bounds(U-s,a,b,h))]
    out=[0,0]
    for i,x in enumerate(ds):
        y=ds[i-1]
        for j in range(2):
            out[j]+=mag(x)[j]+mag(y)[j]+mag((x[0]+y[0],x[1]+y[1]))[j]
    return out  # scale 4*N*Z

def fmt(l,r,den=4*N*Z,digits=15):
    def show(x):
        return ('-' if x<0 else '')+str(abs(x)//10**digits)+'.'+str(abs(x)%10**digits).zfill(digits)
    return '['+show(l*10**digits//den)+', '+show(-((-r*10**digits)//den))+']'

def mesh(m):
    lo,hi=10**60,-10**60
    for a in range(195*m,196*m):
        x,y=score(P,a,a+1,1000*m)
        u,v=score(R,a,a+1,1000*m)
        lo,hi=min(lo,x-v),max(hi,y-u)
    return fmt(lo,hi)

def qsign(q):
    a,b=F(0),F(1)
    for _ in range(120):
        v=(a+b)/2
        if (1-q*v)*(1-v)>v: a=v
        else: b=v
    def num(v):
        s,t=(1+q)*v,q*v*v
        return 1-s-(8+3*s)*t-t*t
    assert num(b)>0 or num(a)<0
    return '+' if num(b)>0 else '-'

def run():
    assert corr(P)==corr(R) and not orbit(P)&orbit(R)
    lines=['overlap '+str(corr(P)),'spin '+str([N-4*len(P)+4*z for z in corr(P)])]
    pts=[]
    for s in (P,R,U-P,U-R):
        lines.append(f'{sorted(s)} orbit {len(orbit(s))} trace {data[frozenset(s)][-1]}')
    for s in (P,R):
        pts.append(score(s,195,195,1000))
        lines.append('score at .195 '+fmt(*pts[-1]))
    (x,y),(u,v)=pts
    lines.append('contrast at .195 '+fmt(x-v,y-u))
    for m in (100,1000):
        lines.append(f'{m} closed cells '+mesh(m))
    for q in ['0.195','0.19558470003657','0.19558470003658','0.196']:
        lines.append(q+' E sign '+qsign(F(q)))
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    out=run()
    print(out)
