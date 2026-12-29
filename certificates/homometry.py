"""Exact finite certificates, gap identities and narrow-alphabet line tests."""
from fractions import Fraction as F
from collections import Counter
assert __debug__
from math import isqrt

def spin(s):
    return [2*int(c)-1 for c in s]
def ac(x,cyc=True):
    y=x+x if cyc else x
    return [sum(u*v for u,v in zip(x,y[j:])) for j in range(len(x))]
def stagger(x):
    return [v*(-1)**i for i,v in enumerate(x)]
def neg(x):
    return [-v for v in x]
def fmt(z,p=15):
    l=z.numerator*10**p//z.denominator
    def show(k):
        return ('-' if k<0 else '')+str(abs(k)//10**p)+'.'+str(abs(k)%10**p).zfill(p)
    return '['+show(l)+', '+show(l+1)+']'

def traces(weights,h):
    # M_i=[[h,w_i],[h,0]], cycle product rotated by exact conjugation
    a,b,c,d=1,0,0,1
    det=1
    for w in weights:
        a,b,c,d=h*(a+b),w*a,h*(c+d),w*c
        det*=-h*w
    t=a+d
    occ=[]
    for w in weights:
        occ.append(a-c)  # trace of occupied part of first matrix times rest
        assert c%h==d%h==(a-c)%w==(b-d)%w==0
        a,b,c,d=c+d,c//h*w,(a-c+b-d)//w*h,a-c
        assert a+d==t
    return t,det,occ

def finite(x):
    n=len(x)
    assert sum(x)==0
    s=''.join(str((a+1)//2) for a in x)
    y=''.join('1' if a<0 else '0' for a in x)
    assert y not in s+s and y[::-1] not in s+s
    t,_,u=traces([1000 if a>0 else 196 for a in x],1000)
    v,_,w=traces([1000 if a<0 else 196 for a in x],1000)
    t0,_,u0=traces([195]*n,1000)
    assert t==v and t>t0 and sum(u)==sum(w) and sum(u)*t0>sum(u0)*t
    assert u[2]*t0<u0[2]*t<w[2]*t0
    z=[a-b for a,b in zip(u,w)]
    tv=F(sum(max(abs(a),abs(z[i-1]),abs(a+z[i-1])) for i,a in enumerate(z)),t*n)
    return tv,[F(u[2],t),F(u0[2],t0),F(w[2],t),F(sum(u),n*t)-F(sum(u0),n*t0)]

def strict(seed,L=4,k=2):
    a=stagger([v for c in spin(seed) for v in [c]*L])*k
    return [j for b in '001011' for j in ((a+neg(a)) if b=='0' else (neg(a)+a))]
def gapword(x,n):
    return stagger([(-1)**i for i,j in enumerate(x) for _ in range(n+j)])
def windows(x,k):
    return Counter(tuple((x+x)[i:i+k]) for i in range(len(x)))
def blocksum(x,k):
    return sorted(sum((x+x)[i:i+k]) for i in range(len(x)))
def line(x):
    # x has odd length, its complement for original spins follows it
    x=x+neg(x)
    h=10**95
    t,g,u=traces([200 if v>0 else 39 for v in x],200)
    root=isqrt((t*t-4*g)*h*h)
    # floor of h*(2p_i-1) using lower root. Error <2 units
    assert root>h and all(abs(2*a-t)**2<=t*t-4*g for a in u)
    p=[(2*a-t)*h*h//root for a in u]
    z=[p[i]-p[i-len(x)//2] for i in range(len(x))]
    return [F(sum(max(abs(a),abs(z[i-1]),abs(a+z[i-1])) for i,a in enumerate(z)),4*h),
            F(sum(abs(a-z[i-2]) for i,a in enumerate(z)),8*h)]

def run():
    out=[]
    def log(*args):out.append(' '.join(map(str,args)))
    a,b='000111011011','000010110011'
    assert ac(spin(a),False)==ac(spin(b),False)
    log('aperiodic',ac(spin(a),False))
    u,v=strict(a),strict(b)
    assert ac(u)==ac(v)
    log('strict N',len(u),'high 1 low .196 baseline .195, target edge 2')
    d,e=None,None
    for x in (u,v):
        tv,vals=finite(x)
        log('D',fmt(tv),'pX,p0,pY,mean gain/site',*[fmt(z,8) for z in vals])
        d,e=e,tv
    log('first minus second',fmt(d-e))
    assert F(27684702413,10**15)<d-e<F(27684702414,10**15)
    x,y=[list(map(int,s)) for s in ('000111101002','000111002011')]
    assert windows(x,2)==windows(y,2)
    for k in range(1,13):
        assert blocksum(x,k)==blocksum(y,k)
        if k<=6:log('block',k,blocksum(x,k))
    log('triple surplus X',windows(x,3)-windows(y,3),'Y',windows(y,3)-windows(x,3))
    for n in (5,6,11,12,21,22,35,36,55,56):
        a,b=gapword(x,n),gapword(y,n)
        assert ac(a+neg(a))==ac(b+neg(b))
        k=n%2
        z=line(b)[1-k]-line(a)[1-k]
        assert z>F(20*len(a),10**95)
        log('n',n,'N*(Y-X) per list',('D' if k else 'H'),f'{float(z):.10e}')
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    s=run()
    print(s)

