"""Interval proof of subcritical pure-spacing comparisons, at unit ceiling."""
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
import numpy as np

assert __debug__
spec=spec_from_file_location("eight",Path(__file__).with_name("eight.py"))
tools=module_from_spec(spec)
spec.loader.exec_module(tools)
V,absval,up,dn=tools.V,tools.vabs,tools.up,tools.dn

def dab(x,d):
    u=np.maximum(-d.l,d.h)
    return V(np.where(x.l>0,d.l,np.where(x.h<0,-d.h,-u)),
             np.where(x.l>0,d.h,np.where(x.h<0,-d.l,u)))

def pure(n, q, b=V(1.), db=False):
    word=tools.comp_word([n])
    def ray(bits):
        count=len(bits)
        x,d=V(0.,1.),V(0.,1.) if db else V(-2.,2.)
        w=[b if bit else b*q for bit in bits]
        wp=[(V(1.) if bit else q) if db else (V(0.) if bit else b) for bit in bits]
        states=[None]*count
        for j in range((75//count+2)*count):
            i=j%count
            a=1./(1.+x)
            x=w[i]*a
            d=(wp[i]-x*d)*a
            states[i]=(x,d)
        return states
    def sites(bits):
        left=ray(bits)
        right=ray(bits[::-1])[::-1]
        for i in range(n):
            x,dx=left[i-1]
            y,dy=right[i]
            f=1./(1.+x+y)
            df=-f*f*(dx+dy)
            yield y*f,dy*f+y*df,f,df
    s=V(0.)
    ds=V(0.)
    for i,(X,Y) in enumerate(zip(sites(word),sites([1-t for t in word]))):
        p,dp,f,df=[x-y for x,y in zip(X,Y)]
        s=s+absval(p)
        ds=ds+dab(p,dp)
        if 2*i!=n:  # exact reflection tie
            s=s+absval(f)*.5
            ds=ds+dab(f,df)*.5
    return s/n,ds/n

def certify(test,domains):
    boxes=np.array(domains,float)
    for _ in range(45):
        passed=test(*(V(dn(np.maximum(0.,a)),up(b)) for a,b in zip(boxes.T[::2],boxes.T[1::2])))
        boxes=boxes[~passed]
        if not len(boxes):return
        lengths=boxes[:,1::2]-boxes[:,::2]
        i=2*lengths.argmax(axis=1)
        j=np.arange(len(boxes))
        m=(boxes[j,i]+boxes[j,i+1])/2
        more=boxes.copy()
        boxes[j,i+1]=m
        more[j,i]=m
        boxes=np.vstack([boxes,more])
        assert len(boxes)<100000
    raise ValueError(boxes[0])

end=.195585
def mesh(a,b,n=512):
    x=np.linspace(a,b,n+1)
    return list(zip(x[:-1],x[1:]))

for d,e,x in [(3,5,.0975465259),(5,7,.1436260994),(7,8,.1825865422),
              (8,9,.1826126048),(7,9,.1825979461)]:
    # Enlarge the test on both sides into the proposed bracket.
    lo,hi=x+1e-13,x+1e-10-1e-13
    q=V(x-1e-13,x+1e-10+1e-13)
    assert (pure(d,q)[1]-pure(e,q)[1]).h<0
    def side(q):
        s,ds=pure(d,q)
        t,dt=pure(e,q)
        c=(q.l+q.h)/2
        r=V(c)
        m=pure(d,r)[0]-pure(e,r)[0]+(ds-dt)*(q-c)
        return ((m.l>0) if positive else (m.h<0))
    for positive in (True,False):
        certify(side,mesh(0.,lo) if positive else mesh(hi,end))
    print("unique tie",d,e,x,x+1e-10,flush=True)

for d,e,g in [(1,3,3),(2,3,3),(4,3,5),(6,5,7)]:
    def better(q):
        c=(q.l+q.h)/2
        s,ds=pure(d,q)
        s0=pure(d,V(c))[0]
        def wins(j):
            h=pure(j,V(c))[0]-s0+(pure(j,q)[1]-ds)*(q-c)
            return h.l>0
        return wins(e)|wins(g)
    certify(better,mesh(0,end))
    def scales(q,b):
        s,ds=pure(d,q,b,True)
        return (ds.l>0)|(s.h<.4)
    # Every component of the superlevel set above .4 increases up to b=1.
    certify(scales,[(a,h,u,v) for a,h in mesh(0,end,20) for u,v in mesh(.333,1.,64)])
    print("excluded",d,flush=True)

def critical(q):
    # At B=1, l=h-1+q, h(h+q)=1.
    # direct square root enclosure
    D=V(dn(np.sqrt((q*q+4.).l)),up(np.sqrt((q*q+4.).h)))
    h=(D-q)/2.
    v=h/(1.+h)
    u=q*v
    s=u+v
    t=u*v
    return 1.-s-(8.+3.*s)*t-t*t

assert critical(V(.19558470003,.195584700031)).l>0
assert critical(V(.19558470004,.195584700041)).h<0
# Alternation strictly exceeds .4 throughout.
assert 25*(1000000-195585)**2>4*(4*10**12+195585**2)
print('threshold and baseline checked')

