"""Outward integer intervals for four bodies and the fixed-count cluster."""
from itertools import combinations
from collections import Counter
from math import isqrt

S = 10**25


def box(x):
    return x if isinstance(x,I) else I(x*S)


class I:
    def __init__(self,l,h=None):
        self.l,self.h = l,l if h is None else h
        assert type(self.l) is int and type(self.h) is int and self.l<=self.h

    def __repr__(self):
        return f"[{self.l}, {self.h}]/{S}"

    def __add__(self,x):
        x = box(x)
        return I(self.l+x.l,self.h+x.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h,-self.l)

    def __sub__(self,x):
        return self+-x

    def __rsub__(self,x):
        return -self+x

    def __mul__(self,x):
        x = box(x)
        t = [a*b for a in (self.l,self.h) for b in (x.l,x.h)]
        return I(min(t)//S,-(-max(t)//S))

    __rmul__ = __mul__

    def __truediv__(self,x):
        x = box(x)
        assert x.l>0
        return self*I(S*S//x.h,-(-S*S//x.l))

    def __rtruediv__(self,x):
        return box(x)/self

    def __pow__(self,n):
        assert n>=0
        t = box(1)
        for _ in range(n):
            t *= self
        return t

    def inside(self,x,y,scale):
        assert x*S < self.l*scale and self.h*scale < y*S, self


def root(x):
    x = box(x)
    return I(isqrt(x.l*S),isqrt(x.h*S)+1)


def atan(x):
    for _ in range(4):
        x = x/(1+root(1+x*x))
    assert max(abs(x.l),abs(x.h))*10<S
    y = -x*x
    a = box(0)
    for i in reversed(range(13)):
        a = 1/box(2*i+1)+a*y
    return 16*x*a+I(-1,1)


pi = 4*atan(box(1))


def tetrahedron():
    R,h,m = box(5)/2,root(3)/2,root(2)
    def cut(j):
        return (j*j*h*m-root((1+2*j*j)*R*R-j*j*h*h))/(1+2*j*j)
    z1,z2 = cut(1),cut(2)
    c = 1/root(6)
    v = (z2-c)/m
    co = root(1-v*v)
    angle = atan(v/co)
    moments = (angle+pi/2,-co,(angle+pi/2-v*co)/2,-co+co**3/3)
    b = (15*root(3)/4,-box(49)/6,-4*root(3)/3,12)
    def pole(a,d):
        s = root(a*a-d*d)
        return 2*(atan((a*v/(1+co)+d)/s)-atan((d-a)/s))/s
    bsum = sum(x*y for x,y in zip(b,moments))
    bsum += R**3*((R*m-h)*pole(R-c,-m)-(R*m+h)*pole(R+c,m))/3
    primitive = R*R*z2-z2**3/3
    segment = primitive*pi/3-bsum/root(3)
    one = pi*(primitive+2*R**3/3)-3*segment+root(3)/m*(h-m*z2)**3
    gain = (4*4*pi*R**3/3-4*one)/(32*pi/3)
    # log(10) = 3 log(2) + log(5/4)
    def ln(d):
        return 2*sum(1/box((2*k+1)*d**(2*k+1)) for k in range(28))+I(0,1)
    A = 3*(box(22)/10*4*(3*ln(3)+ln(9))+box(7)/2)-8*box(865)/100
    print("gain, critical loadings",gain,A/gain,A*8/33)
    gain.inside(46732862641,46732862643,10**10)
    (A/gain).inside(4468475365,4468475368,10**10)
    (A*8/33).inside(506241564,506241566,10**9)


def kernels(n=2048):
    end = (1+root(box(7)/2))/2
    def integral(left,right):
        width = (right-left)/n
        single = double = 0
        for i in range(n):
            x = left+width*(2*i+1)/2
            a = box(9)/4-x*x
            b = box(9)/4-(x-1)**2
            t = 1-x
            h = root(a-t*t)
            lens = a*(pi/2-atan(t/h))+b*atan(h/x)-h
            single += pi*a-lens
            # The part of the nearer DNA disk beyond the midplane was
            # included in its lens. Restore that cap on each half.
            if left.h < S:
                q = root(b-1)
                double += pi*a-2*lens+2*(b*atan(q)-q)
        err = I(-100*S,100*S)*width*width
        return single*width+err,double*width+err
    x,y = integral(box(1)/2,box(1))
    z,_ = integral(box(1),end)
    return [(3*(x+z)/(2*pi),3*z/(2*pi)),(3*y/(2*pi),box(0))]


def exponential(x):
    assert 0<=x.l and x.h<S
    a = box(1)
    for i in range(24,0,-1):
        a = 1+x*a/i
    return a+I(0,2)


def clusters():
    counts = Counter()
    for sites in combinations(range(16),4):
        gaps = [b-a for a,b in zip(sites,sites[1:])]
        counts[max(gaps)<=3,gaps.count(1),gaps.count(2)] += 1
    assert sum(counts.values())==1820 and sum(v for (c,i,j),v in counts.items() if c)==270
    for (a,b),low,high in zip(kernels(),[10618,10025],[10620,10028]):
        masses = [0,0]
        for (c,i,j),v in counts.items():
            masses[c] += v*exponential((i*a+j*b)/5)
        u,t = masses
        ratio = 1550*t/(270*u)
        print("kernels, probability and odds multiplier",a,b,t/(t+u),ratio)
        ratio.inside(low,high,10000)


if __name__=="__main__":
    tetrahedron()
    clusters()
