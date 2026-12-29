"""Rational interval verification. No nonstandard libraries. Jets store Taylor coefficients to degree 2."""
from fractions import Fraction as F
assert __debug__
def box(x):
    return x if isinstance(x,I) else I(x)
class I:
    def __init__(self,a,b=None):
        self.a,self.b=F(a),F(a if b is None else b)
        assert self.a<=self.b
    def __add__(self,b):
        b=box(b)
        return I(self.a+b.a,self.b+b.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        b=box(b)
        c=[x*y for x in (self.a,self.b) for y in (b.a,b.b)]
        return I(min(c),max(c))
    __rmul__=__mul__
    def inv(self):
        assert self.a*self.b>0
        return I(1/self.b,1/self.a)
    def __truediv__(self,b):return self*box(b).inv()
    def __rtruediv__(self,b):return self.inv()*b
    def bounds(self,lo,hi):
        assert F(lo)<self.a<=self.b<F(hi), (self,lo,hi)
        return self
    def __repr__(self):
        return '[%.12g, %.12g]'%(float(self.a),float(self.b))
def jet(v):return v if isinstance(v,J) else J(v)
class J:
    def __init__(self,a,b=0,c=0):self.x=tuple(map(box,(a,b,c)))
    def __add__(self,v):return J(*(i+j for i,j in zip(self.x,jet(v).x)))
    __radd__=__add__
    def __neg__(self):return J(*(-i for i in self.x))
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        y=jet(v).x
        return J(*(sum(self.x[k]*y[i-k] for k in range(i+1)) for i in range(3)))
    __rmul__=__mul__
    def inv(self):
        a,b,c=self.x
        return J(1/a,-b/(a*a),(b*b-a*c)/(a*a*a))
    def __truediv__(self,v):return self*jet(v).inv()
    def __rtruediv__(self,v):return self.inv()*v
def reference(a,b):
    # rational enclosure of sqrt(q^2+4)
    from math import isqrt
    p=10**22
    q=I(a,b)
    low=isqrt(int((q.a*q.a+4)*p*p))
    high=1+isqrt(int((q.b*q.b+4)*p*p))
    z=I(F(low,p),F(high,p))
    h=J((z-q)/2,(q/z-1)/2,1/(z*z*z))
    l=h-1+J(q,1)
    t=h*l/((1+h)*(1+l))
    s=h/(1+h)+l/(1+l)
    E=(1-s-(8+3*s)*t-t*t)/((1+s+t)*(1-t))
    R=1/((1+h)*(1+l))
    return h.x[0],l.x[0],t.x[0],E.x,R.x
lo,hi="0.19558470003657","0.19558470003658"
assert reference(lo,lo)[3][0].a>0>reference(hi,hi)[3][0].b
h,l,t,E,R=reference(lo,hi)
print('q bracket',lo,hi,'h,l,t',h,l,t)
print('E, E1, E2',E[0],E[1],2*E[2],'F, F1, F2',R[0],R[1],2*R[2])
assert (h*l).b<F(1,8)
t.bounds(".044",".045")
E[1].bounds("-1.54","-1.52")
R[1].bounds("-.125","-.123")
f=R[0]
K=3*E[1]*f*f/(4*R[1])
curv=6*(E[2]-E[1]*R[2]/R[1])
print('K',K.bounds("2","2.2"),'limiting normalized curvature',curv.bounds("4.5","4.9"))
s=h/(1+h)+l/(1+l)
L=h/(1+2*h)+l/(1+2*l)
M=L*t*(2+s)/(s+2*t)
D=[2*(1-L),L-M,M-t*L]
print('D/j',D)
(D[1]/D[0]).bounds(".28",".29")
(D[2]/D[1]).bounds(".15",".16")
((h-l)*(1-L)/(1+h+l)).bounds(".23",".25")
# a,b are coefficients on left and right. c is the absolute limiting bias coefficient.
half=F(1,2)
p=F(1,4)
rows=[(-p,-p,half),(-half,0,f/2),(1,0,f),(0,3*half,f/2),(0,half,f/2),
      (-p,p,f/2),(p,-5*p,f/2),(1,0,1),(0,1,half),(-p,-half,3*p),
      (-p,half,3*p),(p,-half,p)]
for a,b,c in rows:
    for u,v in [(a,b),(b,a)]:
        for i in (0,1):
            r=(u*D[i]-v*D[i+1])/c
            if r.b<0:r=-r
            r.bounds(".050","8")
            assert r.b<F(93,100) or r.a>F(11,10)
print('48 checks of limiting tail/bias magnitude ratios passed')

