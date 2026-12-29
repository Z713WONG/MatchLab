"""Directed rational checks for the bounds in 4.14, 5.13, 5.14, 7.18 and 8.17."""
from fractions import Fraction as F
from math import factorial
from itertools import product


def exp_bounds(y):
    # Taylor's theorem on [-1/4, 1/4], exp(1/4) < 2 by geometric majorization.
    assert abs(y) <= 16
    t = F(y)/64
    a = sum(t**k/factorial(k) for k in range(20))
    err = 2*F(1,4)**20/factorial(20)
    assert a > err
    return (a-err)**64, (a+err)**64


def report(label, lo, hi):
    n = 10**14
    def decimal(k):
        return f"{k//n}.{k%n:014d}"
    print(label, decimal(lo*n//1), decimal(-((-hi*n)//1)))


def arctan_reciprocal(n):
    # Two successive partial sums for the alternating series.
    s = sum(F((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(12))
    return s, s + F(1,25*n**25)


def lens(s):
    assert 1 <= s <= 3
    return (6+s)*(3-s)**2/16


def pool():
    h, d = F('2.085'), F('1.085')
    a = exp_bounds(-3*h*h/250)[0]
    u = exp_bounds(F('8.65'))[0]
    V = (h**3-1)/3
    integral = a*u*(F('.7730625')*(d*d-1)/2+2*(d**3-1)/3-5*(d**4-1)/8)/4
    assert integral > F('16.53') and integral/(integral+V)>F('.86')
    assert integral/V>F('6.15')
    c = (F('1.5')**3-1)/(3*V*a)
    M = exp_bounds(F('.35'))[1]
    assert 0<c<1 and lens(F(1))==F('1.75')
    split = c*M+(1-c)*exp_bounds(lens(F('1.5'))/5)[1]
    assert split < F('1.293')
    lo,hi = [(1+F('.86')*(x-1))/F('1.293') for x in exp_bounds(lens(d)/5)]
    assert F('1.028') < lo <= hi < F('1.029')
    report("closed ratio expression",lo,hi)
    # Machin's identity and rational one-sided square roots.
    pi = F('3.14159')
    assert 16*arctan_reciprocal(5)[0]-4*arctan_reciprocal(239)[1] > pi
    k = F('4.14594')
    assert k*k*pi > 16*F('1.5')**3
    x = F('1397.54')
    assert x*x<125**3 and x/k > h**3/3
    excess = (M-1)*M*(64-h**3)/(3*(x/k-h**3/3))
    assert excess < F('.03260')
    assert F('1.028')*F('6.15')>1+excess
    lower = (1+F('.028')*F('6.15')/F('10.15'))/(1+F('.2')*F('.03260'))
    assert lower>F('1.010')
    report("endpoint",lower,lower)
    for label,x in [('capture lower',integral),('split upper',split),('excess upper',excess)]:
        report(label,x,x)


def closure():
    lo,hi = exp_bounds(F('-3.8'))
    w=F(1,4)
    assert (1+w)*(1+57*w*hi)<F('1.649')<1+7*w
    assert 1140*lo-24>F('1.50')
    report("w=4 difference",1140*lo-24,1140*hi-24)


def margins():
    # Absolute value has strict midpoint slack at the symmetric kink.
    assert abs(F(0)) < (abs(F(-1))+abs(F(1)))/2
    for a,b,s in product((-2,-1),(1,2),(F(0),F(1,3),F(1))):
        assert abs((1-s)*a+s*b) <= (1-s)*abs(a)+s*abs(b)
    # Pointwise algebra of the reset counterexample, independent of its IVT step.
    for r,d in product((F(2,5),F(9,20),F(1,2)),(20,100,400)):
        def G(e):
            return r**e if e%2 else (r**(e-1)+r**(e+1))/2-r**(2*e)
        def B(e):
            return (e+1)*G(e)-e*G(e+1)
        m = r**(2*d)
        A = (B(d-1)+B(d))/2
        assert A-B(d)==B(d-1)-A==d*m
        assert (d+1)*(A-G(d))/d-(A-G(d+1)) == m
        assert 4*abs(r**(2*d)-r**(2*d+2)) > m
    # Four terminal sectors for a detached edge vs a single left incidence.
    for D,U,V,W in [(8,0,0,0),(1,3,0,0)]:
        assert F(W,D)-F(U*V,D**2)==0
        assert (F(U+V,D)>0)==(D==1)


if __name__ == "__main__":
    margins()
    closure()
    pool()
    print("rational comparisons passed")

