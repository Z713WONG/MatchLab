"""One-sided derivative bounds for the fixed-size spacing calculation."""
import runpy
from pathlib import Path

core = runpy.run_path(str(Path(__file__).with_name("bridge_check.py")))
Box, num, D, PI, exp, atan, lens, integral = map(
    core.get, ("Box","num","D","PI","exp","atan","lens","integral")
)
one, q = num(1), num(2)
M = exp(num(7)/20)
k0 = (4+M)/5


def first(n=80):
    margins = []
    for i in range(n):
        a = one+num(i)/n
        b = one+num(i+1)/n
        upper = (2+b)*b*integral(q,b,one,(b+1)*(b+1),25)/(4*a)
        margins.append(((a+1)*M/2-upper-51*k0*b/200).a)
    print("left margin",min(margins),"/",D)
    if min(margins)<=0:
        raise ArithmeticError("left margin")


def shadow(s, r, cosine):
    """Area beyond the clipping plane, using minimum s and cosine."""
    if cosine.a<=-D:
        return PI*r
    c = Box(cosine.a)
    b = s*c/(2*(1-c*c).root())
    if b.a>=0 and (b*b).a>=r.b:
        return num(0)
    if b.b<0 and (b*b).b>=r.a:
        return PI*r
    if (r-b*b).a<=0:
        return PI*r
    z = (r-b*b).root()
    return r*(PI/2-atan(b/z))-b*z


def second(n=80,m=60):
    margins = []
    for i in range(n):
        a = q+num(i)/n
        b = q+num(i+1)/n
        l = (b-1)*(b-1)
        h = (a+1)*(a+1)
        lower = (h-l)*integral(q,a,l,h,16)/(4*b)
        e1 = exp((num(7)/4+lens(q,b-1)-lens(q,b))/5)
        j = num(0)
        for k in range(m):
            d = ((a-1)*(a-1)+4*a*k/m).root()
            cos = (1+d*d-b*b)/(2*d)
            s = b if cos.a<0 else a
            r = (9-a*a)/4
            g_upper = num(7)/4+lens(q,d)
            if d.a >= (b-1).b:
                g_upper = core["release"](q,b,d)
            j += shadow(s,r,cos)*3/(4*PI)*exp(g_upper/5)
        upper = (b+1)*M/2-(a-1)*e1/2-lower+b*j/(5*m)
        margins.append(-upper.b)
    print("right margin",min(margins),"/",D)
    if min(margins)<=0:
        raise ArithmeticError("right margin")


if __name__ == "__main__":
    first()
    second()
