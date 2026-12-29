"""Fixed-point enclosures for the equal-core two-site calculations. Python 3.10+."""
from math import isqrt

D = 10**22


class Box:
    """Closed interval with endpoints in units 1/D."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a, self.b = a, a if b is None else b
        if self.a > self.b:
            raise ArithmeticError("empty enclosure")

    def __add__(self, x):
        x = num(x)
        return Box(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.b, -self.a)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if type(x) is int and x >= 0:
            return Box(self.a*x, self.b*x)
        x = num(x)
        v = self.a*x.a, self.a*x.b, self.b*x.a, self.b*x.b
        return Box(min(v)//D, -(-max(v)//D))

    __rmul__ = __mul__

    def __truediv__(self, x):
        if type(x) is int and x > 0:
            return Box(self.a//x, -(-self.b//x))
        x = num(x)
        if x.a <= 0:
            raise ArithmeticError("positive denominator required")
        return self * Box(D*D//x.b, -(-D*D//x.a))

    def root(self):
        if self.b < 0:
            raise ArithmeticError("negative radicand")
        return Box(isqrt(max(0, self.a)*D), isqrt(self.b*D)+1)


def num(x):
    if type(x) is int:
        return Box(x*D)
    if not isinstance(x, Box):
        raise TypeError("only integers and boxes")
    return x


def atan(x):
    # Odd, half-angle formula, then alternating series on [-1/8,1/8].
    if x.a < 0:
        if x.b <= 0:
            return -atan(-x)
        return Box(-atan(Box(-x.a)).b, atan(Box(x.b)).b)
    k = 1
    while x.b > D//8:
        x = x/(1+(1+x*x).root())
        k *= 2
    q = -(x*x)
    s = x
    for n in range(3, 26, 2):
        x = x*q
        s += x/n
    return (s + Box(-1, 1))*k


PI = 16*atan(num(1)/5)-4*atan(num(1)/239)


def exp(x):
    k = 0
    while max(-x.a, x.b) > D//8:
        x = x/2
        k += 1
    s = num(1)
    for n in range(16, 0, -1):
        s = 1+x*s/n
    s += Box(-1, 1)
    for _ in range(k):
        s = s*s
    return s


def lens(q, d):
    h = q+1-d
    h = Box(max(0, h.a), max(0, h.b))
    return (2*q+2+d)*h*h/(2*q*q*q)


def release(q, s, d):
    """Three-ball volume saving at thin point intervals."""
    one = num(1)
    if (1+s-d).a <= 0:
        # Collinear endpoint. Bound any interval slack by the outer lens
        # difference via the side derivative bound.
        eps = max(0, (1+s-d).b)
        return lens(q, one) + Box(0, eps)*num(2)*(1+q)*(1+q)/(q*q*q)
    if (1+d-s).a <= 0:
        eps = max(0, (1+d-s).b)
        return lens(q, one)+lens(q, s-1)-lens(q, s)+Box(-eps, 0)*num(2)*(1+q)*(1+q)/(q*q*q)
    area8 = 2*((1+s+d)*(1+s-d)*(1+d-s)*(s+d-1)).root()
    r = (1+q)/2
    r3 = r*r*r

    def face(x, y, z):
        h = x/2
        b = x*(y*y+z*z-x*x)/area8
        c = r3-3*r*r*h/2+h*h*h/2
        t2 = r*r-h*h-b*b
        if (r-h).b <= 0:
            return num(0)
        if t2.b <= 0:
            if b.b < 0:
                return num(0)
            if b.a > 0:
                return 2*PI*c
            return Box(0, (2*PI*c).b)
        t = t2.root()
        if b.a > 0:
            ang = PI-atan(t/b)
        elif b.b < 0:
            ang = atan(t/(-b))
        else:
            ang = PI/2+atan(b/t)
        return 2*ang*c+2*r3*atan(t*b*(r-h)/(b*b*r+h*t*t))-h*b*t

    g = face(s, d, one)+face(d, one, s)+face(one, s, d)
    return 4*g/(PI*q*q*q)-lens(q, s)


def integral(q, s, a, b, n):
    """Average exp(g/5) over a <= d squared <= b."""
    h = (b-a)/n
    def term(y):
        d = y.root()
        return exp(release(q, s, d)/5)
    lo = sum(term(a+h*(2*i+1)/2).a for i in range(n))
    hi = sum(term(a+h*i).b for i in range(1, n))
    hi += (term(a).b+term(b).b+1)//2
    return Box(lo, hi)/n


def sharp(q, n):
    top = (1+q)*(1+q) if q.b < D else num(4)
    y = (top-1)*integral(q, num(1), num(1), top, n)/2
    y += (4-top)*exp(lens(q, num(1))/5)/2
    b = 19*exp(lens(q, num(217)/200)/5)
    return b-16-2*y, b/(16+2*y)


def check(msg, x, lower, upper, den):
    print(msg, "[", x.a, ",", x.b, "] /", D)
    if not (lower*D < x.a*den <= x.b*den < upper*D):
        raise ArithmeticError(msg)


def main():
    for t, low, high in [(2049344629, -1, 0), (2049344725, 0, 1)]:
        check("threshold test", sharp(num(t)/10**10, 2800)[0], low, high, 1)
    check("odds infimum", sharp(num(2), 7500)[1], 12901331567, 12901331570, 10**10)
    q = s = num(2)
    f = (1-(4+num(1490775)/10**6)*5/28)/2
    c = 1+8*f
    u = exp(num(173)/20)
    m = exp(num(7)/20)
    b = f*integral(q, s, num(1), c, 1500)
    a = (1-f)*integral(q, s, c, num(9), 8000)
    j = 1+(u-1)*f
    v = a+u*b
    check("enabled", 5*(4+v)/((4+j)*(4+m)), 16173251, 16173252, 10**7)
    check("disabled", (4+a+b)/(4+m), 10133332, 10133334, 10**7)
    check("pool threshold", (j-1)/(5*(v/m-1)), 1565467355, 1565467365, 10**10)
    for t, low, high in [(14433521, -1, 0), (14433522, 0, 1)]:
        s = num(t)/10**7
        a = (2+s)/4
        v = a*integral(q, s, num(1), (s+1)*(s+1), 7000)
        check("spacing test", 5*(4+v)/((4+a)*(4+m))-1, low, high, 1)


if __name__ == "__main__":
    main()
