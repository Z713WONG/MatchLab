"""Rational capture coefficient and integer slice bounds. Python 3.10+."""
from fractions import Fraction as Q
from math import factorial, isqrt


def capture():
    # Weight proportional to d times the width in s squared.
    z = [Q(82, 80), Q(-27, 80), 0, Q(1, 80)]
    d = Q(217, 200)

    def mass(p):
        return sum(a*(d**(i+1)-1)/(i+1) for i, a in enumerate(p))

    p = [0, 1-Q(2269375, 10**7), 2, Q(-5, 2)]
    den = mass(p)
    a = b = 0
    for i in range(19):
        a += mass(p)/den/factorial(i)
        b += Q(7, 20)**i/factorial(i)
        r = [0]*(len(p)+3)
        for j, x in enumerate(p):
            for k, y in enumerate(z):
                r[j+k] += x*y
        p = r
    err = 2*Q(7, 10)**19/factorial(19)
    if not (Q("1.50267494808")**3 < (5*a/(4+b+err))**2
            and (5*(a+err)/(4+b))**2 < Q("1.50267494810")**3):
        raise ArithmeticError("capture")


def strings(q, n=400):
    # Positive quadrant, n grid steps per bead diameter, heights on a finer grid.
    if n % 2:
        raise ValueError("even n required")
    r = n*(q+1)//2
    scale = 10**5
    unit = n*scale
    lo = hi = 0

    def length(h, t, k):
        def overlap(a, b, delta):
            return max(0, min(2*a, 2*b, a+b-delta))
        pair = overlap(h, k, 2*unit)
        triple = max(0, min(h, unit+t, 2*unit+k)-max(-h, unit-t, 2*unit-k))
        return pair + overlap(h, t, unit) + overlap(t, k, unit) - triple

    def height(a, b):
        return isqrt(max(0, r*r-a*a-b*b)*scale**2)

    def dist(i):
        return min(i % n, (-i) % n)
    bounds = [sorted((dist(i), dist(i+1))) for i in range(r)]
    for x, (xl, xh) in enumerate(bounds):
        for y, (yl, yh) in enumerate(bounds[:x+1]):
            copies = 4 if x == y else 8
            lo += copies*length(height(xh, y+1), height(x+1, y+1), height(x+1, yh))
            hi += copies*length(height(xl, y)+1, height(x, y)+1, height(x, yl)+1)
    den = unit*n*n*q**3
    return Q(6*lo, den)/Q("3.14160"), Q(6*hi, den)/Q("3.14159")


if __name__ == "__main__":
    capture()
    print("capture interval verified")
    for q, a, b in [(2, "4.1", "4.24"), (4, "3.29", "3.39")]:
        l, h = strings(q)
        print(q, l, h)
        if not Q(a) < l <= h < Q(b):
            raise ArithmeticError("string bound")
