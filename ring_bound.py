"""Closed-box upper certificate for the two-level even-cycle comparison.

Run with NumPy. All interval endpoints use units of 10^-8.
"""
from math import isqrt
import numpy as np

S = 100_000_000
CEILING = 81*S//100


def upper(a,b,c,d,m):
    """Window with m edges per arm. c,d are bounds on low/high."""
    n = 2*m
    idx = np.arange(4**n, dtype=np.int64)
    def arm(bit, order):
        l,h = S, S+b
        for pos in order:
            high = (idx >> (2*pos+bit)) & 1
            x = np.where(high,a,a*c//S)
            y = np.where(high,b,-(-b*d//S))
            l,h = S+x*S//h, S-((-y*S)//l)
        return l-S,h-S
    def site(bit):
        x,X = arm(bit, range(m))
        y,Y = arm(bit, reversed(range(m,n)))
        return [(x*S//(S+x+Y), -((-X*S)//(S+X+y))),
                (y*S//(S+y+X), -((-Y*S)//(S+Y+x))),
                (S*S//(S+X+Y), -((-S*S)//(S+x+y)))]
    tv = np.zeros_like(idx)
    for (x,X),(y,Y) in zip(site(0),site(1)):
        tv = np.maximum(tv, np.maximum(X-y,Y-x))
    phi = np.zeros_like(idx)
    for _ in range(64):
        # Shift away the least significant letter and append any letter.
        nxt = tv + phi.reshape(4,-1).max(axis=0)[idx//4]
        bound = int((nxt-phi).max())
        if bound < CEILING:
            return bound
        phi = (phi+nxt)//2
        phi -= phi.max()
    return S


def certify():
    stack = [(21*S//10,4*S,S//100,S)]
    bounds = []
    while stack:
        a,b,c,d = stack.pop()
        for m in range(1,5):
            if m == 4 and (b-a>3*S//100 or 20*d>21*c):
                break
            u = upper(a,b,c,d,m)
            if u < CEILING:
                bounds.append(u)
                break
        if u < CEILING:
            continue
        if b*b*c > a*a*d:
            t = (a+b)//2
            if not a<t<b:
                raise ArithmeticError("unresolved height")
            stack.extend([(a,t,c,d),(t,b,c,d)])
        else:
            t = isqrt(c*d)
            if not c<t<d:
                raise ArithmeticError("unresolved ratio")
            stack.extend([(a,b,c,t),(a,b,t,d)])
    return len(bounds),max(bounds),S


if __name__ == "__main__":
    print(certify())
