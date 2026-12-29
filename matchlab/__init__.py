"""Exact matching statistics on simple graphs and labelled cycles."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from numbers import Rational, Integral
from operator import index
from typing import Iterable

__version__ = "0.1.0"


@dataclass(frozen=True)
class Statistics:
    coefficients: tuple[Fraction, ...]
    partition: Fraction
    mean: Fraction
    marginal: Fraction


def _weight(value):
    if isinstance(value, bool) or not isinstance(value, Rational):
        raise TypeError("use positive int or Fraction weights")
    # Fraction(value) can retain fixed-width scalars, even inside a Fraction.
    n, d = value.numerator, value.denominator
    if any(isinstance(x, bool) or not isinstance(x, Integral) for x in (n, d)):
        raise TypeError("integral components required")
    n, d = index(n), index(d)
    if d <= 0 or n <= 0:
        raise ValueError("positive numerator and denominator required")
    return Fraction(n, d)


def _edge(pair):
    i, j = pair
    if i == j:
        raise ValueError("self-loop")
    return frozenset((i,j))


def _stats(coeff, marked):
    z = sum(coeff)
    return Statistics(tuple(coeff), z, sum(k*x for k,x in enumerate(coeff))/z, marked/z)


def matching(edges: Iterable[tuple], target: tuple) -> Statistics:
    """Accept (u, v, activity) triples and a target (u, v), in either order.

    Vertices must be hashable. Isolated vertices may be omitted.
    """
    vertices, weights = {}, {}
    for u, v, w in edges:
        pair = _edge((u,v))
        if pair in weights:
            raise ValueError("duplicate undirected edge")
        for i in pair:
            vertices.setdefault(i,len(vertices))
        weights[pair] = _weight(w)
    key = _edge(target)
    if key not in weights:
        raise ValueError("target absent")
    adj = defaultdict(list)
    for (u,v),w in weights.items():
        i,j = 1<<vertices[u],1<<vertices[v]
        adj[i].append((j,w))
        adj[j].append((i,w))

    @cache
    def poly(mask):
        if not mask:
            return (Fraction(1),)
        root = mask & -mask
        rest = mask ^ root
        total = list(poly(rest))
        for j,w in adj[root]:
            if j & rest:
                for k,x in enumerate(poly(rest ^ j),1):
                    if len(total)==k:
                        total.append(Fraction(0))
                    total[k] += w*x
        return tuple(total)

    full = (1<<len(vertices))-1
    remove = sum(1<<vertices[v] for v in key)
    try:
        return _stats(poly(full),weights[key]*sum(poly(full ^ remove)))
    finally:
        poly.cache_clear()


def _multiply(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def cycle(weights: Iterable[Rational]) -> tuple[Fraction, tuple[Fraction,...]]:
    """Return partition and all marginals in cyclic edge order."""
    w = tuple(map(_weight,weights))
    if len(w)<3:
        raise ValueError("simple cycle needs at least three edges")
    identity = (1,0,0,1)
    prefix = [identity]
    for x in w:
        prefix.append(_multiply(prefix[-1],(1,x,1,0)))
    z = prefix[-1][0]+prefix[-1][3]
    suffix = identity
    result = []
    for i in reversed(range(len(w))):
        result.append(w[i]*_multiply(suffix,prefix[i])[2]/z)
        suffix = _multiply((1,w[i],1,0),suffix)
    return z,tuple(reversed(result))


def cycle_tv(first, second):
    """Return labelled site distances, maximum and mean for two cyclic lists."""
    _,a = cycle(first)
    _,b = cycle(second)
    if len(a)!=len(b):
        raise ValueError("incompatible lengths")
    d = [x-y for x,y in zip(a,b)]
    profile = tuple(max(abs(x),abs(d[i-1]),abs(x+d[i-1])) for i,x in enumerate(d))
    return profile,max(profile),sum(profile)/len(d)
