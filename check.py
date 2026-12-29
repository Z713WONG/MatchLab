"""Offline exact regression tests and small examples."""
import sys
from pathlib import Path
import unittest
from fractions import Fraction as Q
from itertools import combinations

sys.path.insert(0,str(Path(__file__).resolve().parent))
from matchlab import matching,cycle,cycle_tv,Statistics


def enumeration(edges, target):
    values = [Q(0)]
    marked = Q(0)
    def visit(i,used,weight,k,hit):
        nonlocal marked
        if i==len(edges):
            if k==len(values):
                values.append(Q(0))
            values[k]+=weight
            if hit:
                marked+=weight
            return
        visit(i+1,used,weight,k,hit)
        a,b,w = edges[i]
        if a not in used and b not in used:
            visit(i+1,used|{a,b},weight*w,k+1,hit or {a,b}==set(target))
    visit(0,set(),Q(1),0,False)
    z = sum(values)
    return Statistics(tuple(values),z,sum(i*x for i,x in enumerate(values))/z,marked/z)


def ring(w):
    return [(i,(i+1)%len(w),x) for i,x in enumerate(w)]


x = [2+int(i) for i in "01101001010101101010"]
y = [5-i for i in x]
base = [1]*20
coef = (1,50,1063,12520,89189,393670,1059157,1638140,1284046,383460,15552)


class Checks(unittest.TestCase):
    def verify_weights(self, make):
        w = 2**32
        q = Q(w, 1+w)
        for x in (make(w), Q(make(w), make(1))):
            self.assertEqual(matching([(0,1,x),(2,3,x)],(1,0)),
                             Statistics((1,2*w,w*w),(1+w)**2,2*q,q))
        for native in ([w,3,w,7], [2**62,2**62,5,9],
                       [Q(w,2**34+1),Q(7,2**34+3),Q(w,5),Q(13,17)]):
            values = [Q(make(z.numerator),make(z.denominator))
                      if isinstance(z,Q) else make(z) for z in native]
            expected = [enumeration(ring(native),(i,(i+1)%4)) for i in range(4)]
            m = tuple(e.marginal for e in expected)
            self.assertEqual(cycle(values),(expected[0].partition,m))
            self.assertEqual(matching(ring(values),(0,1)),expected[0])
            rotated = values[1:]+values[:1]
            self.assertEqual(cycle(rotated)[1],m[1:]+m[:1])
            delta = [x-y for x,y in zip(m,m[1:]+m[:1])]
            tv = tuple((abs(d)+abs(delta[i-1])+abs(d+delta[i-1]))/2
                       for i,d in enumerate(delta))
            self.assertEqual(cycle_tv(values,rotated),(tv,max(tv),sum(tv)/4))

    def test_native(self):
        self.verify_weights(int)

    def test_fixed_width(self):
        try:
            import numpy as np
        except ImportError:
            self.skipTest("optional NumPy")
        for make in (np.int64, np.uint64):
            with self.subTest(make=make), np.errstate(over="raise"):
                self.verify_weights(make)

    def test_components(self):
        class Bad(Q):
            denominator = property(lambda self: bad)
        for bad in (False,True,-1,0,1.0):
            for x in (Bad(1),True,False,1.5,"2",0,-1):
                with self.assertRaises((TypeError, ValueError)):
                    cycle_tv([1,1,x],[1,1,1])
                with self.assertRaises((TypeError, ValueError)):
                    matching([(1,2,x)],(1,2))

    def test_all_supports(self):
        pairs = list(combinations(range(4),2))
        for mask in range(1,64):
            edges = [(a,b,Q(i+1,3)) for i,(a,b) in enumerate(pairs) if mask>>i&1]
            for a,b,_ in edges:
                self.assertEqual(matching(iter(edges),(b,a)),enumeration(edges,(a,b)))

    def test_cycles(self):
        for w in ([2,3,7],[Q(i+1,5) for i in range(7)],x,y,base):
            z,m = cycle(w)
            for i,p in enumerate(m):
                v = matching(ring(w),(i,(i+1)%len(w)))
                self.assertEqual((v.partition,v.marginal,v.mean),(z,p,sum(m)))
            self.assertEqual(matching(ring(w),(0,1)),enumeration(ring(w),(0,1)))

    def test_twenty(self):
        a,b,c = [matching(ring(w),(10,11)) for w in (base,x,y)]
        self.assertEqual((b.coefficients,c.coefficients),(coef,coef))
        self.assertEqual((a.partition,b.partition),(15127,4876848))
        self.assertEqual((a.mean,b.mean),(Q(83620,15127),Q(34065792,4876848)))
        self.assertTrue(b.marginal<a.marginal<c.marginal)
        self.assertEqual(c.marginal-b.marginal,Q(934,3763))
        self.assertEqual(min(sum(x[i]!=y[(s+d*i)%20] for i in range(20))
                             for s in range(20) for d in (-1,1)),4)

    def test_interface(self):
        w = [Q(1,2),1]*12
        profile,m,d = cycle_tv(w,w[::-1])
        self.assertEqual(m,d)
        self.assertEqual(profile[0],abs(cycle(w)[1][0]-cycle(w)[1][1]))
        self.assertEqual(cycle_tv(w,w)[2],0)

    def test_six(self):
        edges = [(0,3),(0,4),(0,5),(1,2),(1,3)]
        for ws,p in (([2,5,2,2,5],Q(2,7)),([5,2,2,5,2],Q(5,7))):
            v = matching([(*e,w) for e,w in zip(edges,ws)],(1,2))
            self.assertEqual((v.coefficients,v.marginal),((1,16,53),p))

    def test_path(self):
        for ws,p,m in [((1,1,1),Q(1,5),1),((2,2,2),Q(2,11),Q(14,11)),
                       ((2,1,2),Q(1,10),Q(13,10)),((4,100,4),Q(4,5),Q(28,25))]:
            v = matching([(i,i+1,w) for i,w in enumerate(ws)],(1,2))
            self.assertEqual((v.marginal,v.mean),(p,m))

    def test_invalid(self):
        for es in [[(1,1,3)],[(1,2,1),(2,1,2)],[(1,2,0)],[(1,2,-1)],[(2,3,1)]]:
            with self.assertRaises(ValueError):
                matching(es,(1,2))
        with self.assertRaises(TypeError):
            cycle([1,1,0.1])
        with self.assertRaises(ValueError):
            cycle([1,1])
        with self.assertRaises(ValueError):
            cycle_tv(x,y[:-1])


if __name__=="__main__":
    if sys.argv[1:]==["examples"]:
        for name,w in zip(("baseline","first","second"),(base,x,y)):
            print(name,matching(ring(w),(10,11)))
        print("maximum and mean site TV",*cycle_tv(x,y)[1:])
        print("gap",cycle(y)[1][10]-cycle(x)[1][10])
        print("path",matching([("a","b",1),("b","c",1),("c","d",1)],("b","c")))
    else:
        unittest.main()
