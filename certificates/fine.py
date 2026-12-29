"""One-sided slice sum for the strict 2.53 percent comparison in Note 7."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import runpy
import numpy as np


def upper():
    n, scale = 24000, 1000
    radius, unit = 3*n//2, n*scale
    # Each row is a strip of grid squares. All squared heights < 2**51.
    def distance(x):
        return np.minimum(x % n, (-x) % n)

    def height(x, y):
        square = np.maximum(0, radius**2-x*x-y*y)*scale**2
        h = np.sqrt(square).astype(np.int64)+1
        assert (h > 0).all() and (h <= 2*unit).all() and (h*h > square).all()
        return h

    def pair(a, b, gap):
        return np.maximum(0, np.minimum(np.minimum(2*a, 2*b), a+b-gap))

    total = 0
    assert radius % 32 == 0 and 32*radius*24*unit < 2**63
    for i in range(0, radius, 32):
        x = np.arange(i, i+32, dtype=np.int64)[:, None]
        y = np.arange(i+32, dtype=np.int64)[None, :]
        a = height(np.minimum(distance(x),distance(x+1)), y)
        b = height(x, np.minimum(distance(y),distance(y+1)))
        c = height(x,y)
        left = np.maximum(np.maximum(-a,unit-c),2*unit-b)
        right = np.minimum(np.minimum(a,unit+c),2*unit+b)
        saving = pair(a,b,2*unit)+pair(a,c,unit)+pair(b,c,unit)-np.maximum(0,right-left)
        total += int(np.sum(np.where(x>y,2*saving,np.where(x==y,saving,0))))
    assert total == 60870804008247744
    # Machin's identity with successive alternating partial sums.
    atan = runpy.run_path(str(Path(__file__).with_name("bounds.py")))["arctan_reciprocal"]
    pi_lower = 16*atan(5)[0]-4*atan(239)[1]
    return 3*Q(total, n*n*unit)/pi_lower


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    runpy.run_path(str(here/"length_check.py"))["capture"]()
    exp_bounds = runpy.run_path(str(here/"bounds.py"))["exp_bounds"]
    g = upper()
    assert g < Q("4.204813085022")
    assert 100*(Q("1.50267494808")*exp_bounds(-g/11)[0]-1) > Q("2.53059")
    t = -Q("4.204813085022")/11
    assert 100*(Q("1.50267494808")*sum(t**i/factorial(i) for i in range(16))-1)>Q("2.53059")
    print("Upper slice sum and strict lower percentage verified")
