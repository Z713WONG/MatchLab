"""Rational certificate and edge generator for the three periodic cells.

Uses the center construction and moment recursion of the accompanying note.
Each edge (v, u, offset, coefficient) runs from v at 0 to u at offset.
The first edge is driven.  Assertions must be enabled.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


class Poly(tuple):
    """Four commuting square-zero variables, coefficients ordered by subset."""
    def __new__(cls, terms=0):
        if isinstance(terms, (F, int)):
            terms = [terms] + [0]*15
        return tuple.__new__(cls, map(F, terms))

    def __add__(self, other):
        return Poly(a + b for a, b in zip(self, Poly(other)))
    __radd__ = __add__

    def __neg__(self):
        return Poly(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        acc = [0]*16
        for i, a in enumerate(self):
            if a:
                for j, b in enumerate(Poly(other)):
                    if b and not (i & j):
                        acc[i | j] += a*b
        return Poly(acc)
    __rmul__ = __mul__

    def logpart(self):
        r = 1 - self*(1/self[0])
        return -r*(1+r*(F(1, 2)+r*(F(1, 3)+r*F(1, 4))))

    def project(self):
        # Replace L by (1+state)/2 and R by 1/2, after all multiplications.
        v = [0]*16
        for i, a in enumerate(self):
            a /= 2**(i >> 2).bit_count()
            v[i & 3] += a
            if i & 4:
                v[i & 7] += a
        return Poly(v)

    def derivative(self, index, xyz):
        return sum(a*prod(x for j, x in enumerate(xyz)
                          if j != index and i & (1 << j))
                   for i, a in enumerate(self) if i & (1 << index))


A, B, L, R = [Poly(int(i == j) for i in range(16)) for j in (1, 2, 4, 8)]


def solve(columns, target):
    n = len(target)
    assert len(columns) == n and all(len(c) == n for c in columns)
    rows = [list(values) for values in zip(*columns, target)]
    for i in range(n):
        pivot = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [a-rows[k][i]*b for a, b in zip(rows[k], rows[i])]
    result = [r[-1] for r in rows]
    assert all(sum(a*b for a, b in zip(row, result)) == t
               for row, t in zip(zip(*columns), target))
    return result


def centers(p, variables, small):
    count = len(variables) - int(3 in variables)
    signs = list(product((-1, 1), repeat=count))
    widths = (160, 400, 400) if small else (384, 1536, 400)
    log = p.logpart()
    u = [dict() for _ in signs]
    for j, key in enumerate(variables):
        m = len(u) >> j
        subsets = [
            [a for i, a in enumerate(variables[:j]) if mask & (1 << i)]
            for mask in range(1 << j)]
        rhs = [log[(1 << key)+sum(1 << a for a in sub)] *
               F((-1)**len(sub), m*factorial(len(sub))) for sub in subsets]
        matrix = [[prod((v[a] for a in sub), start=F(1)) for sub in subsets]
                  for v in u[::m]]
        shifts = solve(matrix, rhs)
        for k, v in enumerate(u):
            v[key] = shifts[k//m] + (F(signs[k][j], widths[key]) if key < 3 else 0)
    stars = [1+sum((A, B, L, R)[i]*a for i, a in v.items()) for v in u]
    assert prod(stars) == p*(1/p[0]) and p.project() == Poly(1)
    # Omit one factor to reserve its center.
    without = [p[0]*prod(stars[:k]+stars[k+1:]) for k in range(len(u))]
    return signs, u, without


def generate(vertices, exponent=None):
    """Return exact strip edges for 50, 106 or 126 vertices. Use 0 for the limit.

    For other positive exponents >=128 this returns only on passing every
    inequality. Numerators and denominators grow with the requested exponent.
    """
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificate")
    if type(vertices) is not int or vertices not in (50, 106, 126):
        raise ValueError("Expected 50, 106, or 126 vertices")
    small = vertices == 50
    if exponent is None:
        exponent = 156 if small else 128
    if type(exponent) is not int or (exponent != 0 and exponent < 128):
        raise ValueError("Use 0 or an integer at least 128")
    b = F(1, 2**exponent) if exponent else F(0)
    if small:
        c, lam, U, V = (F(1, 2**j) for j in (12, 24, 6, 6))
        h, a, k = c, F(1, 160), F(1, 400)
        t = lam/4
        delta = (2*U*t/(1-t)**2+2*V*b/(1-b)**2)/(4*k*(1+5*a/4))
        assert 0 < delta < F(1, 10**6)
        slow = (A-F(1, 2))*(c+lam*(2*L-1))
    else:
        c, lam, U, V, h, D = (F(1, 2**j) for j in (20, 25, 22, 12, 14, 43))
        t = (lam/2)**2
        penalty = (U*(3+t)+D*lam*(9-5*t)/4)/(1-t)**2+2*V*b/(1-b)**2
        slow = (A-B)*(c+lam*(2*L-1))
    fast = h*(A-F(1, 2))-b*(2*L-1)
    groups = {
        's': (0 if small else -1, {0: ('X', 0), 2: ('Ls', 0), 3: ('Rs', 0)}),
        'f': (0, {0: ('X', 0), 2: ('Lf', 0), 3: ('Rf', 0)}),
        'a': (0, {0: ('X', 0), 1: ('X', -1)})}
    if not small:
        groups['s'][1][1] = ('X', -3)
        groups['m'] = (1, {0: ('X', -1), 1: ('X', 4), 2: ('Ls', 2)})
    if vertices == 126:
        groups['a'] = (2, {0: ('X', 1), 1: ('X', 2), 2: ('Ls', 2)})
    base = Counter({v: 1 for v in ('X', 'Y', 'Ls', 'Rs', 'Lf', 'Rf')})
    for _, src in groups.values():
        for v, _ in src.values():
            base[v] += 2**(len(src)-int(3 in src))
    edges = [('X', 'Y', 0, F(base['X']*(1 if small else 4)))]
    carrier = F(3, 2)+F(1, 2*base['X'])
    cross = F(0)
    if not small:
        carrier += (penalty+16*U)/2
    for tag, (origin, src) in groups.items():
        keys = sorted(src)
        if tag in 'sf':
            expr = slow if tag == 's' else fast
            p = 1+(2*R-1)*expr
            state = (p*(1-2*R)).project()
            target = (-V/h if tag == 'f' else -U/(c if small else 2*c))*state
            left, right = 'L'+tag, 'R'+tag
            edges.append((right, left, 2 if tag == 's' else 1, F(base[right]*base[left])))
            port = F(1, 2)+F(1, 4*base[right])+F(1, 4*base[left])
        else:
            p, port = Poly(1), 0
            if small:
                target = 2*delta*k*(B+2*a*A*B)
            elif tag == 'm':
                target = -D/(2*c)*(A-B)*L+2*U*B
            else:
                target = -(penalty+20*U)/2*B
        sig, us, omit = centers(p, keys, small)
        betas = [{j: F(1, 5) for j in keys} for _ in us]

        def labels(i, beta):
            d, g = omit[i], -sig[i][0]
            yield d*(1-sum(beta.values())), 0, g, F(1, 2)
            for j, (v, _) in src.items():
                x, t0, be = (A, B, L, R)[j], F(1, base[v]), beta[j]
                signs = (1, -1, 1, -1) if j < 2 else (g, g, -g, -g)
                direct = (us[i][j]+be*t0)*x*d
                cap = be*(1-t0*x)*d
                link = t0*x*(p-be*d)
                for z, sign, wt in zip((direct, cap, link, p-cap-link),
                                       signs, (1, 1, 1, F(1, 2))):
                    yield z, int(j == 1), sign, wt

        def rows(bs):
            out = [port*p*(1-2*R), Poly()]
            for i, beta in enumerate(bs):
                for z, owner, sign, weight in labels(i, beta):
                    out[owner] += z*(sign*weight)
            return [z.project() for z in out]

        if small:
            if tag == 'a':
                for (i, j), beta in zip(sig, betas):
                    if i == -1:
                        beta[0] += j*delta
            else:
                def adjust(v, t):
                    return [{**be, 2: F(1, 5)+j*(v+i*t)}
                            for be, (i, j) in zip(betas, sig)]
                initial = rows(betas)[0]
                shifts = [rows(adjust(v, w))[0]-initial for v, w in ((1, 0), (0, 1))]
                betas = adjust(*solve([z[4:6] for z in shifts], (target-initial)[4:6]))
        else:
            masks = [m for m in range(8) if not m & ~sum(1 << j for j in keys)]
            for key, owner in ((1, 1), (2, 0)):
                if key not in src:
                    continue
                err = (target if owner == 0 else Poly())-rows(betas)[owner]
                rhs = [F(0) if m in (0, 1 << owner) else err[m] for m in masks]
                matrix = [[d.project()[m]*(-F(1, 2) if owner else -s[0]) for m in masks]
                          for d, s in zip(omit, sig)]
                for be, diff in zip(betas, solve(matrix, rhs)):
                    be[key] += diff
            if vertices == 106 and tag == 'a':
                for be, s in zip(betas, sig):
                    be[1] += s[0]*192*target[2]
        x, y = rows(betas)
        if vertices == 106 and tag == 'a':
            y -= target[2]*A
        else:
            x -= target
        assert x == x[0]+x[1]*A and y == y[0]+y[2]*B
        carrier += x[1]+y[2]
        influence = 2*c if small else (2*h if tag == 'f' else 4*c)
        cross += port*influence
        bound = c if small else influence
        for i, beta in enumerate(betas):
            name = tag+str(i)
            assert min(beta.values()) > 0 and sum(beta.values()) < 1
            norm = 1/(1-sum(beta.values()))
            for j, (v, offset) in src.items():
                leaf = name+'-'+str(j)
                edges.extend([(name, v, offset-origin, norm*(base[v]*us[i][j]+beta[j])),
                              (leaf, v, offset-origin, F(1)),
                              (name, leaf, 0, norm*beta[j])])
            for poly, owner, sign, wt in labels(i, beta):
                p0 = poly.project()
                diffs = [[p0.derivative(j, point) for point in
                          product((0, 1), (0, 1), (-bound, bound))] for j in range(3)]
                error = max(map(abs, diffs[1-owner])) + influence*max(map(abs, diffs[2]))
                assert min(sign*x for x in diffs[owner]) > error
                cross += wt*error
    assert cross < F(1, 4)
    assert (3 < carrier < 4) if small else carrier > 1
    validate(vertices, edges)
    return edges


def validate(vertices, edges):
    """Check simple incidence, coefficient range, degree, cut and offset counts."""
    degree = Counter(v for u, w, _, _ in edges for v in (u, w))
    expected = {50: (99, 33, 2, 11), 106: (231, 89, 3, 187), 126: (279, 105, 3, 195)}
    assert len(degree) == vertices
    assert all(u != v and (z > 0 if vertices == 50 else F(1, 10) < z < 240)
               for u, v, d, z in edges)
    assert len({min((u, v, d), (v, u, -d)) for u, v, d, _ in edges}) == len(edges)
    offsets = [abs(d) for _, _, d, _ in edges]
    assert (len(edges), max(degree.values()), max(offsets), sum(offsets)) == expected[vertices]


if __name__ == "__main__":
    for size, powers in [(50, (0, 156)), (106, (0, 128, 260)), (126, (0, 128))]:
        for power in powers:
            cell = generate(size, power)
            print(size, power, len(cell))
            try:
                validate(size, [(cell[0][0], cell[0][1], 1, cell[0][3]), *cell[1:]])
            except AssertionError:
                pass
            else:
                raise AssertionError("A changed offset escaped detection")
