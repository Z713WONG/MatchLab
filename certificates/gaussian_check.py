"""Gaussian radial moment enclosures for two or three distinct pairs."""
import runpy
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path

core = runpy.run_path(str(Path(__file__).with_name("bridge_check.py")))
Box, num, D, PI, exp, lens, release = map(core.get, ("Box", "num", "D", "PI", "exp", "lens", "release"))
one = num(1)
v = num(125)/3
kap = (num(2)/PI).root()/(v*v.root())
u = exp(num(173)/20)
low = (num(59631)/16000).root()
top = num(417)/200


def power(a, n):
    p = one
    for _ in range(n):
        p = p*a
    return p


def absmax(x):
    return Box(max(abs(x.a), abs(x.b)))


def angular(q, s, a, b, n):
    """Mean total gain over an orientation sector, evaluated at fixed s."""
    step = (b-a)/n
    def term(y):
        return exp((release(q, s, y.root())+lens(q, s))/5)
    mid = sum(term(a+step*(2*i+1)/2).a for i in range(n))
    end = sum(term(a+step*i).b for i in range(1,n))
    end += (term(a).b+term(b).b+1)//2
    return Box(mid,end)/n


def row(q, s, stage, nd):
    # The transparent multiplier of a zero-width sector is needed at corners.
    dl = one if stage <= 2 else (s-1)*(s-1)
    dc = (1+s*s)-(s*s+num(1490775)/10**6)*5/7 if stage in (2,3) else dl
    du = (s+1)*(s+1)
    e = exp(lens(q,s)/5)
    b = angular(q,s,dl,dc,3) if stage in (2,3) else one
    d = angular(q,s,dc,du,nd)
    return [e,d,b,s*(dc-dl)/4,s*(du-dc)/4]


def bins(q, nd, counts):
    stops = [num(0),one,low,num(2),top,q+2]
    for k, n in enumerate(counts):
        start, stop = stops[k:k+2]
        a = start
        if k:
            left = row(q,a,k,nd)
        for i in range(1,n+1):
            b = start+(stop-start)*i/n
            vol = (b*b*b-a*a*a)/3
            if not k:
                yield a,b,vol,None
            else:
                right = row(q,b,k,nd)
                m = (a+b)/2
                dl = one if k <= 2 else (m-1)*(m-1)
                dc = 1+m*m-(m*m+num(1490775)/10**6)*5/7 if k in (2,3) else dl
                # Simpson integrates each cubic measure exactly.
                cap = (b-a)*(left[3]+right[3]+m*(dc-dl))/6
                dang = (b-a)*(left[4]+right[4]+m*((m+1)*(m+1)-dc))/6
                g = [Box(right[j].a,left[j].b) for j in range(3)]
                yield a,b,vol,(k,cap,dang,g)
                left = right
            a = b


def moments(rows, scale, degree, normalize=False):
    # Integrate s^(2k) exp(-scale*s^2) against signed bin masses.
    base = exp(-scale*4) if normalize else num(0)
    total = sum(m for a,b,m in rows)
    out = [num(0) for _ in range(degree+1)]
    for a,b,m in rows:
        f = Box(exp(-scale*b*b).a,exp(-scale*a*a).b)
        x = Box((a*a).a,(b*b).b)
        out[0] += m*(f-base)
        p = m*f
        for k in range(1, degree+1):
            p = p*x
            out[k] += p
    if normalize:
        out = [p/total for p in out]
        out[0] += base
    return out


def capacity(rows, pure):
    if pure:
        return one
    return sum(absmax(m) for a,b,m in rows)


def inverse(ix):
    a = [[one,one/2,num(0)],[one/2,one,one/3],[num(0),one/3,one]]
    m = [[a[i][j] for j in ix]+[num(int(i==j)) for j in ix] for i in ix]
    det = one
    for i in range(len(ix)):
        d = m[i][i]
        det *= d
        m[i] = [x/d for x in m[i]]
        for j in range(len(ix)):
            if j != i:
                m[j] = [x-m[j][i]*y for x,y in zip(m[j],m[i])]
    return one/(det*det.root()), [row[len(ix):] for row in m]


def odds(rows, n):
    @lru_cache(None)
    def block(ix, types):
        coeff,Q = inverse(ix)
        size = len(ix)
        if not size:
            return one
        norm = one
        mm = []
        for i,k in enumerate(types):
            norm *= capacity(rows[k],k)
            mm.append(moments(rows[k],Q[i][i]/(2*v),1,k))
        def mon(sel):
            ans = one
            for i in range(size):
                ans *= mm[i][int(i in sel)]
            return ans
        ans = mon(())
        y = num(0)
        for i,j in combinations(range(size),2):
            a = Q[i][j]/v
            y += absmax(a)*(top if types[i] else 4)*(top if types[j] else 4)
            ans += a*a*mon((i,j))/6
        if size == 3:
            ans -= Q[0][1]*Q[1][2]*Q[0][2]*mon((0,1,2))/(9*v*v*v)
        err = (norm*power(y,4)*exp(y)/24).b
        return coeff*(ans+Box(-err,err))
    def sector(active):
        z = num(0)
        for bits in product(*[(1,) if i in active else (-1,0) for i in range(n)]):
            ix = tuple(i for i in range(n) if bits[i]>=0)
            z += block(ix,tuple(bits[i] for i in ix))
        return z
    return sector(range(n))*sector(())/(sector(range(n-1))*sector((n-1,)))


def run_bridge():
    q = num(2)
    m = exp(lens(q,one)/5)
    baths = [[[],[]],[[],[]]]
    for a,b,vol,data in bins(q,14,[50,350,150,150,600]):
        for j, rows in enumerate(baths):
            mass = num(0)
            if data:
                stage,cap,dang,g = data
                e,d,h = g if j else (one,one,one)
                # Pointwise bounds before signed subtraction. The dangling
                # fraction is monotone on each panel, including the two
                # halves of the capture window.
                def fraction(s):
                    if stage in (2,3):
                        return (1+(s*s+num(1490775)/10**6)*5/(14*s))/2
                    return (2+s)/4 if stage==1 else one
                l,r = fraction(a),fraction(b)
                fd = Box(min(l.a,r.a),max(l.b,r.b))
                mass = vol*(4*e+d*fd)/(4+(m if j else one))
                if stage in (2,3):
                    rows[1].append((a,b,cap*h))
            rows[0].append((a,b,kap*(mass-vol)))
    delta = power(num(3),1)*(num(6)/PI).root()*sum(y[2]-x[2] for x,y in zip(baths[0][0],baths[1][0]))/kap
    show("nonbridge moment change",delta)
    if delta.a <= 0:
        raise ArithmeticError("moment")
    for n in (2,3):
        x,y = [odds(rows,n) for rows in baths]
        show("Omega ratio "+str(n),y/x)
        lo,hi = [(-237564,-174595),(-143585,-33489)][n-2]
        if not exp(num(lo)/10**8).b < (y/x).a <= (y/x).b < exp(num(hi)/10**8).a:
            raise ArithmeticError("log box needs refinement")


def joint(data, rho):
    k = 1-rho*rho
    beta = rho/(v*k)
    p = one/(k*k.root())
    z = beta*36
    rem = power(z,16)*exp(z)/factorial(17)
    def moment(row):
        inf,rows = row
        a = moments(rows,one/(2*v),0)[0]
        b = moments(rows,one/(2*v*k),7)
        return inf,a,b,capacity(rows,False)
    vals = [moment(row) for row in data]
    def pair(i,j):
        fi,fa,fb,fc = vals[i]
        gi,ga,gb,gc = vals[j]
        ans = fi*gi+fi*ga+gi*fa
        err = (fc*gc*rem).b
        u = sum(x*y*power(beta,2*r)/factorial(2*r+1) for r,(x,y) in enumerate(zip(fb,gb)))
        return ans+p*(u+Box(-err,err))
    out = []
    for j in (0,2):
        b = pair(j,4)
        out.append((pair(j+1,4)/b,pair(j,5)/b,pair(j+1,5)/b))
    return out


def run_pool():
    q = num(4)
    m = exp(lens(q,one)/5)
    baths = [[[num(0),[]],[num(0),[]],[one,[]],[t,[]],[one,[]],[t,[]]] for t in (one,m)]
    for a,b,vol,data in bins(q,18,[50,300,100,100,440]):
        for j, rows in enumerate(baths):
            bare = bound = num(0)
            if data:
                stage,cap,dang,g = data
                closed = stage<=3
                e,d,h = g if j else (one,one,one)
                bare = vol*e
                bound = d*dang+u*h*cap
            for i,(inf,cells) in enumerate(rows):
                value = (bound if i%2 else bare) if data and (i>=4 or closed==(i<2)) else num(0)
                if data and closed and i>=4:
                    # Separate signs inside the rapidly varying capture cone.
                    cells.append((a,b,kap*value))
                    cells.append((a,b,-kap*inf*vol))
                else:
                    cells.append((a,b,kap*(value-inf*vol)))
    for M,rho in [(1,one/2),(2,3*one/4)]:
        a=[]; b=[]; c=[]
        for data in baths:
            (s,t,h),(u0,t0,h0) = joint(data,rho)
            w = num(M)/4
            r = num(M*(M-1))/16
            a.append((1+w*s,w*t+r*h))
            b.append((1+w*s,w*t0+r*h0*s/u0))
            c.append((1+w*u0,w*t0+r*h0))
        for idx,x in enumerate((a,b)):
            z = [num(0)]*3
            for i,j in product(range(2), repeat=2):
                z[i+j] += x[1][i]*c[0][j]-x[0][i]*c[1][j]
            if M==1 and idx:
                z[2]=num(0)
            for y in z:
                show("coefficient",y)
            targets = [[(648000,25000,340),(646000,19000,0)],
                       [(1350000,1080000,299000),(1340000,858000,233000)]]
            for value, target in zip(z,targets[M-1][idx]):
                if value.a*10**6 < target*D:
                    raise ArithmeticError("coefficient bound")


def show(msg,x):
    print(msg,x.a,x.b,"/",D,flush=True)


if __name__ == "__main__":
    run_bridge()
    run_pool()
