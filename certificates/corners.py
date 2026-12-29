"""Exact local certificates. Run with assertions enabled."""
from sympy.polys.rings import ring
from sympy import ZZ
from itertools import product, permutations
from collections import defaultdict,Counter

import hashlib
K,l,h=ring('l,h',ZZ)
R=1+l+h; delta=h-l; p=l*h
levels=(l,h); weights=(l*(1+h),h*(1+l))
def pair(x,y,w):
    d=(1+x)*(1+y)+w
    return [(1+y+s*m,d) for m in (w,1+x,y*(1+x)) for s in (1,-1)]
def site(x,i,k,y):
    # adjacent weights w,t with exterior odds x,y
    w,t=weights[i],weights[k]
    A=w*(1+y); B=t*(1+x); C=(1+x)*(1+y); d=A+B+C
    c=(h*(1+2*l),-l*(1+2*h))
    left=c[i]*w*(t-x*(1+y))
    right=c[k]*t*(y*(1+x)-w)
    return [(s*m*R**2+left-right,d*R**2) for m in (A,C) for s in (1,-1)]
def sub(a,b):
    (n,d),(m,e)=a,b
    return n*e-m*d,d*e
def eq(a,b):
    return a[0]*b[1]==b[0]*a[1]
pairs=[pair(*xs) for xs in product(levels,levels,weights)]
sites=[site(*xs) for xs in product(levels,range(2),range(2),levels)]
# Independent raw formulas by enumeration and two separate cuts
def raw(a,b,c,d=None):
    z=K.zero
    base=[K.zero for _ in range(3)]
    terms=(a,c,b) if d is None else (a,b,c,d)
    for mask in range(1<<len(terms)):
        if mask & (mask>>1): continue
        m=K.one
        for i,t in enumerate(terms):
            if mask>>i&1:m=m*t
        z+=m
        for i,test in enumerate((not mask&3,mask&2,mask&4) if d is None else (mask&2,mask&4,not mask&6)):
            if test:base[i]+=m
    if d is None:
        f,e,g=base
        return [(f+s*t,z) for t in (e,z-e-g,g) for s in (1,-1)]
    def cut(xn,xd,w,yn,yd):
        # w is one of the endpoints. use the downstream conditional tail series
        small=w==weights[0]
        i,j=(h,l) if small else (l,h)
        num=i*(1+2*j)*(yn*xd-xn*yd)*w*(1 if small else -1)
        den=((1+l)*(1+h)-l*h)*R*((xd+xn)*(yd+yn)+w*xd*yd)
        return num,den
    q=sub(cut(b,1+a,c,d,K.one),cut(a,K.one,b,c,1+d))
    return [sub((s*base[t],z),q) for t in (0,2) for s in (1,-1)]
def bits(i,n):return tuple(int(x) for x in format(i,'0%db'%n))
rp=[];rs=[]
for i in range(8):
    a,b,c=bits(i,3)
    rp.append(raw(levels[a],levels[b],weights[c]))
for i in range(16):
    a,b,c,d=bits(i,4)
    rs.append(raw(levels[a],weights[b],weights[c],levels[d]))
for rows,orig in [(pairs,rp),(sites,rs)]:
    for i,row in enumerate(rows):
        for k,f in enumerate(row):assert eq(f,orig[i][k])
J=(2*delta,R)
C=sub(pairs[2][4],pairs[5][4])
F=sub(pairs[0][2],pairs[7][2])
assert eq(C,(delta*(3+4*(h+l)+5*p),(1+h)*(1+l)*(1+2*l)*(1+2*h)))
assert eq(F,(2*delta*(R+1),(h*R+2*h+1)*(l*R+2*l+1)))
assert eq(sub(J,C),(delta*(8*p**2+7*p*R-2*p-R),R*(1+l)*(1+h)*(1+2*l)*(1+2*h)))
assert eq(sub(J,F),(2*delta*(p*(R+2)**2-1),R*(h*R+2*h+1)*(l*R+2*l+1)))
tops=[5,10,9,6]
def add(a,b):return sub(a,(-b[0],b[1]))
assert eq(add(sites[5][0],sites[10][1]),(delta,R))
assert eq(add(sites[9][2],sites[6][3]),(delta*(R*(1+2*l)*(1+2*h)+R-16*p*p-12*p*R+4*p),R**2*(1+2*l)*(1+2*h)))
log=[]; counts=Counter()
def digest(d):
    return hashlib.sha256(str(sorted(d.items())).encode('utf-8')).hexdigest()
def certify(name,bound,original,small):
    n,d=bound
    assert d and min(d.values())>0
    poly=n.exquo(delta)
    power=max((min(a,b) for a,b in poly),default=0)
    from math import comb
    co=defaultdict(int)
    for (a,b),v in poly.items():
        t=min(a,b); m=power-t if small else t
        for k in range(m+1):
            co[a-t,b-t,k]+=int(v)*6**(power-t)*comb(m,k)
    co={k:v for k,v in co.items() if v}
    if min(co.values(),default=0)<0:return False
    def restore(cert):
        A,B=(1-6*p,6*p) if small else (6*p-1,K.one)
        return sum((v*l**a*h**b*A**k*B**(power-k) for (a,b,k),v in cert.items()),K.zero)
    # original fraction n0/d0, independent of generator
    def check(cert):
        return delta*restore(cert)*original[1]==original[0]*d*6**power
    assert check(co)
    if not log or name=='S0.0':
        bad=dict(co);bad[0,0,0]=bad.get((0,0,0),0)+1
        assert not check(bad)
    if not small:assert any(k==0 for a,b,k in co)
    counts[name.split('.')[0]]+=1
    log.append([name,power,len(co),digest(co)])
    return True
for t in range(6):
    for i,k in permutations(range(8),2):
        D=sub(pairs[i][t],pairs[k][t]);D0=sub(rp[i][t],rp[k][t])
        key=f'.{t}.{i}.{k}'
        assert certify('high'+key,sub(J,D),sub(J,D0),False)
        if (t,i,k)==(2,0,7):
            assert eq(D0,F);continue
        if not certify('lowJ'+key,sub(J,D),sub(J,D0),True):
            assert certify('lowC'+key,sub(C,D),sub(sub(rp[2][4],rp[5][4]),D0),True)
for t,m in enumerate(tops):
    assert [i for i in range(16) if eq(sites[m][t],sites[i][t])]==[[4,5],[10,11],[9],[6]][t]
    for i in range(16):
        assert certify(f'S{t}.{i}',sub(sites[m][t],sites[i][t]),sub(rs[m][t],rs[i][t]),True)
assert len(log)==735 and len({r[0] for r in log})==735
print(counts, len(log), 'negative controls rejected')
