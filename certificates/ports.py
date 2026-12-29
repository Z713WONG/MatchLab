"""Two-port identities and physical label accounting. All inputs are below."""
from fractions import Fraction as F
from itertools import product
from math import prod, isqrt
import sys
import sympy as S

if not __debug__: raise RuntimeError("enable assertions")
assert F(1, 3)*3 == 1 and isqrt(1024)==32 and S.cancel(S.Rational(1,7)*7-1)==0
print(sys.version.split()[0], "SymPy", S.__version__)
def zero(x):
    assert S.cancel(x) == 0, x

h,l,u = S.symbols("h l tau")
a0=h*(1+l)
ratio=l*(1+h)/a0
R=1+h+l
dh=h*(1+h)/(a0*R)
dl=l*(1+l)/(a0*R)
zero(dh-dl-1+ratio)
zero((1+l)*dh+h*dl-1)
zero(l*dh+(1+h)*dl-ratio)
for rhs,expected in [((1,ratio),(dh,dl)),((0,a0),(-h*a0/R,(1+l)*a0/R))]:
    sol=S.Matrix([[1+l,h],[l,1+h]]).inv()*S.Matrix(rhs)
    for a,b in zip(sol,expected): zero(a-b)
zero(dh-h*(1+h-l)/(a0*R)-h*l/(a0*R))
zero(dl-l*(1+l-h)/(a0*R)-h*l/(a0*R))
print("Both fixed-q and fixed-a0 derivatives checked")
p=1-h
q=1/h-h
L=1/h-1
R=1+h+L
for x,z in [(L,(1+L)/R),(h,-h/R),(p,h/R)]:
    zero(x.diff(h)/q.diff(h)-z)
zero((1+q)*h/R-p-(2-1/h)/R)
print("Reference derivatives and numerator checked")

g=lambda y:(1-u)*y/((1+y)*(1+u*y))
r=lambda y:u*y/(1+u*y)
a,b=g(h),g(l)
Z=1+h+l+u*h*l
for x,y in [(h,l),(l,h)]:
    shift=x*(1+u*y)/Z-x*(1+u*x)/(1+2*x+u*x*x)
    zero(shift-(x-y)*g(x)/(Z*(1+g(x))))
T1=1+(1/l+1/h+2*u)/(u*(2+h+l))
T2=1+(1/(1+l)+1/(1+h))/(r(l)+r(h))
zero(T1-(a*(1-b)+b*(1-a))/(a*r(l)+b*r(h)))
zero(T2-(2-b-a)/(r(l)+r(h)))
v,w,i,j=S.symbols('a b fL fH')
H=v/(1+v)
D=w/(1+w)
m=H*i+D*j
n=D*v*i+H*w*j
zero(m-n-(v*i+w*j)*(1-v*w)/((1+v)*(1+w)))
zero(n-v*w*m-v*w*(i+j)*(1-v*w)/((1+v)*(1+w)))
print("one-wall shifts, two jumps and both turning levels checked")
# Outside the small-activity test, simultaneous outward motions need attention.
for tval,hval,lval in [(F(1,1000000),100,F(1,10))]:
    vals={h:hval,l:lval,u:tval}
    ds=[S.cancel((T.diff(l)-h*b/l*T.diff(h)).subs(vals)) for T in (T1,T2)]
    assert ds[0]<0<ds[1]
    print("stress point h=100 l=1/10 tau=1/1000000, level derivatives per l", *ds)
# Direct indicator convolution on an integer lattice. Sum tails exactly by
# cutting at a parity-preserving radius where the smaller entry is known.
t=F(1,16)
def loss(A,B,d):
    def M(k):
        return (A if k%2 else B)*t**((k-1)//2)
    lo,hi=-40,d+40
    def pair(k):
        x,y=M(k),M(d-k)
        return min(abs(x),abs(y)) if x*y>0 else F(0)
    assert all(not M(k) or abs(M(k))>=abs(M(d-k)) for k in (lo,lo+1))
    return sum(pair(k) for k in range(lo+2,hi-1))+2*(pair(lo)+pair(lo+1))/(1-t)
def curv(A,B,d):
    return loss(A,B,d-1)-2*loss(A,B,d)+loss(A,B,d+1)
for A,B in [(1,F(1,2)),(1,1),(1,t),(1,F(101,100)),(1,t-F(1,1000)),(1,-1),(0,1)]:
    c,e=curv(A,B,8),curv(A,B,10)
    if t*A<=B<=A:
        assert c==e==0
    else:
        assert c<0 and e<0
        if A==1 and B>A: assert e==t*c
        if A==1 and 0<B<t: assert e==c
    print("rays",A,B,"curvatures 8,10",c,e)

# Six-vertex graph, exact local and finite ring test.
s=F(20)
delta=F(1,30)
eps=delta/s
X=eps*(1+s)
Y=eps*(1+s*s)
Z0=1+s+s*s+X+Y+s*Y+s*s*X
Z1=(1+s*s)*(1+eps)
Z2=(1+s)*(1+eps)
eta=Z0/(Z1*Z2)
W=3*Z0*Z0/(Z1*Z2)
edges={'AC':3*s,'BC':s*s,'AD':4,'DE':1,'AT':3*X,'BT':Y}
verts='ABCDET'
vacancies=frozenset(verts)
physical_edges=frozenset(edges)|{'w'}
all_marks=physical_edges|vacancies
def weight(e):
    assert e in all_marks
    return F(1,2) if e in vacancies else F(1)
def legacy(e):
    return F(1,2) if e in verts else F(1)
def validate_weights(f):
    assert len(physical_edges)==7 and all(f(e)==1 for e in physical_edges)
    assert len(vacancies)==6 and all(f(v)==F(1,2) for v in vacancies)
validate_weights(weight)
assert {e for e in all_marks if legacy(e)!=weight(e)}=={'BC','DE'}
try: validate_weights(legacy)
except AssertionError: print("regression rejects legacy BC and DE half weight")
else: raise AssertionError("legacy not detected")
def incidences(N):
    # Build the partner law at each physical vertex, independently of weight().
    from collections import Counter
    counts=Counter()
    for k in range(N):
        for v in verts:
            terms=[(k,v)]+[(k,e) for e in edges if v in tuple(e)]
            if v=='A': terms.append(((k-1)%N,'w'))
            if v=='B': terms.append((k,'w'))
            counts.update(terms)
            yield terms
    for k in range(N):
        assert all(counts[k,e]==2 for e in physical_edges)
        assert all(counts[k,v]==1 for v in vacancies)
labels=list(edges)+list(verts)
def enumerate_edges(E,blocked,measure):
    out={}
    def step(k,used,chosen,wt):
        if k==len(E):
            key=measure(used,chosen)
            out[key]=out.get(key,0)+wt
            return
        step(k+1,used,chosen,wt)
        e,x,y,c=E[k]
        if x not in used and y not in used:
            step(k+1,used|{x,y},chosen|{e},wt*c)
    step(0,blocked,set(),F(1))
    return out
phi={}
raw_partition={}
for i,j in product(range(2),repeat=2):
    table=enumerate_edges([(e,*e,v) for e,v in edges.items()],
        set("A"*i+"B"*j),lambda used,E:frozenset(E|(set(verts)-used)))
    Z=sum(table.values())
    assert Z==(2 if i else 6)*[Z0,Z2,Z1,F(1)][2*i+j]
    raw_partition[i,j]=Z
    phi[i,j]={e:sum(c for v,c in table.items() if e in v)/Z for e in labels}
assert [k for k in labels if phi[0,1][k]==phi[1,0][k]]==['T']
print("conditional partitions and private tie T checked")
def ring(z):
    N=len(z)
    E=[]
    for k in range(N):
        E.extend([((k,e),(k,e[0]),(k,e[1]),v) for e,v in edges.items()])
        E.append(((k,'w'),(k,'B'),((k+1)%N,'A'),W*z[k]))
    V={(k,x) for k in range(N) for x in verts}
    raw=enumerate_edges(E,set(),lambda used,E:frozenset(E|(V-used)))
    Z=sum(raw.values())
    direct={label:sum(v for event,v in raw.items() if label in event)/Z
            for label in V|{e[0] for e in E}}
    tab={n:prod(z[k]**n[k]*eta**(n[k-1]*n[k]) for k in range(N))
         for n in product(range(2),repeat=N)}
    assert sum(tab.values())*(6*Z0)**N==Z
    for (k,label),p0 in direct.items():
        calc=sum(wt*(n[k] if label=='w' else phi[n[k-1],n[k]][label])
                 for n,wt in tab.items())/sum(tab.values())
        assert p0==calc
    assert len(raw)==7315 and len(direct)==39
    print("ring",len(raw),"events",len(direct),"marginals checked")
    return direct
rx,ry=[ring([F(1) if c else F(1,5) for c in word]) for word in [(1,0,1),(0,1,0)]]
tv=F(0)
for terms in incidences(3):
    assert sum(rx[e] for e in terms)==sum(ry[e] for e in terms)==1
    tv+=sum(abs(rx[e]-ry[e]) for e in terms)/2
def edge_sum(f): return sum(f(e[1])*abs(rx[e]-ry[e]) for e in rx)
assert tv==edge_sum(weight)>edge_sum(legacy)
print("finite-ring TV sum over 18 vertices",tv,"legacy shortfall",tv-edge_sum(legacy))

# Infinite periodic diagnostics. P=(I+(2Praw-tr I)/sqrt(discriminant))/2
# projects onto the Perron line. At cell k joint = T_ij*(rest P)_ji/lambda.
def mm(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
Id=[[1,0],[0,1]]
def marg(word):
    mats=[[[1,z],[1,eta*z]] for z in word]
    result=[]
    for k,T in enumerate(mats):
        B=Id
        for M in mats[k+1:]+mats[:k]: B=mm(B,M)
        P=mm(T,B)
        tr=P[0][0]+P[1][1]
        det=P[0][0]*P[1][1]-P[1][0]*P[0][1]
        disc=tr*tr-4*det
        # P_perron / lambda = I/sqrt(disc) - lambda_minus * inv(P)/sqrt(disc)
        # equivalently (B P_perron)/lambda = (I - lambda_minus inv(P)) conjugated
        # with T inverse. Use eigenvalue derivative (d tr - d det/lambda)/sqrt(disc).
        joint={}
        for i,j in product(range(2),repeat=2):
            c=T[i][j]*T[1-i][1-j]*(-1)**(i+j)/(T[0][0]*T[1][1]-T[0][1]*T[1][0])
            joint[i,j]=(c/2,T[i][j]*B[j][i]-c*tr/2)
        assert tuple(map(sum,zip(*joint.values())))==(1,0)
        row={}
        for e in labels+['w']:
            row[e]=tuple(sum(v[b0]*(j if e=='w' else phi[i,j][e])
                        for (i,j),v in joint.items()) for b0 in (0,1))
        result.append((row,disc))
    return result
def bounds(a,b,D):
    M=10**60
    k=isqrt(M*M*D.denominator//D.numerator)
    return sorted((a+b*F(k,M),a+b*F(k+1,M)))
def boundary(word):
    # Independent enclosure from the physical (unnormalized) transfers.
    # Fix the outside bridge states beyond 168 flanking cells on each side.
    N=len(word)
    raw=[[[raw_partition[i,j]*(W*z)**j for j in (0,1)] for i in (0,1)] for z in word]
    out={}
    for k in range(N):
        L=R=Id
        for t0 in range(1,169):
            L=mm(raw[(k-t0)%N],L)
            R=mm(R,raw[(k+t0)%N])
        tab={e:[] for e in all_marks}
        for start,end in product((0,1),repeat=2):
            P={(i,j):L[start][i]*raw[k][i][j]*R[j][end] for i,j in product((0,1),repeat=2)}
            Z=sum(P.values())
            for e in all_marks:
                v=sum(vv*(j if e=='w' else phi[i,j][e]) for (i,j),vv in P.items())/Z
                M=10**55
                tab[e].append(v*M//1)
        for e,t0 in tab.items():
            out[k,e]=(F(min(t0),M),F(max(t0)+1,M))
    return out
def delta_abs(x,y):
    return max(F(0),x[0]-y[1],y[0]-x[1]),max(x[1]-y[0],y[1]-x[0])
def endpoints(pair):
    lo,hi=pair
    return lo*10**20//1,-((-hi)*10**20//1)
def score(gaps):
    seq=[]
    z=1
    for gap in gaps:
        for _ in range(gap):
            seq.append(z)
            z=1-z
        z=1-z
    if z!=1: seq+= [1-a for a in seq]
    if not gaps: seq=[1,0]
    N=len(seq)
    words=[[F(1) if c==t0 else F(1,5) for c in seq] for t0 in (1,0)]
    X,Y=[{(k,e):bounds(*ab,D) for k,(row,D) in enumerate(marg(word))
          for e,ab in row.items()} for word in words]
    V,U=map(boundary,words)
    for x,y in [(X,V),(Y,U)]:
        assert x.keys()==y.keys() and len(x)==N*13
        assert all(max(x[e][0],y[e][0])<=min(x[e][1],y[e][1]) for e in x)
    def by_vertex(A,B):
        tv=[F(0),F(0)]
        for terms in incidences(N):
            for T in A,B:
                assert sum(T[e][0] for e in terms)<=1<=sum(T[e][1] for e in terms)
            for i in (0,1):
                tv[i]+=sum(delta_abs(A[e],B[e])[i] for e in terms)/2
        return tuple(z/N for z in tv)
    def weighted(f):
        return tuple(sum(f(e[1])*delta_abs(X[e],Y[e])[i] for e in X)/N for i in (0,1))
    v=by_vertex(V,U)
    s=weighted(weight)
    bad=weighted(legacy)
    assert s==by_vertex(X,Y) and bad[1]<v[0]
    assert all(i==j+k for i,j,k in zip(s,bad,weighted(lambda e:F(e in ('BC','DE'),2))))
    assert max(s[0],v[0])<=min(s[1],v[1])
    print("word",''.join(map(str,seq)),"period",N,"cell total, 1e-20",endpoints(s))
    return s,v,bad
full,vertex,old=zip(*(score(g) for g in ([3],[4],[5],[3,5],[])))
def combo(coeff,scores):
    lo=sum(c*x[c<0] for c,x in zip(coeff,scores))
    hi=sum(c*x[c>=0] for c,x in zip(coeff,scores))
    assert lo*hi>0 and hi-lo<F(1,10**50), (float(lo),float(hi-lo))
    return lo,hi
for c in ([-3,8,-5,0,0],[-3,0,-5,8,0],[0,8,0,-8,0],[0,-1,0,0,1]):
    a,b,bad=[combo(c,which) for which in (full,vertex,old)]
    assert endpoints(a)==endpoints(b)!=endpoints(bad)
    assert max(a[0],b[0])<=min(a[1],b[1])
    print(c,"units 1e-20 cell (Perron,vertex)",endpoints(a),endpoints(b),
          "per vertex",endpoints(tuple(x/6 for x in a)),"rejected legacy",endpoints(bad))
assert combo([0,-1,0,0,1],vertex)[0]>0
print("exact checks passed")




