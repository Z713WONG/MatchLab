"""Finite field witness for nonzero jets in the hard reference cubic field."""
from math import isqrt
from fractions import Fraction

if not __debug__: raise RuntimeError("assertions required")
assert Fraction(1,7)*7==1 and pow(5,-1,11)==9
def poly(h): return 4*h**3-17*h**2+11
assert all(poly(Fraction(i,j)) for j in (1,2,4) for i in (1,-1,11,-11))
def prime(p): return p>1 and all(p%j for j in range(2,isqrt(p)+1))

class Jet:
    def __init__(self,x,d=0): self.x,self.d=x%P,d%P
    def __neg__(self): return Jet(-self.x,-self.d)
    def __add__(self,b):
        if not isinstance(b,Jet): b=Jet(b)
        return Jet(self.x+b.x,self.d+b.d)
    __radd__=__add__
    def __sub__(self,b): return self+-b
    def __rsub__(self,b): return -self+b
    def __mul__(self,b):
        if not isinstance(b,Jet): b=Jet(b)
        return Jet(self.x*b.x,self.d*b.x+self.x*b.d)
    __rmul__=__mul__
    def inv(self):
        v=pow(self.x,-1,P)
        return Jet(v,-self.d*v*v)
    def __truediv__(self,b): return self*(b if isinstance(b,Jet) else Jet(b)).inv()
    def __rtruediv__(self,b): return self.inv()*b
    def __pow__(self,k):
        if k<0: return self.inv()**(-k)
        if k==0: return Jet(1)
        return self*(self**(k-1))
    def __eq__(self,b): return self.x==b.x and self.d==b.d
def elim(rows):
    a=[list(row) for row in rows]
    rank=0
    cols=[]
    for j in range(len(a[0])):
        k=next((k for k in range(rank,len(a)) if a[k][j]%P),None)
        if k is None: continue
        a[rank],a[k]=a[k],a[rank]
        p=pow(a[rank][j],-1,P)
        a[rank]=[x*p%P for x in a[rank]]
        for k in range(rank+1,len(a)):
            a[k]=[(x-y*a[k][j])%P for x,y in zip(a[k],a[rank])]
        rank+=1
        cols.append(j)
    return rank,cols
def single(h,ph,n,z):
    l=1/h-1
    q=1/h-h
    t=h*l/((1+h)*(1+l))
    def high(k): return (k if k>=0 else -k-1)%2==ph
    def w(k): return Jet(1) if high(k) else q
    def odd(k): return h if high(k) else l
    def v(i):
        assert i>=0
        left=odd(-1)
        for k in range(i): left=w(k)/(1+left)
        return 1/(1+left+odd(i))
    def segment(i):
        # probability of both free at i,i+n. Left and right messages
        # enter the endpoints as extra monomer choices.
        if i+n<0: return segment(-i-n)
        L=odd(i-1) if i<=0 else 1/v(i)-1-odd(i)
        R=odd(i+n)
        if n==0: return 1/(1+L+R)
        a,b=Jet(1),1+L
        for k in range(i,i+n):
            a,b=b,(1+R if k==i+n-1 else 1)*b+w(k)*a
        aa,bb=Jet(1),Jet(1)
        for k in range(i+1,i+n-1):
            aa,bb=bb,bb+w(k)*aa
        # independent ratio from the forward conditional probabilities
        msgs=[L]
        for k in range(i,i+n): msgs.append(w(k)/(1+msgs[-1]))
        interior=sum((prodw(i+1,k,mask,w) for k in [i+n-1]
                      for mask in range(1<<max(0,n-2)) if not mask&(mask<<1)),Jet(0))
        total=1+R+msgs[-1]
        for y in msgs[:-1]: total*=1+y
        assert interior/total==bb/b
        return bb/b
    def ray(y):
        ans=Jet(0)
        for k in (0,1):
            a,b,c=map(segment,(k,k+2,k+4))
            assert c-b==t*(b-a)
            steady=(b-t*a)/(1-t)
            ans+=y**k*(steady/(1-y*y)+(a-steady)/(1-t*y*y))
        return ans
    return ray(z)+z**(-n)*ray(1/z)+sum(z**i*segment(i) for i in range(1-n,0))-(segment(0) if n==0 else 0)
def prodw(i,k,mask,w):
    p=Jet(1)
    for j in range(i,k):
        if mask&(1<<(j-i)): p*=w(j)
    return p
def mat(h,z):
    cols=[]
    for n in range(4):
        x,y=[single(h,ph,n,z) for ph in (0,1)]
        cols.append([(x+y).x,(x-y).x,(x+y).d,(x-y).d])
    return list(zip(*cols))
P = 1013
assert prime(P) and poly(234) % P == 0
h = Jet(234,1)
for a,b in [(2,3),(4,9),(3,8),(-2,3)]:
    for z in (-Jet(a)/b,-Jet(b)/a):
        A = mat(h,z)
        assert elim(A) == (4,[0,1,2,3])
        print("argument", z.x, "rank four")
