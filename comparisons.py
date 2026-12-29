"""Secondary numerical checks of the calculation supplement. No simulations."""
from math import exp,log,isclose
from fractions import Fraction as Q


def simpson(f,a,b,n):
    step = (b-a)/n
    return step*(f(a)+f(b)+sum((2 if i%2==0 else 4)*f(a+i*step)
                              for i in range(1,n)))/3


def closure(phi,constant,n):
    def integrand(t):
        z = (.535/t)**6
        c = (.535/.685)**6
        h = exp(8.65 if constant else -116*(z*z-z-c*c+c))
        def inner(d):
            return d*exp(phi*(1.75+(6+d)*(3-d)**2/16))
        return t*(h-1)/.8*simpson(inner,1,t+.4,n)
    return simpson(integrand,.6,.685,n)/(4+exp(phi*1.75))


def response(constant,n):
    return ((3.170406+closure(.2,constant,n))/(2.642155+closure(0,constant,n))
            *2.687988/3.213634)


def neighbor(u,v,w,a,h):
    f = (1-(4+1.4**2-.685**2)/5.6)/2
    return (4+u+h*v)*(4+a)/((4+w)*(4+a-f+h*f))


def triangle():
    big = 4*(1-Q(1,10**6))
    small = big*100/101
    low = (1+Q(1,10**7))/100
    assert small*(1+low)+Q(2,3*10**7)<4
    def vector(a,b,c):
        return [x/(1+a+b+c) for x in (a,b,c)]
    base = vector(small/100,big/100,small/100)
    x = vector(small,big,low*small)
    y = vector(low*small,low*big,small)
    assert x[2]*1000<5<35<base[2]*1000<36<780<y[2]*1000
    assert sum(base)*100<11 and min(sum(x),sum(y))*10>8
    d = [a-b for a,b in zip(x,y)]
    tv = sum(abs(i)+abs(j)+abs(i+j) for i,j in zip(d,d[1:]+d[:1]))/6
    lower = 9000*(tv-Q(4,3*10**7))/9004
    assert tv>Q(81049,100000) and lower>Q(8101,10000)
    print("triangle and graph lower bound",tv,lower)


if __name__=="__main__":
    triangle()
    for mode,expected in ((True,1.3091),(False,1.0465)):
        val = response(mode,128)
        assert abs(val-response(mode,64))<1e-6 and abs(val-expected)<5e-5
        print("constant" if mode else "shifted",val)
    for u,v,w,a,on,off in [
            (1.473653471,.017667785,1.419067549,1,1.61733,1.01333),
            (.738797533,.017667785,.709533774,.5,1.67714,1.00997),
            (.801601637,.018649134,.770265716,.5,1.74461,1.01048)]:
        for h,expect in ((exp(8.65),on),(1,off)):
            assert abs(neighbor(u,v,w,a,h)-expect)<1e-5
        print("neighbor",neighbor(u,v,w,a,exp(8.65)),neighbor(u,v,w,a,1))
    for a,b,expected in ((-.050725,.117511,.3015),(-.004953,.035987,.1210)):
        assert abs(-a/(b-a)-expected)<.00005
        print("onset",-a/(b-a))
    for x,y,v in ((1.064202,1.51233,-.35142),(1.048485,1.49897,-.35743)):
        assert abs(log(x/y)-v)<1e-5
        print("log comparison",log(x/y))
    for p,h,g in ((.00633636,-.00568994,.00064642),(.00580297,-.00625501,-.00045204)):
        assert isclose(p+h,g,abs_tol=1e-8)
    for e,h,sign in ((123.786,-74.753,1),(-20.518,-41.051,-1)):
        assert (abs(e)-abs(e+h))*sign>0
        print("bias and reduction",e+h,abs(e)-abs(e+h))
