"""Signs at rational size brackets for six clamp calibrations."""
import runpy
from pathlib import Path

core = runpy.run_path(str(Path(__file__).with_name("bridge_check.py")))
num, exp, integral = map(core.get, ("num","exp","integral"))

def residual(q, p):
    f = 1+num(3)/(2*q)
    c = 1+num(1)/q
    c = c*c*c
    b = (1-(4+num(1490775)/10**6)*5/28)/2
    edge = 1+8*b
    u = exp(num(173)/20)
    j = 1+(u-1)*b
    s = u*b*integral(q,num(2),num(1),edge,64)
    s += (1-b)*integral(q,num(2),edge,num(9),300)
    return s*exp(-c/5)-j+(1-exp((f-c)/5))*(1+p*(j-1))


if __name__ == "__main__":
    for p,lo,hi in [(5,63560,68870),(10,39830,40670),(20,24987,25132),
                    (30,18899,18950),(50,13034,13045),(80,8512,8516)]:
        a,b = (residual(num(z)/10000,num(p)/100) for z in (lo,hi))
        print(p, a.b,b.a,"/",core["D"],flush=True)
        if not a.b < 0 < b.a:
            raise ArithmeticError("bracket")
