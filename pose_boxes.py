"""Conditional interval certificate for three-site sector masses, in millionths."""
from fractions import Fraction as F
from itertools import product

# end points [x,y,l,v] for the two baths, padded by one final unit
BOXES = {
    "triangle": ((13921669,13921669,3249732,3249749,1549005,1549011,373620,377886),
                 (33978927,33979021,12139849,12149318,2491919,2492543,911209,951840)),
    "right": ((13921669,13921669,3480417,3480417,1551972,1551972,380049,383416),
              (31258507,31258590,11836011,11841662,2317017,2317450,843627,874496)),
    "deleted": ((13921669,13921669,3249732,3249749,1552013,1552013,376627,380888),
                (33978927,33979021,12139849,12149318,2499997,2500500,919287,959797)),
    "cap60": ((13921669,13921669,0,0,1490248,1490248,245124,245124),
              (33978927,33979021,0,0,2308236,2308245,497019,497023)),
    "cap90": ((13921669,13921669,0,0,1492686,1492686,247562,247562),
              (31258507,31258590,0,0,2146431,2146439,455746,455750))
}


def corners(row):
    return product(*[(i-1,j+1) if j else (0,) for i,j in zip(row[::2],row[1::2])])


def analyze(name, scale=1):
    k = 2 if name in ('triangle','cap60') else 1
    result = []
    for (x,y,l,v),(X,Y,L,V) in product(*map(corners, BOXES[name])):
        # The p numerator after dividing by one factor of the scale
        d = k*(X*y-x*Y)
        a,b,c = X*l-x*L, X*v+Y*l-x*V-y*L, Y*v-y*V
        u,t = Y+k*(X+Y),y+k*(x+y)
        assert a>0 and X*v+u*l-x*V-t*L>0 and u*v-t*V>0
        assert d<0 or name.startswith('cap')
        b1,c1 = b+scale*d,c-scale*d
        assert c1>0 or (c1==0 and b1>0)
        if name=='triangle' or scale==2:
            pts = (('0.22125','0.22605','0.6667','0.68325') if scale==1 else
                   ('0.087','0.090','0.855','0.867') if name=='triangle' else
                   ('0.205','0.211','0.681','0.695'))
            for z,sign in zip(map(F,pts),(1,-1,-1,1)):
                assert sign*(a+z*(b1+z*c1))>0
        else:
            assert b1>=0 or b1*b1<4*a*c1
        def response(x,y,l,v):
            p = scale*(5*x+2*y)
            total = p+scale*2*k*(x+y)
            z = total+5*l+2*v
            return F(p,z), F(total,z)
        p0,t0 = response(x,y,l,v)
        p1,t1 = response(X,Y,L,V)
        result.append((10**6*(p1-p0),10**6*(t1-t0),F(25*a+10*b+4*c,-6*d) if d else 0))
    return [(min(values),max(values)) for values in zip(*result)]


if __name__=="__main__":
    for key in BOXES:
        bounds = analyze(key)
        print(key,[(float(a),float(b)) for a,b in bounds])
        if key in ('triangle','right'):
            ranges = ((-2492,-2292),(18843,19116),('.7873','.8033')) if key=='triangle' else (
                (5235,5455),(23343,23624),('1.5211','1.5446'))
            for (l,h),(a,b) in zip(ranges,bounds):
                assert F(l)<a<=b<F(h)
            analyze(key,2)


