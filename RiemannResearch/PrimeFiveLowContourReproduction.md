# Reproducing the prime-5 interval bounds

Save this program as `prime5_low_contour.py` and run it with Python 3.10 or later, with assertions enabled. See [the derivation and error bounds](PrimeFiveLowContour.md).

```python
"""Reproduce the first conjugate-pair calculation for the prime-5 Nyman row.
Standard Python only. See RiemannResearch/PrimeFiveLowContour.md for the analytic bounds.
All intervals use integer endpoints divided by 2**120.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

D = 2**120


def ceil(a, b):
    assert b > 0
    return -(-a // b)


class R:
    __slots__ = ('lo', 'hi')

    def __init__(self, x):
        if isinstance(x, R):
            self.lo, self.hi = x.lo, x.hi
        elif isinstance(x, int):
            self.lo = self.hi = x * D
        else:
            assert isinstance(x, F)
            self.lo = (x.numerator * D) // x.denominator
            self.hi = ceil(x.numerator * D, x.denominator)

    @classmethod
    def raw(cls, a, b):
        assert a <= b
        x = object.__new__(cls)
        x.lo, x.hi = a, b
        return x

    def __neg__(self):
        return R.raw(-self.hi, -self.lo)

    def __add__(self, y):
        y = R(y)
        return R.raw(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-R(y))

    def __rsub__(self, y):
        return R(y) + (-self)

    def __mul__(self, y):
        y = R(y)
        a, b = self.lo, self.hi
        c, d = y.lo, y.hi
        z = [a*c, a*d, b*c, b*d]
        return R.raw(min(z)//D, ceil(max(z), D))

    __rmul__ = __mul__

    def inv(self):
        if self.hi < 0:
            return -(-self).inv()
        assert self.lo > 0
        return R.raw((D*D)//self.hi, ceil(D*D, self.lo))

    def __truediv__(self, y):
        return self * R(y).inv()

    def ub(self):
        return max(abs(self.lo), abs(self.hi))

    def within(self, low, high):
        return R(low).hi < self.lo and self.hi < R(high).lo

    def __repr__(self):
        def fmt(n):
            a = abs(n)
            return ('-' if n < 0 else '') + f'{a//10**6}.{a%10**6:06d}'
        return f'[{fmt(self.lo*10**6//D)}, {fmt(ceil(self.hi*10**6,D))}]'


def err(e):
    a = R(e).ub()
    return R.raw(-a,a)


def small_log(x):
    # 1 <= x <= 2, atanh series with 48 terms, remainder < 1/D.
    assert 1 <= x <= 2
    t = R((x-1)/(x+1))
    u = t*t
    h = R(0)
    for j in reversed(range(48)):
        h = h*u + F(1,2*j+1)
    return 2*t*h + R.raw(-1,1)


LOG2 = small_log(F(2))


@lru_cache(None)
def logint(n):
    assert n >= 1
    b = n.bit_length()-1
    return small_log(F(n,2**b)) + b*LOG2


def exp_r(x):
    if x.hi < -128*D:
        return R.raw(0,1)
    k = 0
    while x.ub() > D//4:
        x = x/2
        k += 1
    h = R(1)
    for j in range(24,0,-1):
        h = 1 + h*x/j
    h = h + R.raw(-1,1)
    for _ in range(k):
        h = h*h
    return h


class Z:
    __slots__ = ('r','i')

    def __init__(self, x=0, y=0):
        if isinstance(x,Z):
            self.r,self.i = x.r,x.i
        else:
            self.r,self.i = R(x),R(y)

    def __neg__(self):
        return Z(-self.r,-self.i)

    def __add__(self,y):
        y = Z(y)
        return Z(self.r+y.r,self.i+y.i)

    __radd__ = __add__

    def __sub__(self,y):
        return self + (-Z(y))

    def __mul__(self,y):
        if not isinstance(y,Z):
            return Z(self.r*y,self.i*y)
        return Z(self.r*y.r-self.i*y.i, self.i*y.r+self.r*y.i)

    __rmul__ = __mul__

    def __truediv__(self,y):
        if not isinstance(y,Z):
            return self*R(y).inv()
        return self*Z(y.r,-y.i)/(y.r*y.r+y.i*y.i)

    def ub(self):
        return F(self.r.ub()+self.i.ub(),D)

    def __repr__(self):
        return f'({self.r}, {self.i})'


def exp_z(x):
    # Expand the imaginary exponential at the midpoint. Use its Lipschitz
    # bound for the interval radius, keeping dependency from squaring small.
    m = (x.i.lo+x.i.hi)//2
    rad = R.raw(-max(m-x.i.lo,x.i.hi-m),max(m-x.i.lo,x.i.hi-m))
    t = R.raw(m,m)
    k = 0
    while t.ub() > D//4:
        t = t/2
        k += 1
    z = Z(0,t)
    h = Z(1)
    for j in range(24,0,-1):
        h = h*z/j + 1
    e = R.raw(-1,1)
    h = h + Z(e,e)
    for _ in range(k):
        h = h*h
    return (h+Z(rad,rad))*exp_r(x.r)


BERNOULLI = [F(1,6), F(-1,30), F(1,42), F(-1,30),
             F(5,66), F(-691,2730), F(7,6), F(-3617,510)]


def progression(s, step, r):
    # sum (r+j*step)^(-s) and its derivative via Euler-Maclaurin.
    assert s.r.within(F(49,100), F(51,100)) and s.i.within(14,15)
    M = 64
    x = r + M*step
    f, fp = Z(), Z()
    for n in range(r,x,step):
        term = exp_z(-s*logint(n))
        f = f+term
        fp = fp-term*logint(n)
    u = Z(F(x,step))/(s-1)
    b, bp = u+F(1,2), -u/(s-1)
    # Keep small Bernoulli factors at integer precision by accumulating
    # the rising factorial with step/x already included.
    p, dp = Z(1), Z()
    for j in range(1,16):
        q = s+(j-1)
        dp = (dp*q+p)*F(step,x)
        p = p*q*F(step,x)
        if j%2:
            c = BERNOULLI[j//2]/factorial(j+1)
            b, bp = b+p*c, bp+dp*c
    term = exp_z(-s*logint(x))
    e = err(F(1,10**14))
    return (f+term*b+Z(e,e), fp+term*(bp-b*logint(x))+Z(4*e,4*e))


def first_pole():
    r = F(1,10**11)
    z0 = Z(F(1,2),F(14134725141734694,10**15))
    box = z0+Z(err(r),err(r))
    val,slope = progression(z0,1,1)
    _,slopes = progression(box,1,1)
    # Rouche on |z-z0|=r using the linear function zeta'(z0)*(z-z0).
    assert F(slope.r.lo,D) > F(1,2)
    assert val.ub() + r*(slopes-slope).ub() < r/2
    # Unique positive zero through 15 by XiFirstOrdinateCertificate.
    L = sum((progression(box,5,j)[0]*sgn for j,sgn in
             enumerate([0,1,-1,-1,1]) if sgn), Z())
    return box,L/slopes


def moments(n=8192, count=17):
    # M_j = integral_0^1 y^j exp(1-1/(1-y^2)) dy for even j.
    acc = [R(0) for _ in range(count)]
    for i in range(n):
        y2 = F((2*i+1)**2,4*n*n)
        a = exp_r(R(1-1/(1-y2)))
        u = R(y2)
        for k in range(count):
            acc[k] += a
            a = a*u
    out = []
    for k,s in enumerate(acc):
        j = 2*k
        out.append(s/n + err(F(444+24*j+j*(j-1),24*n*n)))
    return out


def bump(s, d, moments):
    # Mellin transform at s of the original bump centred at d.
    a, v = Z(1), Z(moments[0])
    b = F(1)
    assert (s-1).ub() < 16 and d >= 2
    for j in range(1,2*len(moments)-1):
        a = a*(s-j)/(4*d*j)
        b *= F(15+j,4*d*j)
        if not j%2:
            v += a*moments[j//2]
    # After term 32 all absolute term ratios are at most 1/4.
    assert len(moments) == 17
    pad = err(b/3)
    return exp_z((s-1)*logint(d))*(v+Z(pad,pad))/2


def tail_mass(x):
    # Integral of nu from x to 1, with x>0.
    out = 1-x
    y = F(1)
    while x < y:
        out += (y-max(x,y/2)) * 2/y**2
        y /= 2
    return out


def gram(Q):
    # Discrete integration by parts at the exact rational jump points.
    m = [[0]*(Q-1) for i in range(Q-1)]
    rhs = [0]*(Q-1)
    now = [0]*(Q-1)
    for x in sorted({F(i,k) for k in range(2,Q+1) for i in range(1,k)}):
        w = tail_mass(x)
        for k in range(x.denominator,Q+1,x.denominator):
            t = w*k
            assert t.denominator == 1
            t = t.numerator
            j = k-2
            rhs[j] += t
            for l,a in enumerate(now):
                m[j][l] += t*a
                m[l][j] += t*a
            m[j][j] += t*k
            now[j] += k
    return m, rhs


def coeff(Q):
    A,b = gram(Q)
    M = [row+[rhs] for row,rhs in zip(A,b)]
    n = Q-1
    prev = 1
    for j in range(n):
        p = M[j][j]
        assert p>0
        for k in range(j+1,n):
            for l in range(j+1,n+1):
                a = M[k][l]*p-M[k][j]*M[j][l]
                M[k][l],r = divmod(a,prev)
                assert r == 0
        prev = p
    v = [F(0)]*n
    for j in reversed(range(n)):
        t = sum(M[j][k]*v[k] for k in range(j+1,n))
        v[j] = (F(M[j][n])-t)/M[j][j]
    assert all(sum(x*y for x,y in zip(row,v)) == rhs for row,rhs in zip(A,b))
    return [F(0),F(0)] + v


def original(v):
    S = sum(x*(64*(k%5 in (2,3))-201*(k%4==2)) for k,x in enumerate(v))
    weights = {d:-F(64-201*(d in (2,4)),2)*sum(v[d::d])
               for d in range(2,len(v)) if d != 5}
    return S,weights


def main():
    if not __debug__:
        raise SystemExit('Run without -O so all checks are enabled')
    assert 2*D < 4**25*factorial(25) and 3*D < 3**97
    assert F(4*65,15)*F(32,6*64)**16 < F(1,10**14)
    rho,factor = first_pole()
    print('first zero',rho,'L/zeta derivative',factor)
    ms = moments()
    readings = {d: factor*bump(rho,d,ms) for d in range(2,129)}
    u,v = readings[2],readings[3]
    det = u.r*v.i-u.i*v.r
    print('folded basis',u,v,'determinant',det)
    assert det.within(F(-372,1000), F(-371,1000))
    for d, b in ((2,u),(3,v)):
        div = (rho*b).r
        assert div.hi < -D//2
        print('calibration',d,'denominator',div,'coefficient',(b.r+1)/div)
    for Q in (8,16,32,64,128):
        co = coeff(Q)
        S, weights = original(co)
        val = sum((2*readings[d].r*w for d,w in weights.items()),R(0))
        ratio = val/S
        print(f'Q={Q:<3} S={R(S)} Z(15)={val} ratio={ratio}')
        a = -32*sum(co[2::5])+F(201,2)*sum(co[2::2])
        b = -32*sum(co[3::5])-F(201,2)*sum(co[4::4])
        assert -2*(a+b) == S
        if Q==8:
            assert S==F(85176,2879) and ratio.within(F(104,100), F(1041,1000))
        if Q==16:
            assert ratio.within(2,3)
        if Q==128:
            assert ratio.hi < 0


if __name__ == '__main__':
    main()
```
