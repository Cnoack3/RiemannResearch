# How far the subunit comparison can go

Use the normalization of [the radius-two calculation](FZDyadicTwo.md).
Write $S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$, and
$T_v(x)=(v-|x|)_+$. Fourier transforms use $e^{-2\pi iux}$.
The reference measures are

$$
\delta_0+(1-S^2)\,du,\qquad
\delta_0+\min(|x|,1)\,dx.
$$

Keep the two unit atoms. For an even integrable change $d$ to the gap
density with transform $C$, require both new densities nonnegative and
$C=0$ on $[-1,1]$. The predicted radius-two loss changes from one to

$$
Q=1+4J_C(1)-J_C(2),\qquad J_C(r)=2\int_0^r(r-x)C(x)\,dx .
$$

These are comparisons at the level of two measures. No point process
is constructed. Neither the RH bound for the actual zeros nor the truth
of positive-gap PCC is changed by these examples.

| Construction | Radius-two loss | Scope |
| --- | ---: | --- |
| [Half scale](../Analysis/FZPairProfile.lean) | $11/12$ | Lean |
| [Third scale](../Analysis/FZPairDilation.lean) | $8/9$ | Lean, unique optimum under the stated cap |
| [Three harmonics](../Analysis/FZPairHarmonic.lean) | $7/8$ | Lean |
| Averaged periodic measures below | $<27/1000$ | Paper proof with reproducible rational inequalities |

The [arithmetic note](FZPairArithmetic.md) gives a test that rules
out these profiles as full limits and a sufficient prime estimate for
positive-gap PCC. That prime estimate remains open.

## One frequency and integer dilations

The dilation argument was proposed by the user. For an integer $k\ge2$ take
$0\le a\le\min(1,2/(k-1))$. Put

$$
\begin{aligned}
d(u)&=a\cos(4\pi u)[S(u)^2-S(u/k)^2],\\
K_k&=T_1-k^2T_{1/k},\qquad
C(x)=\tfrac a2[K_k(x+2)+K_k(x-2)] .
\end{aligned}
$$

Induction using sine addition gives $|\sin(kt)|\le k|\sin t|$.
Thus $S(u)^2\le S(u/k)^2\le1$, including at zero. The new gap
density is at least $1-S(u/k)^2$. At most one translate contributes
at each frequency and $K_k\ge1-k$, with equality at zero.
In particular the new spectral density at two is exactly $1-a(k-1)/2$.
The translated tent transforms and the triangular integrals give

$$
J_C(1)=0,\qquad J_C(2)=a(1-1/k)/6.
$$

Even for real $k\ge2$, if $a\le1$ and the spectrum is nonnegative at
two, then $a(k-1)\le\min(k-1,2)$. Hence $3a(k-1)\le2k$, with equality
exactly for $(k,a)=(3,1)$. This proves the stated optimality. The
integer assumption is used for the gap comparison. We have not imposed
$a\le1$ as a necessary condition for every conceivable nonnegative profile.

In the Lean namespace `PairProfile.Dilation`, the relevant declarations
are `sinc_sq_le`, `cosine_transform`, `loss_exact`, `optimal`,
`capped_profile` and `third_profile`. They use the original
`PairProfile.transform` and `PairProfile.triangle_change`.
The signed change has an absolutely convergent cosine transform. Evenness
makes the sine part zero.

## Three harmonics

Use $k=2$, replacing $a\cos(4\pi u)$ by $H(4\pi u)$ where

$$
H(t)=\tfrac32\cos t-\cos(2t)+\tfrac12\cos(3t)
=1-2\cos^2(t)(1-\cos t)\le1 .
$$

The gap argument needs only this upper bound. The shifted $K_2$ terms
have disjoint interiors at centers $\pm2,\pm4,\pm6$ and $|K_2|\le1$.
The last two harmonics do not contribute on $[0,2]$.
Consequently $Q=1-(3/2)/12=7/8$. See
`PairProfile.Harmonic.three_harmonics` for both inequalities, the
subunit identity, transform and loss.

## A smaller continuous comparison on paper

This construction first uses measures with atoms and then averages them
to produce continuous densities. The only computation is the rational
certificate at the end. None of this section is a Lean theorem.

Let $1.00006<s<1.0001$. Use the nonnegative rational coefficients
$c_i$ for $0\le i\le138$ and $h_i$ for $0\le i<138$ given below.
Put $t_i=1+i/6$.
Define $h$ even on $[-24,24]$, zero on $[0,1)$, and equal to $h_i$ on
$[t_i,t_{i+1})$ on its positive half. Set it to zero outside.
Endpoint values of this density do not matter. Let $\mathcal P_{48s}$
sum all translates by multiples of $48s$. Take the frequency measure

$$
dx+\mathcal P_{48s}\left[
\delta_0-T_1(x)\,dx+
s^{-2}\sum_{i=0}^{138}c_i(\delta_{s t_i}+\delta_{-s t_i})
-s^{-3}h(x/s)\,dx\right].
$$

Both endpoint masses at $\pm24s$ are counted. Each period of the
bracket has total mass zero since $\sum c_i=\sum h_i/6$.
The two negative densities have disjoint interiors modulo the period
and each is bounded by one. On $[-1,1]$ the measure is unchanged.
On $[1,1.00006]$ its density is one. It meets the lower line
$3/2-x$ on $[1,3/2]$ because $h_i\le\min(1,t_i-1/2)$ in every cell.
It therefore also meets the stronger short-range line of
[Rezvanian and Shah Hosseini, Theorem 1.2(i)](https://hexagonmath.org/pdf/2611.01245v2)
through $500000/499973<1.00006$. These are checks against the
stated inequalities, with no reliance on the proof of the preprint.

### Positivity in the gap variable

By the Fourier series of a periodization, the inverse transform is

$$
\delta_0+\frac1{48s}\sum_{n\ne0}b_n(s)\,\delta_{n/(48s)} .
$$

For $n>0$ let $q=\pi n/24$ and define

$$
\begin{aligned}
A_n &= 1+2\sum_{i=0}^{138}c_i\cos(qt_i),\\
B_n &= -2\sum_{i=0}^{137}h_i\{\sin(qt_{i+1})-\sin(qt_i)\},\\
C_n &= -2(1-\cos q),\\
b_n(s)&=1-S(n/(48s))^2+s^{-2}(A_n-1+B_n/q).
\end{aligned}
$$

Extend $b_n(s)$ evenly. Here $B_n$ itself is odd in $n$, so $B_n/q$ is even. The missing
coefficient $b_0$ is zero by the mass equality. At $s=1$ we have
$b_n(1)=A_n+B_n/q+C_n/q^2$. All three coefficients are periodic
modulo 288. For each residue class this is a concave quadratic in
$1/q$, since $C_n\le0$. Its minimum on the closed interval from
zero to the largest such $1/q$ is at an endpoint. The certificate
checks $A_n>0.00099$ and $b_n(1)>0.0000057$ for $1\le n\le288$,
which proves positivity for all $n\ne0$.

For $t>0$, the function $(1-\operatorname{sinc}^2 t)/t^2$ decreases.
Up to $\pi$ it equals $4\int_0^1(1-v)v^2\operatorname{sinc}^2(tv)\,dv$,
with $\operatorname{sinc} t=\sin t/t$ decreasing and nonnegative on
$[0,\pi]$. Beyond $\pi$ its derivative is
$-2(t^2+t\sin t\cos t-2\sin^2 t)/t^5<0$. This gives
$b_n(s)\ge s^{-2}b_n(1)$, as required.

### Removing the extra atoms

Average in $s$ with any nonnegative smooth probability density $w$
compactly supported inside the indicated open interval. These operations
commute with Fourier transformation against Schwartz tests, since the
masses on unit intervals are bounded uniformly in $s$. Every frequency atom except the origin moves with nonzero velocity.
Each such average has a smooth density. The step discontinuities and translated tents give
continuous averages by dominated convergence, and all sums on compact
sets are locally finite. The gap density at $u>0$ becomes

$$
g(u)=\frac1{48u}\sum_{n\ge1}w\left(\frac n{48u}\right)
                       b_n\left(\frac n{48u}\right).
$$

It is even after reflection and vanishes in a neighborhood of zero.
Both unit atoms stay fixed. To check ordinary Fourier compatibility,
for any smooth compactly supported $V$ in this interval and periodic
sequence $a_n$ of mean $\bar a$, Poisson summation by residue classes gives

$$
\frac1R\sum_n V(n/R)a_n=\bar a\int V+O_{V,a,m}(R^{-m})
\quad(R\to\infty)
$$

for every $m>0$. In $g$ take $R=48u$. The term $1-S(u)^2$ factors
out of the first sum. The coefficients $A_n-1$ and $B_n$ have mean
zero, and $1/q=24/(\pi R(n/R))$. The remaining factors are smooth
on the support of $w$. Thus $g-(1-S^2)$ decays faster than any
power and is integrable. Its ordinary cosine transform agrees everywhere
with the continuous spectral change by the distribution identity.

### Loss and a second test

For a nonnegative decreasing weight $W$ on $[1,\infty)$, zero beyond
two, the integral of the spectral change against $W$ on that half-line
is exactly

$$
I_s(W)=s^{-2}\left(\sum_i c_i W(s t_i)
                     -\int_1^{24}h(y)W(sy)\,dy\right).
$$

If $a\le s\le b$, evaluating the positive part at $b$ and the
subtracted integral at $a$ gives a lower bound for the bracket.
When this bound is positive we may multiply it by $b^{-2}$.
For $W(x)=(2-x)_+$, split the scale interval into two equal parts
and apply this estimate on each. The exact computation below gives

$$
Q_s=1-2I_s(W)\le\frac{1012578074203}{37507500375000}<0.027 .
$$

The bound survives averaging. Thus a universal lower bound from
the stated profile conditions alone cannot reach $0.027$.
We do not claim this construction is optimal.
With $W=\mathbf1_{[1,3/2]}$ the excess is at least
$23575359646727/60015601320036>0.3927$. A sharp upper estimate on
that single band would exclude this example, as explained in the
[arithmetic note](FZPairArithmetic.md).

### Reproducible finite certificate

A linear program suggested the rational coefficients. The following
standalone Python 3 check uses no solver or floating point. It bounds
$\pi$ by Machin's identity and alternating arctangents. Reducing the
cosines to $[0,\pi]$ costs no accuracy before substituting the rational
approximation to $\pi$. Degree 32 Taylor expansion, truncation and
the error in $\pi$ cost less than $3\cdot10^{-15}$ per trigonometric
value. At the first occurrence of each residue, the error in $q$ is
at most $12\cdot10^{-15}$. For the reciprocal factors the code uses
$|B_n|\le4\sum h_i$, $|C_n|\le4$ and the derivative bound for
$B_n/q+C_n/q^2$ with those coefficients held fixed. The total allowance
is less than $10^{-9}$. The inequalities use exact rational bounds.

```python
#!/usr/bin/env python3
"""Exact finite checks for a smoothed Fourier comparison, using only Python.

A numerical linear program on a grid suggested the coefficients. This script checks
the resulting rational data independently of the search. The Fourier and
averaging arguments are on paper. There is no point-process claim.
"""
from fractions import Fraction as Q

# The reference period is L. The grid spacing is 1/H. The positive half
# of the subtracted density has heights h_i on [1+i/H, 1+(i+1)/H).
# The positive spikes are at 1+i/H, including half the shared endpoint
# spike at L/2. Reflect both lists before periodizing.
L, H = 48, 6
UNIT = 10**9
EDGE, TOP = Q(100006, 100000), Q(10001, 10000)
HEIGHTS = (
    500000000, 666666666, 833333333, 731361206, 301762314, 0,
    0, 327368832, 956015190, 1000000000, 306470609, 589134682,
    93621344, 0, 884158809, 1000000000, 99558155, 1000000000,
    888053393, 184069487, 902347068, 798316281, 0, 405527124,
    1000000000, 253597524, 714004538, 347015400, 524446203, 46899992,
    692446887, 582950892, 805698676, 0, 1000000000, 295296041,
    103533922, 773315862, 1000000000, 190013564, 1000000000, 1000000000,
    0, 873788663, 938463674, 680539817, 359884006, 1000000000,
    58090643, 675006409, 400480619, 1000000000, 0, 697189744,
    571370830, 882320587, 248165888, 1000000000, 151478815, 350163631,
    850176913, 1000000000, 497052196, 727638169, 605023260, 458185610,
    1000000000, 1000000000, 926023385, 401396403, 815414001, 554301607,
    739393873, 622900506, 895102602, 0, 787597491, 672259588,
    669941555, 679307995, 984320200, 3881491, 827238415, 753159251,
    694651516, 851871423, 1000000000, 298427963, 897996270, 861652769,
    936397048, 1000000000, 756543677, 633206794, 733096265, 641703707,
    1000000000, 928752703, 220118902, 860261609, 645665042, 467648350,
    1000000000, 1000000000, 37451751, 1000000000, 779096738, 612868765,
    896625091, 1000000000, 369652355, 1000000000, 841545327, 1000000000,
    906317503, 812963613, 933431400, 1000000000, 577584740, 1000000000,
    817038836, 293010758, 969139585, 971474666, 399035229, 814299697,
    969099456, 317230756, 845525222, 1000000000, 583228305, 668622235,
    1000000000, 736428358, 886480225, 1000000000, 879489124, 811209065,
)
# Twice the first numerator avoids decimal parsing.
FIRST_TWICE = 1452314849
OTHER_SPIKES = (
    0, 0, 0, 61901400, 263913866, 315266570,
    13269214, 30807532, 0, 56925060, 581599878, 39417058,
    26418082, 60904408, 37142285, 0, 682430112, 0,
    89036677, 92105931, 134714590, 0, 467120842, 0,
    85072099, 38100633, 191394102, 113700738, 195269172, 46190187,
    100730497, 33430502, 207381055, 250943803, 17501723, 70140445,
    90237746, 97491453, 192162119, 327165734, 0, 95487885,
    81519155, 210100696, 145738272, 269433181, 23134757, 37231086,
    20442195, 264661716, 79112802, 151371834, 97468476, 10179547,
    29040525, 302715382, 86978913, 67915506, 148457814, 0,
    55890188, 248088418, 145702286, 84683316, 152653045, 37626023,
    119938838, 137347224, 192238583, 176959100, 71292089, 25032600,
    128960452, 0, 139781123, 256171603, 0, 8324512,
    134766287, 16393643, 114017013, 282678903, 11512611, 0,
    81142321, 110431558, 146182484, 215924912, 81254832, 39739033,
    24623525, 170713038, 204676710, 86214173, 91657952, 49460076,
    0, 127420016, 214238141, 7810242, 68565657, 37247713,
    78011297, 83621689, 172870743, 28474204, 64677199, 19910590,
    186666626, 78992288, 98732577, 73972548, 77980622, 50919905,
    254182747, 96360564, 45436954, 73319887, 41252965, 102029465,
    206416483, 42071409, 0, 38020953, 0, 213934501,
    161325546, 7370330, 0, 20983839, 0, 317555931,
    120557917, 16541769, 25551113, 27130157, 58963164, 180285210,
)
h = tuple(Q(x, UNIT) for x in HEIGHTS)
c = (Q(FIRST_TWICE, 2*UNIT),) + tuple(Q(x, UNIT) for x in OTHER_SPIKES)
grid = tuple(1 + Q(i, H) for i in range(len(c)))
R = L * H
PI = Q(3141592653589793, 10**15)


def check(condition, statement):
    if not condition:
        raise ArithmeticError(statement)


def atan_bounds(inv):
    """Alternating-series enclosure of atan(1/inv)."""
    upper = sum(Q((-1)**j, (2*j + 1) * inv**(2*j + 1)) for j in range(15))
    return upper - Q(1, 31*inv**31), upper


def cosine_table():
    """cos(2*pi*k/R) for 0 <= k <= R/2, accurate to 3e-15."""
    # Machin's identity bounds pi. Taylor's remainder is <= 4^33/33!.
    a, b = atan_bounds(5)
    d, e = atan_bounds(239)
    check(PI < 16*a - 4*e and 16*b - 4*d < PI + Q(1, 10**15), "pi bounds")
    factorial = 1
    for j in range(1, 34):
        factorial *= j
    check(Q(4**33, factorial) < Q(1, 10**15), "Taylor error")
    table = []
    for k in range(R//2 + 1):
        x = 2*k*PI/R
        z = Q(1)
        for j in range(16, 0, -1):
            z = 1 - z*x*x / ((2*j)*(2*j - 1))
        table.append(Q(int(10**15 * z), 10**15))
    return table


def fourier_checks():
    """Check endpoints of each quadratic in 1/q for q = 2*pi*n/L."""
    table = cosine_table()

    def co(k):
        return table[min(k % R, (-k) % R)]

    def si(k):
        return co(R//4 - k)

    # A+B/q+C/q^2 is concave in 1/q since C<=0. The coefficients
    # are periodic in n mod R. Check y=0 and y=1/q at the first n
    # in each class, with the zero residue first represented by R.
    # Bound the accumulated absolute error by the derivative in q,
    # and the separate errors of A, B and C at the approximate q.
    trig_err = Q(3, 10**15)
    q_err = Q(2*H, 10**15)
    q_min = 2*PI / L
    err = (2*sum(c) + 4*sum(h)/q_min + 2/q_min**2)*trig_err
    err += (4*sum(h)/q_min**2 + 8/q_min**3)*q_err
    check(err < Q(1, 10**9), "roundoff and Taylor margin")
    limits, first = [], []
    for n in range(1, R+1):
        q = 2*n*PI / L
        A = 1 + 2*sum(v*co(j*n) for j, v in enumerate(c, H))
        B = -2*sum(v*(si((j+1)*n)-si(j*n)) for j, v in enumerate(h, H))
        C = -2*(1-co(H*n))
        limits.append(A)
        first.append(A + B/q + C/q**2)
    check(min(limits) - err > Q(99, 100000), "limiting Fourier coefficient")
    check(min(first) - err > Q(57, 10000000), "first Fourier coefficient")
    print(f"{R} classes checked, A > 0.00099 and b_n(1) > 0.0000057")


def excess(lo, hi, end, intercept=None):
    """Lower bound for integral of (f-1) times 1 or (intercept-x) on [1,end].

    After x=s*y the signed correction is s^-2 times spikes minus h dy.
    Both test weights, extended by zero above end, decrease with s.
    Evaluate the spikes at hi and the subtracted integral at lo.
    """
    check(1 <= lo <= hi and end <= L//2, "scale and support")
    check(intercept is None or intercept >= end, "nonnegative test weight")

    def weight(x):
        if x > end:
            return 0
        return 1 if intercept is None else intercept - x

    def integral(a, b):
        b = min(b, end / lo)
        if b <= a:
            return 0
        if intercept is None:
            return b - a
        return (b - a) * (intercept - lo*(a + b)/2)

    pos = sum(v*weight(hi*x) for v, x in zip(c, grid))
    neg = sum(v*integral(x, x+Q(1, H)) for v, x in zip(h, grid))
    check(pos > neg, "positive excess before scaling")
    return (pos - neg) / hi**2


def main():
    check(R % 4 == 0 and len(h) == R//2 - H and len(c) == len(h)+1, "grid")
    check(grid[-1] == L//2 and all(v >= 0 for v in c), "spikes")
    check(sum(c) == sum(h)/H, "correction has zero mass")
    # For s in (EDGE,TOP) the first change starts at x=s>EDGE.
    # h_i/s^3 <= h_i <= x-1/2 for x >= s*(1+i/H), even on
    # cells straddling 3/2. Nonnegative atoms can only help.
    check(1 < EDGE < TOP, "unchanged edge")
    check(all(0 <= v <= min(1, x-Q(1, 2)) for v, x in zip(h, grid)),
          "nonnegativity and the classical line")
    fourier_checks()
    half = Q(3, 2)
    mass = excess(EDGE, TOP, half)
    weighted = excess(EDGE, TOP, half, Q(2))
    triangle = excess(EDGE, TOP, half, half)
    check(mass > Q(3927, 10000), "half-band excess")
    check(weighted > Q(4852, 10000), "half-band weighted excess")
    check(triangle > Q(2888, 10000), "half-band triangle excess")
    mid = (EDGE + TOP)/2
    deficit = 2*min(excess(a, b, Q(2), Q(2)) for a, b in [(EDGE, mid), (mid, TOP)])
    check(deficit > Q(973, 1000), "radius-two deficit")
    print("Unchanged through 1.00006, f >= 3/2-x on [1,3/2]")
    print("Excess on [1,3/2] with weights 1, 2-x and 3/2-x respectively")
    print(mass, weighted, triangle)
    print("Radius-two loss bounded above by", 1-deficit, "< 27/1000")


if __name__ == "__main__":
    main()
```
