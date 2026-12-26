# Signed theta filters of arbitrary order

[Lean module](TwinThetaPowers.lean) · [Three-moment construction](TwinThetaBeforeAverage.md) · [Prime masks](TwinThetaGram.lean)

The source of the even-power proposal is the user's argument following [b36de0c8](https://github.com/Cnoack3/RiemannResearch/commit/b36de0c8f6d1c92cdc58f9fc2e5f9e167c497972).
All calculations below are symbolic. The finite sign comparison, binomial harmonic
expansion, quartic specialization, stationary test and triangle integral are formalized.
The distribution estimates, optimization and obstruction are paper arguments.
Strict positivity along an unbounded sequence of windows remains open.

For quick comparison let $L=\log X$. The two tests in the table use five
moments. The pointwise column uses just the partner count. The last column
requires the one-dimensional corrections of Section 7.

| Cutoff | Pointwise loss vanishes | GRH mean sign at a suitable constant | Corrected tapered mean recovers the count |
| --- | --- | --- | --- |
| Original | $H=o(X^{4/5})$ | $H\asymp X^{4/5}L^{2/5}$ | $H=o(X/L^{2/3})$ |
| Stationary | $H=o(X^{8/9})$ | $H\asymp X^{8/9}L^{2/9}$ | $H=o(X/L^{2/7})$ |

The mean calculations use $\sqrt X L^2=o(H)$. Sections 5 and 6 give a
sieve improvement and a separate minimax theorem.

## 1. A single signed source

Put $Q=18480$, $\varphi=\varphi(Q)=3840$ and fix a prime $d\equiv9239\pmod Q$.
Write $\chi_d$ for the Legendre symbol and $I=(X,2X]\cap\mathbb N$ for an integer $X>0$.
Use the actual row masks

$$
u_i=1_{\{i\ {\rm prime}\}},\qquad
v_j=1_{\{j+2\ {\rm prime},\ j+2\equiv1\bmod Q,\ \chi_d(j+2)=-1\}}.
$$

The count $C=\sum_{i\in I}u_i v_i$ detects restricted twins. A single unit $\tau\bmod B$
is used for both partners. Cancelling it makes their equality equivalent to $B\mid i-j$.
Let $\mathcal F_B$ consist of the ordered pairs in $I^2$ satisfying this condition and
$u_i v_j=1$. Put $\mathcal U_B=\{(i,j)\in\mathcal F_B:i\ne j\}$, $Y_B=|\mathcal U_B|$ and

$$
x_{ij}=\log\frac{j+2}{i+2},\qquad
M_B(s)=\sum_{\mathcal F_B}\cos(s x_{ij}),\qquad M_B(0)=C+Y_B.
$$

For $t=\gamma'-\gamma$, the harmonic $rt$ uses the $r$th power of the same
unit complex phase. No other difference of ordinates is required.

Set $\ell=\log2$, $n=2k\ge2$, $c=\cos(t\ell)$, $A=1-c>0$.
With a common cutoff $\eta\ge0$ define

$$
P(x)=(\cos(tx)-c)^n-\eta^n,\qquad D=A^n-\eta^n,\qquad S_B=\sum_{\mathcal F_B}P(x_{ij}).
$$

Before estimating anything we have the exact identity

$$
S_B=DC-L_B,\qquad
L_B=\sum_{\mathcal U_B}\left[\eta^n-(\cos(tx_{ij})-c)^n\right].
$$

For $X<2B$ and $X\le B+H$, `other_step` places the two indices exactly $B$
apart. Their smaller member lies in $(X,X+H]$ and the larger in $(X+B,2X]$.
Each first coordinate has at most one unequal partner. Thus `other_card` gives
$Y_B\le 2H$. The original `endpoint_log` and `wave_close` give the cutoff
$\eta=|t|(3H+2)/X$. Evenness and $|\cos(tx_{ij})-c|\le\eta$ give

$$
0\le L_B\le Y_B\eta^n,\qquad DC-2H\eta^n\le S_B\le DC.
$$

For $(2H+1)\eta^n<A^n$ the lower bound is positive whenever $C\ge1$.
For $C=0$ the upper bound is zero. Thus $S_B>0\iff C>0$, exactly
`corner_iff_power` since `TwinThetaGram.gap` equals $C^2$.
The implication from $S_B>0$ to $C>0$ actually requires only the off-diagonal sign.
One can also use the original `strict_details` to read this as the full
signed dyadic inequality. No absolute-value bound replaces the mixed source.

## 2. Exact harmonic coefficients

For $0\le m\le n$,

$$
a_m=(2-1_{\{m=0\}})\!
\sum_{\substack{m\le r\le n\\r\equiv m\ (2)}}
{n\choose r}(-c)^{n-r}2^{-r}{r\choose (r-m)/2}
-1_{\{m=0\}}\eta^n,\qquad
S_B=\sum_{m=0}^n a_m M_B(mt).
$$

Indeed expand first in $\cos(tx)$ and then use

$$
\cos^r y=2^{-r}\sum_{j=0}^r{r\choose j}\cos((2j-r)y)
$$

by taking real parts of $(e^{iy}+e^{-iy})^r/2^r$.
`cos_power` and `all_moments` give this exact double sum. Pairing $j$ and $r-j$
yields the displayed collected formula, with a single central term at frequency zero.
Evaluation at $x=0$ gives $\sum_m a_m=D$. For $n=4$ the result, also
formalized as `five_moments`, is

$$
\begin{aligned}
S_B={}&(3/8+3c^2+c^4-\eta^4)M_B(0)-(3c+4c^3)M_B(t)\\
 &+(1/2+3c^2)M_B(2t)-cM_B(3t)+M_B(4t)/8 .
\end{aligned}
$$

For fixed $n,t$, $1\le H=o(X)$, the absolute loss is
$O_{n,t}(H^{n+1}/X^n)$. The same bound holds for $C-S_B/D$ eventually since
$D\to A^n>0$. The original sufficient condition for $H\sim r X^{n/(n+1)}$
has leading strict test $2(3|t|)^n r^{n+1}<A^n$.
At the boundary use the exact finite inequality. In particular $H=\lfloor X^{3/4}\rfloor$
has error $O_t(X^{-1/4})$ for $n=4$.
A convenient finite sufficient test, `cost_of_scale`, is
$3(5|t|)^n H^{n+1}<A^n X^n$, obtained using $2H+1\le3H$ and $3H+2\le5H$.
For arbitrary varying $n,t$ with $0<\eta<A$ the original test is exactly

$$
n\log(A/\eta)>\log(2H+1).
$$

Take the smallest even integer strictly above this quotient after division by $\log(A/\eta)$.
This gives logarithmic order even for $H\sim\lambda X$ with
$0<\lambda<\min(1/2,A/(3|t|))$. For $H\sim X/(\log X)^b$, $b>0$,
any fixed factor above $\log X/(b\log\log X)$ suffices.

## 3. The signed loss under Dirichlet GRH

Take integer $H$ and average uniformly over the $Q$-multiples in the open interval
$(X-H,X)$, using a common $t,H$ and cutoff. Assume $H=o(X)$ and
$\sqrt X L^2=o(H)$. For fixed $n,t$ define

$$
I_s=\frac{2(1-2^{-s-1})}{(s+1)(s+2)},\quad
K=\frac{Q}{\varphi^2}=\frac{77}{61440},\quad
\kappa_{n,t}=K|t|^n\left(\frac{3^n}{2}-\sin^n(t\ell)I_n\right)>0.
$$

Then, with $R=H/X+1/H+\sqrt X L^2/H$,

$$
\begin{aligned}
\mathbb E_B Y_B
 &=\frac{K H}{2L(L+\ell)}(1+O_d(R)),\\
\mathbb E_B S_B
 &=DC-\frac{H^{n+1}}{X^n L(L+\ell)}
       \left(\kappa_{n,t}+O_{d,n,t}(R)\right).
\end{aligned}
$$

Keeping $D$ exact matters because $C$ has no assumed asymptotic.
Here $I_2=7/48$, $I_4=31/480$, $I_8=511/23040$. The quartic constant is
$K|t|^4(81/2-(31/480)\sin^4(t\ell))$.

### From two endpoints to one triangle

A contributing unequal pair determines its unique modulus $B=|i-j|$.
Write the two indices in increasing order as $X+a,2X-b$ with $a\ge1$, $b\ge0$,
$a+b<H$. Since the active right index is $-1\bmod Q$, imposing
$Q\mid B$ just requires the left prime index to be $-1\bmod Q$ as well.
Conversely those two congruences suffice. Each orientation is now a product
of endpoint measures restricted to a triangle, without any fixed-shift prime
pair asymptotic.

For a reduced class $r$ of either fixed modulus $q=Q,Qd$ use

$$
\pi(y;q,r)=\frac{\operatorname{Li}(y)}{\varphi(q)}+O_q(\sqrt y\log y)
$$

from [Lee, Corollary 1.1 (2)](https://arxiv.org/pdf/2301.13457).
On the lower end scale $a$ by $H$ and counts by $L/H$. On the upper end
scale $b$ by $H$ and counts by $(L+\ell)/H$. The left row then has
constant density $1/\varphi$, the right row $1/(2\varphi)$. Indeed the
shift by two translates the endpoint intervals, and $(d-1)/2$ of the $d-1$
reduced classes over $1\bmod Q$ have symbol $-1$ by CRT. In each case
the discrepancy on every subinterval of $[0,1]$ is

$$
O_d\left(\frac{H}{XL}+\frac1H+\frac{\sqrt X L^2}{H}\right)
$$

by differencing the two estimates and varying $1/\log y$ over the interval.
The endpoint convention can also be absorbed by $O(L/H)$ inside this bound.
For weights of bounded first derivatives on the triangle, first integrate
in one variable up to its sloping boundary, then the other. The discrepancy
times the sup norm plus total variation bounds the error by integration by
parts. The boundary contributes at most one jump per slice, and the integrated
smooth weight has bounded variation in the other variable. The endpoint masses
are bounded. The two orientation densities add to $1/\varphi^2$.
Division by $H/Q+O(1)$ completes the normalization.

Put $u=a/H$, $v=b/H$, $w=u+v/2$ and $h=H/X$. Uniformly on the triangle,

$$
\delta=\ell-|x_{ij}|=\log\frac{2(X+a+2)}{2X-b+2}
=h w+O(h^2+1/X).
$$

Thus $(\cos(tx_{ij})-c)/h=t\sin(t\ell)w+O_t(h+1/H)$ and
$\eta/h=|t|(3+2/H)$. The scaled loss tends to
$|t|^n(3^n-\sin^n(t\ell)w^n)$ with uniform error $O_{n,t}(h+1/H)$.
The triangle has area $1/2$, and direct integration gives

$$
\int_0^1\!\int_0^{1-v}(u+v/2)^s\,du\,dv
=\frac{1}{s+1}\int_0^1\big((1-v/2)^{s+1}-(v/2)^{s+1}\big)\,dv
=I_s.
$$

This is `triangle_moment` for all natural $s$. These calculations prove
both mean estimates. Dirichlet GRH is used for the endpoint theorem. RH
alone is sufficient for the separate frequency selection in Section 4.

### Critical constants and the equality case

With $H=\lfloor r X^{n/(n+1)}L^{2/(n+1)}\rfloor$, $r>0$ fixed,

$$
\mathbb E_B L_B=\kappa_{n,t}r^{n+1}\left(1-\frac{\ell}{L}+O(L^{-2})\right).
$$

All three terms of $R$, the relative rounding error and $\eta^n$ are
$o(L^{-2})$ at this scale. If $\kappa_{n,t}r^{n+1}<A^n$, the mean
separates empty windows from occupied ones with a fixed margin. At **equality**
it still separates them since for $C\ge1$ the mean is at least
$A^n\ell/L+O(L^{-2})>0$. A larger constant loses the guarantee for a
single hit. This is a threshold for the one-hit certificate, with no claim
that actual counts equal one. The symmetric choice
$r_*=(A^n/(2\kappa_{n,t}))^{1/(n+1)}$ gives a limiting margin $A^n/2$.
The quartic averaged scale is $X^{4/5}L^{2/5}$.

For growing $n$, a uniform estimate avoids applying the fixed-order
expansion outside its range. For the strict modulus interval, $a+b\le H-1$
implies $\delta\le\log(1+H/(X+1))\le H/X$, so

$$
(1-3^{-n})\eta^nY_B\le L_B\le\eta^nY_B.
$$

The estimate for $\mathbb E_B Y_B$ remains asymptotic up to $H\le X/2$
if $\sqrt X L^2=o(H)$, using the sharper density discrepancy above and
no phase Taylor expansion. Thus for $n\to\infty$ and $\rho=\eta/A<1$,

$$
\frac{\mathbb E_B L_B}{D}
=(1+o(1))\frac{K H}{2L(L+\ell)}\frac{\rho^n}{1-\rho^n}.
$$

In this regime vanishing normalized loss is equivalent to
$n\log(1/\rho)-\log H+2\log L\to+\infty$.

## 4. Sharper geometry and the same number of moments

For $i<j=i+B$ the ratio $(j+2)/(i+2)$ decreases as $i$ increases. At
$i=2X-B$ this gives

$$
0\le\delta\le\log\left(1+\frac{X-B+1}{X+1}\right)
\le\log\left(1+\frac{H+1}{X+1}\right)\le\frac{H+1}{X+1}.
$$

`short_log` proves the last bound, including the shift. In the open
average one can replace $H+1$ by $H$. Even with a generic fixed $t$,
replacing $\eta$ by $|t|(H+1)/(X+1)$ changes $3^n/2$ to $1/2$ in
$\kappa_{n,t}$. Taylor's bound also permits
$\eta=|t\sin(t\ell)|\Delta+t^2\Delta^2/2$, with $\Delta$ any valid upper
bound on $\delta$. For fixed nonstationary $t$ and $\Delta\sim H/X$ this
gives the leading constant $K|t\sin(t\ell)|^n(1/2-I_n)$.

### Stationary frequency

Take $t_0=\pi/\ell$, $c=-1$. Then

$$
0\le\cos(t_0 x_{ij})+1=1-\cos(t_0\delta)
\le \frac{t_0^2}{2}\left(\frac{H+1}{X+1}\right)^2=:\eta_0.
$$

This **changes the cutoff**. Keeping the old linear cutoff would retain
its loss. Theorems `flat_close` and `flat_iff` give the new comparison with
$D_0=2^n-\eta_0^n$. At fixed $n$ the worst-case error is
$O_n(H^{2n+1}/X^{2n})$. For the mean, division of the wave difference by
$h^2$ gives $t_0^2w^2/2+O(h+1/H)$, so

$$
\mathbb E_B S_B=D_0 C-
\frac{H^{2n+1}}{X^{2n} L(L+\ell)}
\left(\kappa_n^{\rm flat}+O_{d,n}(R)\right),\qquad
\kappa_n^{\rm flat}=K(t_0^2/2)^n(1/2-I_{2n}).
$$

The critical and equality cases above apply with the loss exponent $2n$,
constant $\kappa_n^{\rm flat}$ and limiting diagonal $2^n$. Five moments
now reach every power below $8/9$ pointwise and the averaged scale
$X^{8/9}L^{2/9}$. At $H=\lfloor X^{3/4}\rfloor$ the pointwise loss is
$O(X^{-5/4})$.

The exact $t_0$ is a free frequency. Under RH one can instead use an
actual **moving** difference $t_X$ with $|t_X-t_0|\le h^2$.
The Riemann–von Mangoldt formula and
[Carneiro–Chandee–Milinovich, Theorem 2](https://arxiv.org/pdf/1309.1526)
give $S(T)=O(\log T/\log\log T)$ for the argument term, hence every
sufficiently high interval of any fixed positive length contains an ordinate.
For each $X$ first fix the tolerance, then take an ordinate $\gamma$
sufficiently high and a second one in the interval centered at $\gamma+t_0$
of radius $h^2$. Use $c_X=\cos(t_X\ell)$ and the Taylor cutoff above with
$\Delta=(H+1)/(X+1)$. Since $\sin(t_X\ell)=O(h^2)$, the scaled cutoff
and wave have the same leading terms and the same error order. Retain the
actual diagonal $(1-c_X)^n-\eta_X^n$. This gives no small height bound
and does not posit an exact zero spacing $\pi/\ell$.

### Tuning inside the even-power family

For the strict endpoint average take $\Delta=\log(1+H/(X+1))$,
$t_X=\pi/(\ell-\lambda\Delta)+O(\Delta^2)$ with $0\le\lambda\le1/2$,
$c_X=\cos(t_X\ell)$, and use the exact supremum cutoff over
$0\le\delta\le\Delta$. With $z=\delta/\Delta$,

$$
\cos(t_X(\ell-\delta))-c_X
=\frac{t_0^2\Delta^2}{2}(z^2-2\lambda z)+O(\Delta^3).
$$

The absolute extremum of the quadratic is
$b_\lambda=\max(\lambda^2,1-2\lambda)$, minimized at $\lambda=\sqrt2-1$,
where it equals $3-2\sqrt2$. This optimizes the leading **uniform cutoff**
within this tuning. The mean constant, which involves the entire profile, is

$$
K(t_0^2/2)^n\left[\frac{b_\lambda^n}{2}-
\sum_{j=0}^n{n\choose j}(-2\lambda)^{n-j}I_{n+j}\right].
$$

This follows by expanding $(w^2-2\lambda w)^n$ in Section 3.
The same RH frequency selection works with this moving target.

## 5. Uniform arithmetic improvement without GRH

One can improve on $Y_B\le 2H$ in power-size windows. Assume $X/2<B<X$,
$X-B\le H\le X/2$ and $\log H\asymp\log X$. In the first orientation
the two actual primes differ by $B+2$, in the other by $B-2$. In each case
their smaller member lies in a translated interval of length at most $H$.
Dropping all extra restrictions,

$$
Y_B\ll\frac{H}{(\log H)^2}
\sum_{D'\in\{B-2,B+2\}}
\prod_{\substack{p\mid D'\\p>2}}\frac{p-1}{p-2}
\ll\frac{H\log\log X}{(\log H)^2}.
$$

For completeness take $R_0=\sqrt H$, $z=H^{1/16}$. For each odd prime $p\le z$
the two forms exclude $\omega_p=2-1_{\{p\mid D'\}}$ classes, since both
prime values exceed $z$. Apply the multiplicative large sieve to the
indicator of surviving pairs
([Kedlaya, *Analytic Number Theory*, Theorem 18.4](https://kskedlaya.org/ant/chapter-18.html)).
The numerator is at most $H+R_0^2$. The denominator is bounded below by
the sum of $\prod_{p\mid q}\omega_p/(p-\omega_p)$ over squarefree
$q\le R_0$ supported on those odd primes. Normalize the unrestricted
product sum to a probability. Prime inclusion has probability $\omega_p/p$,
so the expected $\log q$ is at most $2\log z+O(1)$ by Mertens' estimates.
At least half the product mass is below $R_0$ for large $H$. The full
product is

$$
\prod_{2<p\le z}\frac p{p-2}
\prod_{\substack{2<p\le z\\p\mid D'}}\frac{p-2}{p-1}.
$$

The first factor is $\gg\log^2 H$ by Mertens. For the reciprocal of the
second, the product up to $\log X$ is $O(\log\log X)$ by comparison to
$\prod(1-1/p)^{-1}$ with a convergent correction. Larger prime divisors
number $O(\log X/\log\log X)$, each contributing $1+O(1/\log X)$.
This proves the claim. The Mertens estimates also follow by partial summation
from the classical prime number theorem with its standard error term.
See also [Kedlaya, Chapter 2](https://kskedlaya.org/ant/chapter-2.html).

For $s=n$ in the original test or $s=2n$ in the stationary test,
the uniform absolute loss therefore tends to zero for

$$
H=o\left((X^s L^2/\log\log X)^{1/(s+1)}\right).
$$

For smaller subpower windows the elementary bound already suffices.
There is also an unconditional mean upper bound $O(H/\log^2 H)$ for $Y_B$
on the open interval. Enlarge the triangle to the square and apply the
one-form version of the preceding sieve separately to each endpoint,
then divide by $H/Q+O(1)$. Thus $H=o((X^s L^2)^{1/(s+1)})$ suffices
on average in the power range without using GRH. The explicit leading
constants in Section 3 used GRH.

## 6. The optimal uniform polynomial on a continuous interval

The following statement specifies what can be optimized if we keep one
frequency and $n+1$ harmonics but allow a different polynomial. It applies
to a whole interval of angles. Arithmetic discreteness can allow more.

Suppose all unequal $|x|$ lie in $[a,b]$ with $0<a<b$. Put

$$
t_*=\frac{2\pi}{a+b},\quad
\beta=1-\cos\left(\frac{\pi(b-a)}{a+b}\right),\quad
z(x)=\frac{2(1+\cos(t_*x))}{\beta}-1,\quad z_0=\frac4\beta-1.
$$

Let $T_n(\cos y)=\cos(ny)$ be the Chebyshev polynomial. Define

$$
F(x)=\frac{T_n(z(x))-1}{T_n(z_0)-1},\qquad E_n=\frac2{T_n(z_0)-1}.
$$

It is a cosine polynomial of degree $n$ in $t_*x$. The image of the interval
under $z$ is $[-1,1]$, so $F(0)=1$ and $-E_n\le F(x)\le0$ there.
For any upper bound $Y$ on the unequal count the precise uniform certificate is

$$
T_n(z_0)>1+2Y
\quad\Longleftrightarrow\quad
n>\frac{\operatorname{arcosh}(1+2Y)}{\operatorname{arcosh}z_0}.
$$

In particular use $Y=2H$ in the endpoint regime.

### Proof of optimality in this class

Fix a frequency $t\ne0$ with cosine image $[l,u]$, $u<1$. If $u=1$,
the diagonal and a point of the interval are indistinguishable.
For a polynomial $P$ of degree at most $n$ with $P(1)=1$ and
$-E\le P\le0$ on $[l,u]$, rescale this interval to $[-1,1]$.
Then $1+2P/E$ is bounded by one in absolute value and has exterior value
$1+2/E$ at $Z=(2-u-l)/(u-l)$. By the Chebyshev extremal theorem this
is at most $T_n(Z)$
([Bos, Ma’u and Waldron, Proposition 2.1](https://www.math.auckland.ac.nz/~waldron/Preprints/Extremal-growth/BosMauWaldron1.pdf)).
Indeed, if a larger value occurred, scaling that polynomial down to match
$T_n$ at $Z$ gives a difference changing sign at every two consecutive
Chebyshev extrema, plus a further root at $Z$. This contradicts the degree.
The bound is attained by the affine rescaling used in $F$.

Now $Z=(1+R^2)/(1-R^2)$ where $R$ is the ratio of the minimum and maximum
of $|\sin y|$ over $[va,vb]$ with $v=|t|/2$.
For $v\le\pi/(a+b)$ before reaching the first maximum, the ratio
$\sin(va)/\sin(vb)$ increases because $y\cot y$ decreases on $(0,\pi)$.
After reaching the maximum and until $v=\pi/(a+b)$, the ratio
is $\sin(va)$ and increases. For $v\ge\pi/(a+b)$ an interval avoiding
sine zeros has length $v(b-a)<\pi$. If it straddles a maximum, one
endpoint is at least half that length from the maximum, giving
$R\le\cos(v(b-a)/2)$. On a monotone branch the sine subtraction formula
gives the stronger $R\le\cos(v(b-a))$ by reflection if necessary.
The centered first interval attains the largest ratio, proving the claim.

### Consequences

For the strict endpoint range set $b=\ell$, $a=b-\log(1+H/(X+1))$.
For fixed $n$, $H\to\infty$ and $H=o(X)$,

$$
E_n\sim4\left(\frac{\pi^2}{64\ell^2}\right)^n(H/X)^{2n}.
$$

Thus the stationary test already attains the best **power** of the error
in this continuum class. The minimax polynomial improves its constant.
The GRH mean normalized loss for $F$ is

$$
C-\mathbb E_B\sum_{\mathcal F_B}F(x_{ij})
\sim 2K\left(\frac{\pi^2}{64\ell^2}\right)^n J_n
\frac{H^{2n+1}}{X^{2n}L^2},\qquad
J_n=\frac12+\frac1{4n^2-1}-\frac1{2(n^2-1)} \quad(n\ge2\text{ even}).
$$

In fact $z(x_{ij})\to 2(1-2w)^2-1$ uniformly in the scaled triangle.
The area density of $w$ is $2\min(w,1-w)$ by slicing at fixed $w$.
Consequently $y=|1-2w|$ has area density $1-y$ and $T_n(z)$ tends
to $T_{2n}(y)$. The integral
$\int_0^1(1-y)(1-T_{2n}(y))\,dy$ equals $J_n$ by $y=\cos\theta$
and product-to-sum. Finally $T_n(z_0)\sim(2z_0)^n/2$ gives the prefactor.

All $H\le X/2$ are covered with degree $O(\log X)$. This also follows
within the original power family with a sharpened exact cutoff at $t_0$,
since $\eta=1-\cos(t_0\log(1+H/(X+1)))$ is bounded strictly below 2.
For **any** integer $1\le B<X$ one may instead take

$$
a=\log\frac{2X+2}{2X+2-B},\quad b=\ell,\quad
Y=X\left\lfloor\frac{X-1}{B}\right\rfloor .
$$

Indeed the two indices differ by at least $B$, and each residue class
contains at most $1+\lfloor(X-1)/B\rfloor$ indices. If $B=o(X)$,
$\operatorname{arcosh}z_0\sim2\pi a/b$, so degree
$O((X/B)\log X)$ suffices. This includes $O(\log^4 X)$ for
$B\asymp X/\log^3 X$. For $B\ge X$ there are no unequal pairs.
The displayed optimum uses free real frequencies. With strict slack the
fixed-frequency construction persists for sufficiently close actual
ordinate differences by continuity, recomputing $l,u,Z$ for that frequency.

These statements optimize an interval guarantee. For a finite set of angles
one could even multiply $(s-\cos(tx_{ij}))^2/(1-\cos(tx_{ij}))^2$
over distinct unequal cosine values for a frequency avoiding collisions
with 1, and evaluate at $s=\cos(tx)$. The result vanishes at every
unequal angle and equals one at the diagonal. It may require very high
degree and the resulting sum is exactly the original unknown count.

## 7. Wider windows for a corrected statistic

There is a different gain if one allows a known correction to the signed
mean. The thresholds in Sections 3 and 4 concern the sign of the mean
itself. Here the test is whether a **corrected** quantity exceeds $D/2$.
Take $s=n$ for the original cutoff and $s=2n$ for the stationary one,
with $n,t$ fixed as appropriate. Assume $\sqrt X L^2=o(H)$, $H=o(X)$.

Use unnormalized counting measures $\mu,\nu$ on $[0,1]$ for the lower
and upper ends in each orientation, with the progression restrictions
of Section 3. Define their continuous counterparts $\mu_0,\nu_0$ using
the following densities, where $y=X+Hu$ or $2X-Hv$ at the respective end,

$$
\frac{H}{\varphi\log y}\quad\text{for the left mask},\qquad
\frac{H}{2\varphi\log(y+2)}\quad\text{for the right mask}.
$$

Write $\epsilon=\mu-\mu_0$, $\xi=\nu-\nu_0$. Every interval discrepancy
is $O_d(\sqrt X L)$ by GRH. All four positive measures have mass $O_d(H/L)$.
The loss kernel on the square is

$$
W(u,v)=\eta^n-\left(\cos\left(t\log\frac{2X-Hv+2}{X+Hu+2}\right)-c\right)^n.
$$

Here $\eta$ is the relevant cutoff. The sup norms of $W,W_u,W_v,W_{uv}$
are $O_{n,t}(h^s)$, $h=H/X$. The log displacement is $O(h)$ with
first derivatives $O(h)$ and zero mixed derivative. For the stationary
choice the cosine difference and each of its indicated derivatives
are $O(h^2)$ by the sine factor or the product of two derivatives.
The product rule gives the assertion.

For the ordinary mean let $N$ be the exact number of moduli, and put

$$
J_0=\frac{1}{N}\sum_{\rm orientations}
\int_{u+v<1}W(u,v)\,d\mu_0(u)\,d\nu_0(v).
$$

Expand the measure difference as $\epsilon\otimes\nu+\mu_0\otimes\xi$.
Each section of the triangle-truncated kernel has variation $O(h^s)$,
including the jump. Integrate first against the discrepancy and then
against the positive measure. Since $N\asymp H$, this proves

$$
\mathbb E_B S_B+J_0=DC+O_{d,n,t}(\sqrt X\,h^s).
$$

It recovers $C$ by nearest-integer rounding after division by $D$ for
$H=o(X^{1-1/(2s)})$. This uses the full integral with both logarithms.
Replacing it by a leading equivalent when it is large would be unjustified.

For an even wider corrected test, weight each modulus by
$g((X-B)/H)$, where $g(r)=(1-r)_+^2$ on $r\ge0$. Denote its normalizer by
$N_g\sim H/(3Q)$ and its weighted mean by $\mathbb E_g$.
Put $V(u,v)=g(u+v)W(u,v)$. Use only the continuous term and the two
terms linear in marginal discrepancies,

$$
J_1=\frac{1}{N_g}\sum_{\rm orientations}
\int_{[0,1]^2} V\,d(\mu\otimes\nu_0+\mu_0\otimes\nu-\mu_0\otimes\nu_0).
$$

The discrete inputs to this correction are one-dimensional sums. The exact
remainder in $\mathbb E_g S_B+J_1-DC$ is
$-N_g^{-1}\sum\int V\,d(\epsilon\otimes\xi)$.
The kernel vanishes on the top and right edges. Its first derivatives
are continuous across the sloping boundary, with bounded piecewise mixed
derivative of size $O(h^s)$. Hence
$V(u,v)=\int_u^1\int_v^1 V_{ab}(a,b)\,db\,da$ by two integrations.
Fubini bounds the remainder using the two cumulative discrepancies, giving

$$
\mathbb E_g S_B+J_1=DC+O_{d,n,t}(L^2 h^{s-1}).
$$

Thus $H=o(X/L^{2/(s-1)})$ suffices for rounding. For five stationary
moments this is $H=o(X/L^{2/7})$. Both corrections improve recovery
of the integer. Neither supplies a positive lower bound for that integer.

## 8. The remaining sign and a limitation of marginal information

At $r=r_*$ of Section 3 the precise missing condition is

$$
\limsup_{X\to\infty}\left(
\sum_{m=0}^n a_m\,\mathbb E_B M_B(mt)+\frac{A^n}{2}
\right)>0 .
$$

Here $X$ runs through positive integers and $H$ has the symmetric scale of Section 3.
In fact the expression is $DC+o(1)$ there. It tends to zero along empty
windows and is at least $A^n-o(1)$ along occupied windows. Therefore this
condition is equivalent to unbounded **restricted** hits, which suffice
for ordinary twin infinitude. A non-strict bound of zero for the limsup
does not suffice. The uncorrected mean is negative on every sufficiently
large empty window. Its negative main term can tend to zero without ever
changing sign.

### A symbolic obstruction

One can even construct a single set $\mathcal A$ with no pair at distance
two and, simultaneously for every fixed $q$ and reduced $r$,

$$
\#\{a\in\mathcal A:a\le x,\ a\equiv r\bmod q\}
=\frac{\operatorname{Li}(x)}{\varphi(q)}+O_q(\log x).
$$

For sufficiently large $j$, partition the integers into blocks beginning at
$Y_j=\lceil\exp(2^j)\rceil$ and ending just before $Y_{j+1}$.
Take $M_j$ to be the largest value of $\operatorname{lcm}(1,\ldots,r)$
not exceeding $2^j$. It is eventually divisible by every fixed modulus,
including 6. Discard the first two integers of each block to separate blocks.
Keep candidates coprime to $M=M_j$ subject to the following rule.

* For $a\equiv-1\bmod6$ require $\lfloor(a+1)/M\rfloor$ even.
* For $a\equiv1\bmod6$ require $\lfloor(a-1)/M\rfloor$ odd.

Any possible pair would start at $-1\bmod6$ and end at $1\bmod6$.
The two floors at its common midpoint agree, making the pair impossible.
Each reduced class modulo $M$ has exactly one allowed progression of step $2M$.
Put $f(x)=\operatorname{Li}(x)/\varphi(M)$ on the block, extending slightly
to its left. Select an allowed candidate $a$ when
$\lfloor f(a)\rfloor>\lfloor f(a-2M)\rfloor$. The increment in $f$ is
at most $2M/(\varphi(M)\log(Y_j-2M))=o(1)$ since $M\le2^j$ and
$\varphi(M)\to\infty$. Thus each floor difference is zero or one.
Telescoping along the progression gives the desired logarithmic integral
increment divided by $\varphi(M)$, up to $O(1)$ per class, uniformly on
every block prefix. The missing initial and final fragments have length
at most $2M+2$ and cost $O(1)$ as well.

For fixed $q$, eventually $q\mid M_j$. Each reduced class of $q$ has
$\varphi(M_j)/\varphi(q)$ reduced lifts. Sum the prefix errors over
lifts and blocks through index $j$ to get $O_q(\sum_{i\le j}2^i)=O_q(\log x)$.

Replacing both prime indicators by this one set preserves the marginal
estimates used in Section 3 and all their fixed-order averaged constants.
The model has $C=0$ identically. This proves that those endpoint estimates
and filter identities alone cannot force the sign. It says nothing about
logical independence from GRH or about estimates using additional
multiplicative information specific to the primes.
