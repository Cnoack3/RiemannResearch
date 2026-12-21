# Opposite logarithmic terms in the original two phases

This paper supplement to [the parity reduction](FMZShiftTwoLabels.md) keeps the **original**
sinc-squared detector. We assume RH and use the notation there. No twin lower
bound, simplicity or pair correlation input is used.

For $\epsilon=\pm1$ write

$$
O_X^\epsilon=\frac2X\sum_{n\in I}\sum_{i\ne j}
\frac{w_iw_j}{\sqrt{n(n+2)}}\cos(\gamma_i\lambda_n+\epsilon\gamma_j\lambda_{n+2}),
\qquad w_i=\operatorname{sinc}^2(\gamma_i/(2H)).
$$

The following asymptotics show why one should keep both signs.

$$
 O_X^-=\kappa\log X+O(1),\qquad O_X^+=-\kappa\log X+O(1),\qquad
 \kappa=\int_{1/2}^1\sum_{j\in\mathbb Z} D_r(j)D_r(j-2)\,dr>0.0017.
$$

The series converges absolutely. The constants in the bounded errors are not
sharp enough for the target. The proof gives a cancellation of two unbounded
terms independently of any two-prime asymptotic.

## 1. One-sided transforms

Write $A_n=a_n+i b_n=2n^{-1/2}\sum_i w_i e^{i\gamma_i\lambda_n}$.
Here $a_n=D_n$ in the linked note. To avoid ambiguity the functions
$D_r(j)$ below are indexed by a real variable $1/2\le r\le1$.
Let $f_2(u)=(1-|u|)_+$, $p(u)=u\log|u|$ with $p(0)=0$, and set

$$
J_2(u)=\frac{p(u+1)-2p(u)+p(u-1)}{\pi},\qquad
D_r(j)=\frac1r J_2(1-r-j/r).
$$

The positive-sign Fourier integral of $1_{t>0}\operatorname{sinc}^2(t/(2H))$
at $v$ is $\pi H[f_2(Hv)+iJ_2(Hv)]$. Indeed add an exponential damping factor,
use the characteristic function of $f_2$ and let the damping decrease to zero.
The imaginary part is $H$ times the principal value integral of $f_2(y)/(Hv-y)$.
Direct integration gives the displayed expression.

Let $g$ be real even Schwartz with angular Fourier transform supported in
$[-1,1]$ and equal to one near 0. Convolve the one-sided height weight with $g$.
The change in its zero sum is $O(L)$ by unit-interval zero counting and integration
against the total variation of the height weight. More explicitly, translating the
weight by $v$ costs at most $O((1+|v|)(L+\log(2+|v|)))$ by summing the variation
over intervals of length $|v|$. Integrate against $|g(v)|$. Extending the original
sum beyond $T$ also costs $O(L)$ by decay.

Apply [Guinand–Weil, Lemma 4](https://arxiv.org/pdf/2403.17803#page=5) to this
convolution times $e^{i\lambda_n t}$. It is analytic on fixed horizontal strips and
decays quadratically. Its transform has positive compact support. Fourier inversion
at $-i/2$ cancels the corresponding pole against the continuum prime integral with
$d\psi(y)$ replaced by $dy$. The other pole is $O(X^{-1/2})$ and one integration by
parts against the oscillation bounds the gamma term by $O(L)$ using the same
variation estimate and the $O((1+|t|)^{-1})$ bound on the gamma-density derivative.
For $E=\psi-\mathrm{id}$ this yields

$$
 b_n=-\int B_n(y)\,dE(y)+O(L/\sqrt X),\quad
 B_n(y)=\frac{H}{\sqrt{ny}}\widehat g(\lambda_n-\log y)
 J_2(H(\lambda_n-\log y)).
$$

## 2. Retaining polylogarithmic offsets

Let $M=\lfloor L^5\rfloor$ and take a fixed even smooth cutoff $\theta$ equal to one
on $[-1,1]$ and zero outside $[-2,2]$. In the root mean square over the starting
integers we have

$$
 b_n=-\sum_j\theta(j/M) D_{n/H}(j)\Lambda(n+j)
 +O_{\rm rms}(L/\sqrt M+M^3L^2/\sqrt X).
$$

The kernels are defined by the same formula slightly beyond the indicated r interval when needed for the first and last rows. Those rows may also be dropped in the product estimate by the short-sum bound. For the tail set $v=H\log(y/n)$. The derivative in $v$ of
$(1-\theta((y-n)/M))B_n(y)$ is bounded by $C|v|^{-2}$ on $|v|\gg M$,
and zero elsewhere, by the large-argument estimates on $J_2$ and $J_2'$.
Integration by parts against $E(ne^{v/H})-E(n)$ and Minkowski now give
$O_{\rm rms}(L/\sqrt M)$. In detail, for $|v|\ll H$ this increment has rms
$\ll L\sqrt{1+|v|}$. Use the relative-increment proof in §3 of the linked note
on scale $X$, with coefficients bounded by $O(\min(|v|/H,(1+|\gamma|)^{-1}))$
and move from integer $n$ to $y\in[n,n+1]$ with pointwise loss $O(L)$.
For $|v|<1$ the unit-interval trivial bound suffices.

On the central support Taylor expansion and the $O(\delta\log(2/\delta))$
modulus of continuity of $J_2$ give the claimed approximation to the discrete
part. For the continuum term use
$\int \theta(t/M)D_r(t)\,dt=O(1/M)$.
The kernel is odd about $r(1-r)$, so shifting the cutoff to this center costs
$O(1/M)$ by the derivative bound on $\theta$ and $D_r(t)=O(1/|t|)$ at its edges.
The central Taylor error is absorbed by the displayed rms error.

## 3. Signed convolution and the bounded error

Put $a_r(k)=\theta(k/M)D_r(k)$ and $C_r(s)=\sum_k a_r(k)a_r(k+s)$.
All estimates below are uniform for $1/2\le r\le1$.

$$
 |C_r(s)|\ll\frac{\log(2+|s|)}{1+s^2}+\frac1M,\qquad C_r(s)=0\quad(|s|>4M).
$$

For a proof split $a_r=U+V$ where $U(k)=-\theta(k/M)/(\pi k)$ for $k\ne0$,
$U(0)=0$. Then $U$ is odd and $V(k)=O((1+k^2)^{-1})$ by the expansion
of $J_2$. The $V,V$ convolution is $O((1+s^2)^{-1})$. For $s>0$ the two
mixed terms sum to $\sum_k V(k)(U(k+s)+U(k-s))$. In $|k|\le s/2$ the bracket
is $O(|k|/s^2)$ by oddness and differentiation. For $|k|>s/2$, split at $2s$
and sum absolutely to get $O(\log(2+s)/s^2)$. Partial fractions give

$$
\pi^2\sum_k U(k)U(k+s)=\frac{2\theta(s/M)}{s^2}
 +\frac1s\sum_{k\ne0}\frac{\theta(k/M)}k
 [\theta((k+s)/M)-\theta((k-s)/M)].
$$

For $s\le M/2$ the bracket vanishes on $|k|\le M/2$ and is $O(s/M)$ elsewhere.
For larger $s$ it is $O(|k|/M)$ by evenness. The remaining term is $O(1/M)$
in either case. At zero use the uniform square-sum bound.

To expand the product of the two short sums first change variables to $m=n+k$.
The shift in the second prime is $2+s$, where $s=j-k$. Removing $O(M)$ endpoint
rows and replacing $n/H,(n+2)/H$ by $m/H$ costs $o(1)$ even by crude polylogarithmic
bounds and the modulus of $J_2$. The result before the rms errors is

$$
 \sum_{|s|\le4M}\frac1X\sum_{m\in I}C_{m/H}(s)\Lambda(m)\Lambda(m+2+s)+o(1).
$$

For $h\ne0$ use
$\sum_{m\in I}\Lambda(m)\Lambda(m+h)\ll X\,\mathfrak g(|h|)$,
$\mathfrak g(h)=\prod_{p\mid h,p>2}(p-1)/(p-2)$, uniformly for $|h|\le 4M+2$.
This follows by sieving two excluded residue classes, one for primes dividing
the shift, with proper powers bounded trivially. See [Tao–Teräväinen, Lemma 3.2](https://arxiv.org/pdf/2109.06291#page=12)
for the unconditional upper sieve. Expanding over divisors gives
$\sum_{h\le V}\mathfrak g(h)\ll V$. Thus all $s\ne-2$ contribute $O(1)$ in total.

At $s=-2$ use the prime number theorem by parts. The truncation of the
infinite coefficient costs $O(1/M)$ uniformly. The truncated coefficient has
at most polylogarithmic variation by the log cusps of $J_2$.
Since $\sum_{m\le y}\Lambda(m)^2=y\log y-y+O(\sqrt y\log^3 y)$ under RH, this
term equals $2\kappa\log X+O(1)$. The same expansion at shift zero bounds the
squared norm of the approximating short sum by $O(L)$, so Cauchy–Schwarz
makes its rms errors $o(1)$ in the product. Therefore
$X^{-1}\sum b_n b_{n+2}=2\kappa\log X+O(1)$.
The real product has mean $O(1)$ by the one-point formula and upper sieve at
shift two. The two phases with all labels are $(a_na_{n+2}\mp b_nb_{n+2})/2$
averaged over the block. Their same-index parts separately cost $O(1)$
by §3 of the linked note. Subtraction proves the asserted asymptotics.

## 4. A reproducible positivity check

The maximum of $|J_2|$ is below $0.6$ and its total variation is below $2.4$,
by $\pi J_2'(x)=\log|1-x^{-2}|$ away from the cusps and evaluation at $1/\sqrt2$.
For each integer $k$, $1-r-k/r$ is monotone on $[1/2,1]$.
Consequently $|D_r(k)|\le1.2$, its variation is at most $5.4$, and the
variation of a product is below $13$. For the five terms $-1\le k\le3$
a midpoint sum on $N=10^4$ equal cells has error at most $65/(4N)$.
The midpoint integral of these five terms is in $(-0.03882,-0.03881)$.
For the remaining paired terms $k=-m,2+m$, $m\ge2$, both products are positive.
Jensen's inequality applied to the symmetric triangular density gives
$|J_2(z)|\ge1/(\pi|z|)$ for $|z|>1$. Apply convexity of $1/(y(y+2))$
at $y=m\pm r(1-r)$ to obtain a combined lower bound
$2/(\pi^2m(m+2))$. Their integrated sum is at least $5/(12\pi^2)$.
This proves $\kappa>0.0017$.

Here is integer arithmetic for the five-term check, independent of any zero data.
It evaluates $\pi^2$ times the midpoint integral. For $1\le z\le2$ use the first
20 odd powers of $(z-1)/(z+1)$ for $\log z$. The omitted tail is bounded by
$2(1/3)^{41}/(41(1-1/9))<10^{-20}$. All nonzero rational arguments below are
between $2^{-40}$ and $2^{4}$ in modulus. Each truncated series has rounding
error below $10^{-25}$ by summing the floor errors at scale $10^{30}$.
The resulting integral error is below $10^{-12}$ even after products.
Divide by $\pi^2$ using $3.14159265<\pi<3.14159266$.

```python
from fractions import Fraction as F
Q=10**30
def logpart(a,b):
    t=(a-b)*Q//(a+b)
    z=t*t//Q
    v=t
    res=0
    for j in range(20):
        res+=v//(2*j+1)
        v=v*z//Q
    return 2*res
logtwo=logpart(2,1)
def xlog(y):
    if not y: return 0
    a,b=abs(y.numerator),y.denominator
    e=0
    while a < b: a*=2; e-=1
    while a>=2*b: b*=2; e+=1
    return (e*logtwo+logpart(a,b))*y.numerator//y.denominator
def D(r,j):
    z=1-r-j/r
    return (xlog(z+1)-2*xlog(z)+xlog(z-1))*r.denominator//r.numerator
N=10000
s=0
for i in range(N):
    r=F(2*N+2*i+1,4*N)
    d={j:D(r,j) for j in range(-3,4)}
    s+=sum(d[k]*d[k-2] for k in range(-1,4))
assert -38308*2*N*Q*Q < 100000*s < -38307*2*N*Q*Q
print(s)
```
