# A prime-side upper bound for the Gaussian multiplicity excess

We fix **time one** and assume RH. The extra ERH hypothesis is available
but the bounds proved here only need RH. Write $m_\gamma$ for the order at
$1/2+i\gamma$, using each distinct ordinate once. Our normalization is

$$
E(1)=\sum_{\gamma>0}m_\gamma(m_\gamma-1)e^{-\gamma^2}.
$$

The first result is an upper bound by an absolutely convergent prime
expression. The second is a finite ordinary-prime test at mesh spacing
of order $n^{-1/2}$. The outstanding problem is a uniform upper estimate
on those tests. Neither a density result nor a finite height check resolves it.

## 1. Rows computed to the right of one

Put $s=1/2+a+iy$, $a>1/2$, and set

$$
P(a,y)=a\Re\left(\frac1s+\frac1{s-1}-\frac{\log\pi}2+
 \frac12\psi(s/2)-\sum_{k\ge2}\frac{\Lambda(k)}{k^s}\right).
$$

Here $\psi$ is the digamma function. The
[von Mangoldt identity](https://dlmf.nist.gov/27.4.E12) gives
$P=a\Re(\xi'/\xi)(s)$. The real logarithmic derivative formula and RH give

$$
P(a,y)=\sum_{\gamma}m_\gamma K_a(y-\gamma),
\qquad K_a(d)=\frac{a^2}{a^2+d^2}.
$$

This formula includes both signs and the full multiplicities. In Lean
the right side follows from the project's reflected contour formula
in [ZeroFree.lean](RH/WeilExplicitFormula/XiPrime/ExplicitFormula/ZeroFree.lean).

For $j\ge1$ use $b_j=1+1/(j+1)$ and start at $R_0(a,y)=P(a,y)$.
Compute recursively, with $a<b_j$ at the indicated step,

$$
R_j(a,y)=\frac{b_j^2R_{j-1}(a,y)-a^2 R_{j-1}(b_j,y)}{b_j^2-a^2}.
$$

We use $R_n(y)=R_n(1,y)$. Every evaluation of $P$ here has $\Re s\ge3/2$.
The elementary divided difference of $K_a$ and $K_b$ is $K_a K_b$ with
exactly the coefficients above. Hence

$$
R_n(y)=\sum_\gamma m_\gamma J_n(y-\gamma),\qquad
J_n(d)=K_1(d)\prod_{j=1}^n K_{b_j}(d).
$$

In particular $R_n$ decreases pointwise. Since $J_n(0)=1$ and
$J_n(d)\le K_1(d)(4/(4+d^2))^n$, summable domination gives

$$
\lim_n R_n(y)=\begin{cases}m_y& y\text{ is an ordinate},\\0&\text{otherwise}.\end{cases}
$$

Thus $E(1)\le0$ is equivalent under RH to
$\forall y\in\mathbb R\,\exists n,\ R_n(y)<2$.
There is no zero-spacing premise. The signed subtraction in the recurrence
can be ill-conditioned numerically. The identities are exact.

## 2. An upper bound at fixed time

Suppose every positive ordinate through $H$ is simple. For every $n\ge0$
and real $b$ satisfying $2(n+1)\le H+b$,

$$
0\le E(1)\le e^{b^2-H^2} R_n(H)^2. \tag{1}
$$

Indeed for $d=\gamma-H>0$ each factor is at least $e^{-2d}$ because
$1+d^2\le(1+d)^2\le e^{2d}$. Completing the square gives
$-(H+d)^2\le b^2-H^2-4(n+1)d$. Write $v_\gamma=m_\gamma J_n(H-\gamma)$
and $B=e^{b^2-H^2}$. The precise surplus in (1) is

$$
\begin{aligned}
BR_n(H)^2-E(1)
={}&B\sum_{\gamma\ne\eta}v_\gamma v_\eta
 +B\sum_{\gamma\le H}v_\gamma^2\\
 &+\sum_{\gamma>H}\left[
 m_\gamma^2(BJ_n(H-\gamma)^2-e^{-\gamma^2})+
 m_\gamma e^{-\gamma^2}\right]
\end{aligned}
$$

for $H\ge0$. The first sum is ordered and includes both signs. Each
summand is nonnegative. In particular $H=0,n=0,b=2$ needs no known simple
zeros and proves convergence. For $H\ge2$ one may take $n=0,b=0$.

A purely prime-side sufficient condition for the finite-height premise is a
cover of $(0,H]$ by intervals $|x-y|\le1/(2\sqrt{n+1})$ with
$R_n(y)<3/2$ at their centers. Indeed
$J_n(d)\ge 1-(n+1)d^2$ in these intervals. A double zero forces
$R_n(y)\ge3/2$. Thus such a cover gives $E(1)\le e^{-H^2}P(1,H)^2$.
The unbounded-height cover is the open part.

### Numerical size from a published finite theorem

[Platt and Trudgian, Bull. London Math. Soc. 53 (2021), 792–797](https://doi.org/10.1112/blms.12460)
certify simplicity through $H=3\cdot10^{12}$. This is an external input.
One can bound $P(1,H)<17$ without numerical evaluation of oscillatory sums.

* The two rational terms contribute less than $0.01$ in absolute value,
  and $-\tfrac12\log\pi<-1/2$.
* The absolute prime sum is $-\zeta'(3/2)/\zeta(3/2)\le (4+1/4)/2$.
  Indeed $\zeta(3/2)\ge2$, and the positive unimodal function
  $(\log u)u^{-3/2}$ has integral $4$ over $[1,\infty)$ and maximum
  $2/(3e)<1/4$. Its sum is at most its integral plus its maximum, by
  counting points in the interval superlevel sets.
* For $x=3/4$, $v=H/2$, the
  [digamma series](https://dlmf.nist.gov/5.7.E6) gives
  $\Re\psi(x+iv)-\psi(x)=\sum_{k\ge0} v^2/((x+k)((x+k)^2+v^2))$.
  Bound the decreasing sum by its first term and integral. This gives
  $\Re\psi(x+iv)\le\psi(x+1)+\tfrac12\log(1+v^2/x^2)<1+28.5$
  since $\psi(7/4)<\psi(2)=1-\gamma_E$.

Consequently

$$
0\le E(1)<289\exp(-9\cdot10^{24}).
$$

This paper bound is positive. A single double zero above $H$ costs
$2e^{-\gamma^2}$, which can be much smaller. The same estimates give
$P(1,H)=O(\log(2+H))$ at general heights $H\ge2$.

## 3. Removing the von Mangoldt powers on paper

Let $f_n$ be the convolution of the $n+1$ probability densities
$f_a(u)=a e^{-a|u|}/2$ with $a=1,b_1,\ldots,b_n$. Its Fourier transform
with phase $e^{idu}$ is exactly $J_n(d)$. This avoids using a long
alternating linear combination when specifying the arithmetic target.

The following estimates are uniform in $|y|\le H$ for fixed $H$.
Define the ordinary-prime statistic

$$
D_n(y)=2\int_0^\infty e^{u/2}f_n(u)\cos(yu)\,du
 -2\sum_{p\le e^{4n}}\frac{\log p}{\sqrt p}f_n(\log p)\cos(y\log p).
$$

Then, as $n\to\infty$,

$$
R_n(y)=D_n(y)-\tfrac12J_n(y)+O_H(n^{-1/2}). \tag{2}
$$

Here are details controlling the cancellation in this replacement.

1. Fourier inversion and $J_n(d)\le(1+d^2/4)^{-n-1}$ give
   $\|f_n\|_\infty=O(n^{-1/2})$ and $\|f_n'\|_\infty=O(n^{-1})$
   for $n\ge1$. For the first bound split at $|d|=2$, using Gaussian
   decay inside and a geometric bound times $(1+d^2/4)^{-1}$ outside.
   For the second integrate $|d|(1+d^2/4)^{-n-1}$.
2. The prime term in $P$ uses $2f_a$ on the positive half-line.
   The rational terms use $2f_a(u)(e^{u/2}+e^{-u/2})$ there.
   Linearity and Fourier uniqueness replace $f_a$ by $f_n$ after the
   divided differences. The part with $e^{-u/2}$ is $O(n^{-1/2})$.
   For the gamma term set
   $G(v)=\Re[\psi(1/4+iv/2)/2]-\log(\pi)/2$.
   The Poisson formula in the right half-plane gives the initial gamma
   term as $\pi^{-1}\int_\mathbb R K_a(y-v)G(v)\,dv$.
   Indeed $\psi(1/4+z/2)$ is analytic on $\Re z\ge0$ with logarithmic
   growth by [Stirling's formula](https://dlmf.nist.gov/5.11.E2).
   Integrate it against $a/(a^2-(z-iy)^2)$ around a right semicircle.
   The arc is $O_a(\log R/R)$ and the pole at $a+iy$ gives the formula.
   Thus the transformed gamma term is
   $\pi^{-1}\int J_n(y-v)G(v)\,dv=O_H(n^{-1/2})$, by the same split
   as in step 1 with an extra logarithm.
3. Powers $p^k$, $k\ge3$, contribute $O(n^{-1/2})$ by the absolutely
   convergent majorant $\sum_p(\log p)p^{-3/2}/(1-p^{-1/2})$.
   For squares put $F(v)=f_n(2v)\cos(2yv)$.
   Partial summation with $\theta(x)=x+O(\sqrt x\log^2(2x))$ under RH gives
   $2\sum_p(\log p)F(\log p)/p=2\int_0^\infty F(v)\,dv+O_H(n^{-1/2})$.
   The boundary at $x=1$ costs $O(|F(0)|)$ and the integral error is
   bounded by a constant times
   $(\|F\|_\infty+\|F'\|_\infty)\int_1^\infty x^{-3/2}\log^2(2x)\,dx$.
   The main term is $J_n(y)/2$, with a minus sign in (2).
4. For $u\ge0$, $f_n(u)\le\tfrac12 e^{-3u/4}(16/7)^n$.
   Keep the factor $f_1$ in the convolution and take the exponential
   moment at $3/4$ of every other factor. Thus the discarded prime tail
   is $O((n+1)(16/(7e))^n)$, by integration of $(\log x)x^{-5/4}$
   beyond $e^{4n}$. This tends to zero.

The RH estimate for $\theta$ used in step 3 is the classical von Koch
bound, also implied by Schoenfeld's explicit RH estimate for large $x$
[Math. Comp. 30 (1976), 337–360](https://doi.org/10.1090/S0025-5718-1976-0457374-X).

### Shorter matched cutoffs

Both the prime sum and the integral in $D_n$ can be stopped at the
**same** log cutoff $L=4\sqrt{N\log N}$, $N=n+1$, retaining (2).
For large $n$, $L<4n$, and we may first restore the infinite prime sum
using step 4. Partial summation of the combined tail against
$d(\theta(x)-x)$ gives the bound
$O_H(L^2f_n(L)+\int_L^\infty u^2f_n(u)\,du)$ using $|f_n'|\le f_n$.
Set $q=L/(4N)\le1/2$. The Laplace moment $M(q)$ is the product of
$(1-q^2/a^2)^{-1}$ over the $N$ widths, so
$\log M(q)\le4Nq^2/3$. Integrating over $[L,L+1]$ gives
$f_n(L)\le e\,M(q)e^{-qL}$ since $|f_n'|\le f_n$.
For $qL\ge2$, $u^2e^{-qu}$ decreases beyond $L$, so the integral is at
most $L^2e^{-qL}M(q)$. The combined cost is
$O_H(L^2e^{-L^2/(6N)})=o(N^{-1/2})$. Separate absolute bounds on those
two large tails would lose their cancellation.

## 4. A finite ordinary-prime estimate that would suffice

Use the mesh $y=k/\sqrt{n+1}$ for integers $0\le k\le\lceil H\sqrt{n+1}\rceil$.
Write $M_n(H)$ for the largest $D_n(y)-J_n(y)/2$ there. Then

$$
E(1)=0 \quad\Longleftrightarrow\quad
\forall H\in\mathbb N_{\ge2},\quad\liminf_{n\to\infty} M_n(H)<3/2.
$$

If a repeated ordinate belongs to $(0,H]$, the nearest mesh point has
$(n+1)(y-\gamma)^2\le1/4$. The lower bound from Section 2 and (2)
force $\liminf M_n(H)\ge3/2$. Conversely if all zeros are simple,
$R_n$ decreases pointwise to a function bounded by one. Each $R_n$
is continuous by its representation as a finite linear
combination of uniformly absolutely convergent series and continuous terms. For every $\epsilon>0$
the increasing open sets $\{R_n<1+\epsilon\}$ cover $[0,H+1]$.
Compactness gives one index covering the whole interval. Apply (2).

This gives fixed numerical slack. One need only prove a one-sided
estimate on arbitrarily late grids for each fixed compact interval.
The estimate is **open**. The square-root error term for $\theta$ in
step 3 works because squares have the weight $1/p$. For the main prime
term, the same integration by parts with $1/\sqrt p$ leaves an error
majorized by a constant times

$$
\int_0^\infty (1+u)^2
 \big((1+H)f_n(u)+|f_n'(u)|\big)\,du .
$$

The second moment of $f_n$ is $2(1+\sum_{j=1}^n b_j^{-2})$.
Also $|f_n'|\le f_n$ by differentiating the factor $f_1$.
Thus this absolute estimate grows on the order of $n$ even on a fixed
height interval. It does not prove the constant $3/2$.
Using ERH estimates for nonprincipal twists does not in this argument
supply the required signed cancellation of the principal term.

### A compactly supported variant

For a finite test with a shorter cutoff still, use
$f(u)=(1-|u|/L)_+/L$ and $J(d)=(\sin(Ld/2)/(Ld/2))^2$ with $J(0)=1$.
Replace $f_n,J_n$ by $f,J$ in $D_n-J_n/2$ and cut off both terms at
$u=L$ or $p=e^L$. The result equals $\sum_\gamma m_\gamma J(y-\gamma)$
up to $O_H(1/L)$. Indeed the [Guinand–Weil formula](https://mathworld.wolfram.com/WeilsExplicitFormula.html)
applies to $[J(z-y)+J(z+y)]/2$, entire and of quadratic decay on every
fixed horizontal strip. Its pole term is exactly the sum of the integrals
with $e^{u/2}$ and $e^{-u/2}$ above. The preceding estimates apply with
$\|f\|_\infty=1/L$, $|f'|\le1/L^2$ almost everywhere, and
$J(d)\le\min(1,4/(Ld)^2)$ away from zero. This proves the error stated.

Take the mesh $3k/L$ up to the first node at or beyond $H$. The double
zero floor becomes $2(29/32)^2>3/2$ since the nearest point satisfies
$|Ld/2|\le3/4$ and $\sin v/v\ge1-v^2/6$ there. Conversely, if all zeros
are simple, the supremum of the spectral sum on $[0,H+1]$ is at most
$1+O_H(L^{-2})$. Among the finitely many ordinates in $[-1,H+2]$
only the closest can be within half the minimum separation of the
others. Outside that interval the inverse-square tail is summable.
No effective estimate for a minimum spacing at growing heights is used.
Hence the same strict liminf threshold works as $L\to\infty$, with only
primes up to $e^L$ and order $HL$ samples.

## 5. A second route from the double-pole coefficient

Here is a direct prime formula for the exact target. It uses no inverse
zero gaps. Let $g_a(u)=e^{-u^2/(4a)}/\sqrt{4\pi a}$ and let
$\Lambda_2(k)=\Lambda(k)\log k+\sum_{d\mid k}\Lambda(d)\Lambda(k/d)$,
the coefficients of $\zeta''/\zeta$ in $\Re s>1$. Write

$$
L_a(u)=\sum_{k\ge2}\frac{\Lambda(k)}{\sqrt k}g_a(u-\log k),\qquad
Q_a(u)=\sum_{k\ge2}\frac{\Lambda_2(k)}{\sqrt k}g_a(u-\log k).
$$

For $u>0$ define the signed residual

$$
F(u)=\frac{Q_1(u)-2(u+1-\gamma_E)e^{u/2+1/4}}{u}.
$$

Then under RH

$$
F(u)=\sum_\gamma m_\gamma(m_\gamma-1)e^{-\gamma^2} e^{i\gamma u}+o(1),
\qquad \limsup_{u\to\infty}F(u)=2E(1). \tag{3}
$$

To prove this set $a=1/2$. The heat semigroup and the derivative of
$g_1$ give exactly
$Q_1=uL_1+2L_1'+L_a*L_a$, with ordinary convolution on $\mathbb R$.
All summands in the convolution before centering are nonnegative.
The Gaussian explicit formula gives, for $u\ge0$,

$$
L_a(u)=e^{u/2+a/4}-S_a(u)+O_a(e^{-u/4}),
\qquad S_a(u)=\sum_\gamma m_\gamma e^{-a\gamma^2}e^{i\gamma u}.
$$

This also holds after one differentiation and at $a=1$.
For details use the [Guinand–Weil formula](https://mathworld.wolfram.com/WeilsExplicitFormula.html)
with $h(z)=e^{-az^2}\cos(uz)$. The reflected prime sum $L_a(-u)$
and its derivative decay faster than any exponential as $u\to+\infty$.
The reflected pole is $O_a(e^{-u/2})$. In the gamma integral write the
real digamma part as the half-sum at $1/4\pm iz/2$ and move the two
Fourier contours by $\pm i/4$ in their decaying directions.
All these operations are justified by Gaussian decay and the
logarithmic growth of the digamma function in these strips.

Let $C(v)=\mathbf1_{v\ge0}e^{v/2+a/4}$ and $B=L_a-C$. Taking the limit
from real $z>1/2$ gives

$$
\int_\mathbb R e^{-v/2}B(v)\,dv
=\lim_{z\downarrow1/2}\left[e^{az^2}\frac{-\zeta'}{\zeta}(1/2+z)
 -\frac{e^{a/4}}{z-1/2}\right]
=e^{a/4}(a-\gamma_E).
$$

Dominated convergence applies since $B$ is bounded at positive infinity
and decays faster than exponentially at negative infinity. Consequently
$C*C=u e^{u/2+a/2}$ for $u>0$ and
$2C*B=2(a-\gamma_E)e^{u/2+a/2}+O(1)$ by bounding the omitted endpoint.
Moreover $B+\mathbf1_{v\ge0}S_a$ is bounded and integrable, so
$B*B=\int_0^u S_a(v)S_a(u-v)\,dv+O(1)$. Thus

$$
F(u)=-S_1(u)+\frac1u\int_0^u S_a(v)S_a(u-v)\,dv+O(1/u).
$$

The equal-frequency terms in the convolution have coefficient
$m_\gamma^2e^{-\gamma^2}$. Each unequal pair contributes a factor
$(e^{i\gamma u}-e^{i\eta u})/(iu(\gamma-\eta))$, of modulus at most one
and tending to zero. The coefficients of the double series are absolutely
summable by the zero-counting bound. Dominated convergence therefore
applies with no bound on the smallest gap. The linear term subtracts
$m_\gamma e^{-\gamma^2}$. This proves the expansion in (3).
The triangle inequality gives the upper bound. For the reverse inequality
use simultaneous recurrence for any finite set of phases and then let
the absolutely summable tail tend to zero.

### What can be bounded without simplicity

There is an independent signed cancellation estimate that holds even
in the presence of multiple zeros,

$$
\frac1U\int_U^{2U}F(u)\,du=O(1/U).
$$

To prove this rate return to the convolution **before** taking the $o(1)$
limit. Let $c=\inf_\gamma|\gamma|>0$, using discreteness and the absence
of real nontrivial zeros. For same-sign frequencies the normalized
convolution of the exponentials is
$\int_0^1 e^{iu(r\gamma+(1-r)\eta)}\,dr$. Its integral over $[U,2U]$
has modulus at most $2/c$, including for equal frequencies. For opposite
signs the difference quotient gives an integral bound $(\log 2)/c$.
The coefficients are absolutely summable. The linear term has bounded
integral by the same frequency bound, and the $O(1/u)$ remainder costs
$O(1)$ on this interval.

If one ordinate $\gamma$ has multiplicity at least two, then

$$
\liminf_{U\to\infty}\frac1U\int_U^{2U}\max(F(u),0)\,du
 \ \ge\ \tfrac12 m_\gamma(m_\gamma-1)e^{-\gamma^2}.
$$

Indeed by (3) the mean of $F(u)e^{-i\gamma u}$ over the same interval
tends to the full coefficient. Use $|F|=2\max(F,0)-F$ and the signed
estimate. This pinpoints the loss in averaging with signs.

A separate local sufficient condition holds for every fixed $\delta>0$.

$$
E(1)=0\quad\Longleftrightarrow\quad
\liminf_{U\to\infty}\int_0^\delta |F(U+v)|^2\,dv=0. \tag{4}
$$

Indeed, along a sequence realizing zero local energy, pass to a diagonal
subsequence on which all phases $e^{i\gamma U}$ converge to complex
numbers $z_\gamma$ of modulus one. The translated main series converges
uniformly on compact sets in the complex plane by Gaussian decay.
The remainder in (3) is uniformly small on the translated real interval.
The limiting entire function vanishes on $[0,\delta]$ by continuity
and then identically by analyticity. Taking its real-axis mean against
$e^{-i\gamma v}$ extracts
$z_\gamma m_\gamma(m_\gamma-1)e^{-\gamma^2}=0$ for each ordinate.
The converse follows immediately from (3).
No sequence with the saving (4) is proved here. Sections 3–5 and the
numerical evaluation in Section 2 are paper arguments.
