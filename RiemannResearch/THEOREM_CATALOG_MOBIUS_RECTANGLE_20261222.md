# Signed Möbius cancellation and local peaks

The arithmetic estimate (B) remains open under RH and GRH. The implication
from (B) to simplicity uses RH for the location of the zeros. The local
obstruction at a specified point on the critical line needs neither RH nor
GRH. A separate argument below removes a growing tail of the frequency
range under RH.

## Exact statistic

Write $M(x)=\sum_{1\le n\le x}\mu(n)$, $Y>0$ and $z=1/2+1/Y+i\tau$.
The statistic is
$$
 D_Y(z)=\sum_{1\le n\le e^Y}\mu(n)\left(n^{-z}-e^{-Yz}\right),
 \qquad P(Y)=\sup_{\tau\in\mathbb R}|D_Y(z)/z|.
$$
Integrating each indicator of $[\log n,Y]$ gives the exact identity
$$
 D_Y(z)/z=\int_0^Y M(e^u)e^{-zu}\,du.
$$
An atom at the upper endpoint contributes zero. In particular $P(Y)$ is
finite. Its required cancellation is
$$
 \liminf_{Y\to\infty}P(Y)/Y^2=0. \tag{B}
$$
Cauchy–Schwarz gives
$P(Y)^2\le Y\int_1^{e^Y}|M(x)|^2\,dx/x^2$.
A little-oh cubic bound along a sequence suffices.

## Lean statements

[MobiusRectangle.lean](Analysis/MobiusRectangle.lean) uses the namespace
`RiemannResearch.Analysis.MobiusRectangle`. Its definitions use finite
Dirichlet sums, with a zero term at $n=0$ and the exact endpoint correction.
The integral representation and Cauchy–Schwarz argument above are on paper.

| Declaration | Content |
| --- | --- |
| `packet_exact` | All summands of the finite numerator, with the endpoint retained |
| `right_edge` | For $Y\ge2$, $\Re z\ge2$, $\lvert\zeta(z)D_Y(z)-1\rvert\le8e^{-Y}$ |
| `multiple_forces_peak` | Any multiple nontrivial zero $\rho$ with real part $1/2$ forces $\lvert D_Y(z)\rvert>c_\rho Y^2$ at some $\lvert z-\rho\rvert\le5$ on the shifted line for every sufficiently large real $Y$ |
| `simple_of_local` | RH and cofinal signed cancellation on each bounded frequency range imply simplicity of every nontrivial zero |
| `simple_of_signed` | RH and the cofinal finite-sum formulation of (B) imply the same conclusion |

For the local condition, given $H,\epsilon>0$, arbitrarily large $Y$
must satisfy $|D_Y(z)|\le\epsilon Y^2$ simultaneously for all $|z|\le H$
on the shifted line. The sequence is allowed to depend on $H$. The global
condition instead imposes $|D_Y(z)|\le\epsilon Y^2|z|$ at all frequencies.
Both cancellation conditions are **open**.

## Why a double zero forces a peak

Suppose $\rho$ has order at least two. Put $z=\rho+w$, let
$A(z)=(z-1)\zeta(z)$ with its removable value at one, and put
$p(w)=(w+w^2)/8$. The second divided difference of $A$ at $\rho$ is
bounded on $|w|\le5$, so $|A(\rho+w)|\le C|w|^2$ there with $C\ge1$.
On $1/Y\le\Re w\le2$, $|w|\le5$, use the analytic function
$$
 \frac{e^{Yp(w)}\{z-1-A(z)D_Y(z)\}
       +e^{Yp(w)+2048-2Yw} A(z)D_Y(z)}{w^2}.
$$
At $w=1024/Y$ the two coefficients of $A(z)D_Y(z)$ cancel exactly.
For $Y\ge4096$ the modulus at that point exceeds
$100(|\rho-1|+6)Y^2$. On the right edge $\Re p\le1$ and the reciprocal
series controls the first term. On the circular edge $\Re p\le-1$,
which absorbs the bound $|D_Y|\le4e^Y$. The second exponential is
at most $e^{2048-Y}$ on both edges. On the left edge the quadratic
vanishing absorbs the denominator in both terms involving the Möbius sum.
The maximum modulus principle therefore forces a peak with
$c_\rho=1/(Ce^{2048})$ for all sufficiently large $Y$.
The constants here are chosen for a simple contradiction.

## The signed pairs in (B)

Put $b_n=\mu(n)(n^{-z}-e^{-Yz})$ for $1\le n\le e^Y$. In the Lean
source the sum also contains $b_0=0$. Keep all ordered mixed products
$$
 S_Y(z)=\sum_{n\ne m}\Re(b_n\overline{b_m}),\qquad
 |D_Y(z)|^2=\sum_n |b_n|^2+S_Y(z).
$$
For $\Re z\ge1/2$ the diagonal is at most $4(1+Y)$ because each summand
is at most $4/n$. Cauchy–Schwarz bounds $|D_Y(z)|^2$ by $8e^Y(1+Y)$.
Thus on the part $|z|\ge e^{Y/2}/Y$ the squared normalized transform is
$O(Y^3)$, saving a power of $Y$ on the critical scale $Y^4$. Both estimates are unconditional.

The Lean equivalence `signed_iff_pairs` isolates the remaining upper bound.
For every $\epsilon>0$, arbitrarily large $Y$ must satisfy
$$
 S_Y(z)\le\epsilon Y^4 |z|^2
 \qquad (\Re z=1/2+1/Y,\quad |z|<e^{Y/2}/Y).
$$
This is a one-sided off-diagonal condition. The result does not claim
absolute cancellation. The next section improves the frequency cutoff
on paper under RH.

## Removing large frequencies under RH (paper argument)

For each $b>1/3$ there is $\kappa_b>0$ such that for all large $Y$,
$$
 \sup_{|\tau|\ge \exp(Y^b)}
  \left|\frac{D_Y(1/2+Y^{-1}+i\tau)}{1/2+Y^{-1}+i\tau}\right|
  \ll_b \exp(-\kappa_b Y^b). \tag{1}
$$
This part is analytic and has not been formalized in Lean. The argument uses
the signs through the reciprocal zeta Dirichlet series. It does not require
simplicity or a negative moment of the derivative.

Choose $0<\theta<2$ with $b(1+\theta)>1$. Put $T=|\tau|$,
$\delta=(\log T)^{-\theta}$. For any fixed $\theta/2<q<1$ we claim
$$
 |1/\zeta(1/2+\delta+iv)|\ll_{\theta,q} (T+|v|)^q. \tag{2}
$$
To check the uniformity, use the RH estimate of
[Carneiro, Chandee and Milinovich](https://arxiv.org/abs/1309.1526)
for $S(t)$ and Riemann–von Mangoldt. With $t=|v|$ large, the number
$N_v(r)$ of ordinates in $[v-r,v+r]$, with multiplicity, satisfies
$$
 N_v(r)\le (r/\pi)\log t+
   (1/2+o(1))\log t/\log\log t,\qquad 0\le r\le1.
$$
For endpoints take limits from slightly larger intervals.
For any fixed $0<\eta<1/4$, integrate the local partial fraction formula
for $\zeta'/\zeta$ from $1/2+\delta$ to $1/2+\eta$ at height $v$
([Titchmarsh, Theorem 9.6(A)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)).
The contribution of the $O(\log t)$ error is $O(\eta\log t)$ with an
absolute constant. The nearby zero terms in the real part at horizontal
offset $a$ are bounded by
$$
 \int_0^\infty \frac{2ar}{(a^2+r^2)^2} N_v(\min(r,1))\,dr
 \le \frac12\log t+
   \frac{(1/2+o(1))\log t}{a\log\log t}.
$$
Here the first term follows by extending the linear bound in $r$ to
infinity. The standard RH reciprocal bound at fixed $\eta$ gives
$\log|1/\zeta(1/2+\eta+iv)|\le o_\eta(\log t)$.
It also follows from [Carneiro and Chandee, Theorem 2](https://arxiv.org/abs/1008.4970)
at this fixed shift. The result is
$$
 \log|1/\zeta(1/2+\delta+iv)|\le
 O(\eta\log t)+o_\eta(\log t)
 + (1/2+o(1))\theta\,\frac{\log t}{\log\log t}\log\log T .
$$
For $t\le T$, use monotonicity of $\log t/\log\log t$ for sufficiently
large $t$. For $t\ge T$ use $\log\log T\le\log\log t$.
Choose $\eta$ small first. On the remaining fixed compact interval in
$v$ the reciprocal is $O(\delta^{-m})$ for some finite $m$ by
meromorphicity and RH. This proves (2) in the whole range.

For each such $\delta$ extend $M(e^u)e^{-(1/2+\delta)u}$ by zero to $u<0$.
It belongs to $L^1\cap L^2$ by the RH Mertens bound with exponent
$1/2+\delta/2$. Its Fourier transform is $1/(s\zeta(s))$ with
$s=1/2+\delta+iv$, by partial summation. Pair it by Plancherel with the
exponential on $[0,Y]$ to obtain, for $z=1/2+1/Y+i\tau$,
$$
 \frac{D_Y(z)}{z}=\frac1{2\pi}\int_{\mathbb R}
   \frac{1}{s\zeta(s)}\frac{e^{Y(s-z)}-1}{s-z}\,dv.
$$
The removable value of the last factor is $Y$. Its modulus is at most
$2e^{\delta Y}\min(Y,1/|v-\tau|)$.
For $|v|\le2T$ use (2), then split at $|v-\tau|=T/2$ to integrate the
two reciprocal weights separately. For $|v|>2T$ integrate $O(|v|^{q-2})$.
Thus
$$
 |D_Y(z)/z|\ll e^{\delta Y} T^{q-1}\log(2+TY).
$$
Since $Y/(\log T)^{1+\theta}=o(1)$ uniformly for $T\ge\exp(Y^b)$,
this proves (1), for example with $\kappa_b=(1-q)/2$.

## Remaining signed estimate

For any one fixed $b>1/3$, it now suffices for (B) to show
$$
 \liminf_{Y\to\infty}Y^{-2}
 \sup_{|\tau|\le\exp(Y^b)}|D_Y(1/2+1/Y+i\tau)/(1/2+1/Y+i\tau)|=0.
$$
For simplicity alone, the Lean theorem only requires the corresponding
estimate on each fixed compact interval. The tail argument left this range
untouched. Neither the RH proof above nor passage to Dirichlet characters
supplies that estimate. In particular an exceptional multiple zero at one
fixed height could not be discarded by a density estimate.
