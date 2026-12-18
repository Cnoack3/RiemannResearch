# Continuous prime readings and the strip

Write $D$ for maximal horizontal displacement. Fix a slope $j\ge4$ and a
progression number $k$. Put $v=\mathrm{testValuation}(j,k)$,
$C_r=\mathrm{runCenter}(\mathrm{runIndex}(v,r))$, and $R_r=\mathrm{riseAt}(v,r)$.
The rise is the first difference of the normalized Gaussian prime readings,
taken from the even sample to its successor. Define

$$
J_r(d)=\mathbf{1}_{R_r>e^{C_r d}},\qquad
S_r(d)=\frac{1}{\max(1,e^{-C_r d}R_r)},\qquad
q(x)=\frac{3(1/2-x)}{3/2-x}.
$$

The jumps use strict inequality. Equality at the threshold gives $S_r=1$.
The formulas below use the names in the namespace
`RiemannResearch.Analysis.PrimeRuns` and the finite transport definitions in
`RiemannResearch.Analysis.EndpointTransport`.

## The strip, with two different sampling rules

Let $0\le u<1/2$ and $d_j\to u$. It suffices that, eventually,

$$
d_j\ \ge\ \max\left(0,\ u-\frac{22.467^2-u-u^2}{4j}\right).
$$

This includes every schedule eventually above $u$. Let $B$ consist of slopes
$j\ge4$ for which some fixed $k$ and $\delta>0$ admit arbitrarily large $N$
and a start $a$ with

$$
\left|\sum_{i<N}S_{a+i}(d_j)-N/2\right|>\delta N.
$$

For each $q(u)\le t\le1$,

$$
D\le u\quad\Longleftrightarrow\quad \sum_{j\in B} j^{-t}=\infty .
$$

The exponent $q(u)$ is an admissible endpoint. The proof gives no
optimality assertion. At $u=0$ the weight is harmonic.

There is also a criterion with no series. For unbounded $j$, require for
each $0\le k\le j$ a number $\alpha_{j,k}>0$ such that arbitrarily long
consecutive runs satisfy $S_r(d_j)\ge\alpha_{j,k}$. This too is equivalent
to $D\le u$. The runs and floors may be chosen separately. The proof raises
the threshold to $\max(u,d_j)+1/j$. A jump there makes $S_r(d_j)$
exponentially small, so sufficiently late positive runs give jump-free
intervals for the raised threshold.

For the forward implications the first verified zero window through
height $22.467$ puts every mode of nonnegative rate strictly below the
displayed threshold. Indeed its real displacement $x$ is at most $u$
and its rate is $x-(\gamma^2-x-x^2)/(4j)$. The scaled rise tends to zero,
giving eventual equality $S=1$ along every fixed progression. For the
reverse implication of the series criterion, $D>u$ gives $q(D)<q(u)$
and the summable exception estimate below applies. These equivalences
leave the independent prime-side conditions open.

See [RunSoftStrip](Analysis/RunSoftStrip.lean) and
[RunSoftRuns](Analysis/RunSoftRuns.lean).

## The exact finite loss and the coupling

Let $J(d)$ denote the count on $[a,a+N)$. For real $d$ and $\eta>0$,

$$
0\le S_r(d)-(1-J_r(d))
 \le J_r(d)-J_r(d+\eta)+e^{-C_r\eta}.
$$

On a nonjump the difference is zero. A jump at the higher threshold makes
the reading at most $e^{-C_r\eta}$. The intervening band costs at most one.
Writing $s_v=2^{v+1}(1+\sqrt2/(v+2))$, the exact remainder is

$$
G=\sum_{i<N}e^{-C_{a+i}\eta}
 =\frac{e^{-C_a\eta}-e^{-C_{a+N}\eta}}{1-e^{-s_v\eta}}
 \le \frac{e^{-(2a+1)\eta}}{1-e^{-2\eta}}.
$$

In fact, allow $\ell\le d_i\le b<h$ separately for every observation.
Pair $S_{a+i}(d_i)$ with $1-J_{a+i}(\ell)$. All differences have one sign.
The total cost is exactly $\sum S_{a+i}(d_i)-N+J(\ell)$ and is at most
$J(\ell)-J(h)+G$ with $\eta=h-b$. To target
$\nu_c=c\delta_0+(1-c)\delta_1$, split rows of the abundant endpoint in
the same proportion until the zero mass is $c$. The extra total cost
is at most $|J(\ell)-cN|$. For $N>0$,

$$
W_1(\mu_N,\nu_c)
\le\frac{J(\ell)-J(h)+G+|J(\ell)-cN|}{N}.
$$

The same plan controls every 1-Lipschitz test and $\int x(1-x)\,d\mu_N$.
The formal distance is the infimum of finite row costs divided by $N$.
The labels of repeated observations can be retained, since each atom
splits only between the two endpoints.

See [EndpointTransport](Analysis/EndpointTransport.lean) and
[RunSoftTransport](Analysis/RunSoftTransport.lean).

## Quantifiers and the two sides of the boundary

There is one set $E$ such that $\sum_{j\in E}j^{-t}<\infty$ for every
$t>q(D)$. For every compact $K\subset(-\infty,D)$, all sufficiently
large $j\notin E$ have the following property. For each fixed $k$, as
$N\to\infty$,

$$
\sup_{a,\,(d_i)\in K^{\mathbb N}}
 W_1\left(\frac1N\sum_{i<N}\delta_{S_{a+i}(d_i)},
           \tfrac12(\delta_0+\delta_1)\right)\longrightarrow0.
$$

The length required may depend on $K,j,k$ and the tolerance. Thresholds
can depend on the observations. For $D>0$, the exceptional set comes from
slopes at which the leading rotation argument fails. For nonnegative moving
upper bounds $b_j$ eventually strictly below the individual slope rates,
even the set of slopes where some progression fails the transport law on
$[0,b_j]$ has cardinality $o(M^t)$ in $[M,M^2]$ for every $t>q(D)$.
No condition on the rate of approach of the positive auxiliary gaps
$\eta_j$ is needed when $N$ tends to infinity first.

Under RH, $D=0$ and the common exceptional set for the compact law can be
empty. The following two conclusions explain the apparent discontinuity.

* **Nonnegative thresholds.** Put $A(r)=\mathrm{cancellationCost}(r)$ and
  $L=\max(4,\tfrac52\log(1+2A(2/5)))$. If the original sample index
  $n=2^v(2r+1)$ is at least $25L^2$, then $S_r(d)=1$ for all $d\ge0$.
  The proof uses $|Y_n-1/2|\le A(2/5)e^{-(2/5)\mathrm{runCenter}(n)/j_n}$ at bandwidth
  at least four. Both consecutive samples lie strictly between zero and one.
  Here $j_n$ is the slope at original index $n$.
  For $M=\lceil25L^2\rceil$, the exact distance to $\delta_1$ is the mean
  defect, at most $\min(N,(M-a)_+)/N$, even with varying valuations and
  thresholds. The existence of a common cutoff conversely implies RH.
* **Negative thresholds.** Let $\rho_1=1/2+i\gamma_1$ be the unique zero
  in the positive window through height 15. For $j\ge1100$, on each fixed
  tested progression, the rise has the expansion
  $$
  R_r=-2e^{-\gamma_1^2 C_r/(4j)}
          \cos\!\left(C_r\gamma_1(1+1/(4j))\right)
       +O(e^{-55C_r/j}).
  $$
  The explicit error constant is
  $\mathrm{firstWaveCost}+A(2/5)$ for sufficiently large $r$.
  The first zero is simple by the verified finite window. No global
  simplicity hypothesis is needed. At most one slope can resonate with
  this zero, even allowing different progressions. Below the first rate
  $-\gamma_1^2/(4j)$ the nonresonant law is the equal endpoint mixture.
  Strictly above it the reading is eventually one. At equality the
  eventual lower bound is $1/(2+\varepsilon)$ for every $\varepsilon>0$.

For each $j\ge1100$ there exists a threshold strictly below $D$ giving a
tail of ones on every progression. Thus uniformity on the **whole**
open half-line fails. This obstruction uses the shifted edge for $D>0$
and the first negative rate for $D=0$.

See [RunSoftAbsorption](Analysis/RunSoftAbsorption.lean),
[RunSoftRealThresholds](Analysis/RunSoftRealThresholds.lean) and
[RunSoftFirstWave](Analysis/RunSoftFirstWave.lean).

## What happens to correlations

The two-window comparison in [RunSoftRuns](Analysis/RunSoftRuns.lean)
transfers every joint test Lipschitz for the sum metric, including the
product, to the two binary nonjump windows with an $o(N)$ error in the
sum. The starts can be chosen separately, so the lag can move with $N$.
This transfers any existing correlation. The binary joint law remains
an input to any assertion of independence.

A separate calculation in [RunGaussianShortPairs](Analysis/RunGaussianShortPairs.lean)
uses the **unthresholded** Gaussian prime sums under RH. Put $h=4j$ and
$X=e^{h+5}$. At width four the Gaussian weight at $h$ above $X$ is at
most $e^{-6}$ times its counterpart at $h+4$. The two prime readings
therefore bound the number $m$ of primes up to $X$ from below by
$X/(24\log X)$ for all sufficiently large $j$.

Partition $[0,X]$ into $B=\lfloor X/H\rfloor+1$ blocks of integer length $H$.
For the bin counts $m_b$ the exact identity is

$$
B\sum_b m_b^2=m^2+B\sum_b(m_b-m/B)^2.
$$

Every off-diagonal pair in a block has gap less than $H$. Subtracting the
$m$ diagonal terms gives at least $m^2/B-m$ ordered distinct pairs.
If $H\ge64\log X$ and $j$ is sufficiently large then $2B\le m$, so the
count is at least $X/(24\log X)$. This aggregates a growing range of gaps.
It gives no positive lower bound for gap 2 and no Hardy–Littlewood
asymptotic. The implication uses only a prime-count lower bound after the
Gaussian localization.
