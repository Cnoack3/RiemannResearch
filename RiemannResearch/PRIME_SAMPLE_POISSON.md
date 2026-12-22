# Prime sampling and Poisson peaks

Formalization notes for *Prime samples and Poisson peaks for zeta multiplicities*
(21 December 2026) and *Prime-power vector spaces, zeta-zero sampling, and
the topology of the RH obstruction* (16 September 2026). The namespace is
`RiemannResearch.Analysis.PrimeSamplePoisson`.

**Status.** These results give tests for simplicity. The arithmetic estimates
in the tests remain open. The proofs do not take a zero-location statement
for a different family of $L$-functions as a bound on the order of a zeta zero.

## What the multiplicities mean

For a distinct nontrivial zeta zero $\rho=1/2+i\gamma$ on RH write
$m_\gamma$ for the analytic order. Include both signs and put
$w(t)=(1/4+t^2)^{-1}$. The normalization is

$$
 C=2+\gamma_E-\log(4\pi)=\sum_\gamma m_\gamma w(\gamma).
$$

[ActualZeroReciprocalConstant](Analysis/ActualZeroReciprocalConstant.lean)
proves the reciprocal pair sum. We transport it to the zero subtype in
[SelbergSharp](Analysis/SelbergSharp.lean). The quantity to detect is
$\Delta=\sum_\gamma m_\gamma(m_\gamma-1)w(\gamma)$.
Even one double zero makes this strictly positive.

## From cumulative energy to samples at primes

Write $D(x)=\theta(x)-x+\sqrt{x}$, with right-continuous values at primes.
On an interval without jumps, differentiating $D(x)^3/(3x^2)$ gives

$$
 -\frac{D(x)^2}{x^2}+\frac{D(x)^2}{2x^2\sqrt x}
 -\frac{2D(x)^3}{3x^3}.
$$

At a prime $p$ put $\ell=\log p$. The jump of that primitive is
$\ell p^{-2}[(D(p)-\ell/2)^2+\ell^2/12]$. Keeping both integral
terms and the right endpoint gives the exact formula in the first
paper, equation (4). The Lean version uses positive integer endpoints.
The leading sum is over ordinary primes, weighted by $\ell/p^2$.

The input bounding the three corrections is justified on paper by
$D(x)=O(\sqrt{x}\log^2(2x))$ on RH. In fact the two integral densities
are bounded by $O(x^{-3/2}\log^6(2x))$, the endpoint decays, and the
absolute error at each prime is $O(p^{-3/2}\log^4(2p))$. For the
continuous mean-square theorem see [Akbary, Ng and Shahabi, Corollary
1.15(i)](https://arxiv.org/abs/1306.1657). The passage from $\psi(x)-x$
to $D(x)$ uses the $O(x^{1/3}\log^2(2x))$ higher-power correction.
These analytic estimates require separate Lean providers.

## Sampling a bounded frequency interval

With $s=1/2+it$ and $L=\log X$, define

$$
 R_X(t)=-\frac{s}{L}\sum_{p\le X}(\log p)D(p)p^{-s-1}.
$$

The analytic input is approximation on each fixed bounded interval of
frequencies by finite sums of the packets
$m_\gamma e^{iu}\operatorname{sinc} u$, $u=(\gamma-t)L/2$. This is an
approximation in absolute error with arbitrary accuracy on a sufficiently
large fixed finite set of zeros. It concerns the full complex signal.
There is no restriction on the multiplicities in this input.

On paper, the quadratic jump identity on page 3 bounds the difference
between the sample and the continuous Fourier average by $O_H(1/L)$.
Cauchy–Schwarz bounds the normalized Fourier average of a remainder by
its root mean square uniformly in the frequency. This lets one apply the
mean-square trigonometric approximation of the Chebyshev error from
[Akbary, Ng and Shahabi](https://arxiv.org/abs/1306.1657).
The extra factor $s/\rho$ in that expansion can be replaced by one
on each fixed finite set. Its contribution to the error per frequency is
at most $2m_\gamma/(L|\rho|)$ by $|u\operatorname{sinc}u|\le1$.
One first chooses the finite set, then lets $L$ grow.

The grid uses the frequencies $j/L^2$ in $[-H,H]$ and the two endpoints.
For any fixed zero, take an interval strictly containing it. Rounding down
moves it by at most $1/L^2$, so the response tends to its exact multiplicity.
For the upper bound choose a separation radius only for the finite set
in the approximation. At most one packet can be near the test frequency.
The sum of the others tends uniformly to zero with the finite set fixed.
A bound of $3/2$ on arbitrarily late grids at each height would now suffice.
Section 4 of the vector-space paper gives a different order of limits.
Its covariance controls a fixed row as the set of ordinates grows.

## Poisson square

Let $U_y(t)=\Re(\xi'/\xi)(1/2+y+it)$. On RH the Poisson profile
$yU_y(\gamma)$ tends to $m_\gamma$. For $a,b$ real, put $P_a(t)=
y/((t-a)^2+y^2)$, $H_a(t)=(t-a)/((t-a)^2+y^2)$, $u=1/2+y$,
$D_a=a^2+u^2$, and $d=b-a$. At $y>0$ the scalar identity needed
for the square integral is

$$
 K_y(a,b)=\frac{2y}{\pi}\int_{\mathbb R} w(t)P_a(t)P_b(t)\,dt
 =\frac{4y^2}{d^2+4y^2}
  \frac{(a^2+b^2)/2+yd^2+2(1/2+2y)u^2}{D_a D_b}.
$$

On paper, for $d\ne0$ use
$P_a P_b=y[P_a+P_b+2y(H_a-H_b)/d]/(d^2+4y^2)$.
Integrating the simple fractions gives
$\int wP_a=2\pi u/D_a$ and $\int wH_a=-2\pi a/D_a$.
The latter follows also by taking the real part of the Cauchy integral
of $w(t)/(t-a-iy)$, closing downwards. Continuity at $b=a$
follows by domination by $w/y^2$. The weighted square of $U_y$ is
integrable at fixed width by the local zero count
$N(t+1)-N(t)=O(\log(2+t))$, using unit intervals and the inverse-square
tail of each kernel. See [Goldston and Gonek, Theorem 1](https://arxiv.org/abs/math/0511092).

The key estimate is $K_y(a,b)\le81K_1(a,b)$ for $0<y\le1$.
Both numerator factors increase with $y$ and $D_a(1)\le9D_a(y)$.
The single width-one expansion therefore supplies summable domination
over all ordered zero pairs. Only the diagonal survives. Its contribution
is $\sum_\gamma m_\gamma^2 w(\gamma)$, even when different ordinates have
arbitrarily small gaps.

## Mellin transform

The local boundary hypothesis for $A(s)=\sum_p(\log p)D(p)p^{-s-1}$
is the restriction of equation (6) to rays approaching the critical line.
It keeps convergence of the prime series explicit. The proof on paper
uses the quadratic jump identity, a Mellin integral and analytic
continuation. The pole calculation needs only the continuity of the
regular part. Thus $-y\Re(sA(s))$ at $s=1/2+y+i\gamma$ recovers the order.
An independent upper estimate below two remains necessary for simplicity.

## A test with no analytic transfer hypothesis beyond RH

The theorem `powers_iff` uses
[PrimeMultiplicity](Analysis/PrimeMultiplicity.lean), whose rows are
divided differences of values in the half-plane of absolute convergence.
At every real center $t$, the row limit and the limit of $yU_y(t)$ equal
the same atom. A single row of value at most $3/2$ for each $t$ would
suffice, since every row bounds the atom from above. Conversely, if the
zeros are simple, the row limit is either zero or one and such a row
exists. This argument works pointwise with no uniform rate.
The existence of the required rows remains the unresolved step.

For another finite test with different weights and truncation errors see
[Counting and testing exceptional ordinary-prime grid points](ORDINARY_PRIME_GRID.md).
An upper bound on the number of exceptions may allow a single repeated zero.

## One finite grid per height under RH alone

The compact converse in [the prime multiplicity note](PRIME_MULTIPLICITY.md)
can be applied to the untruncated rows. The signed grid in
[PrimeSampleCompact](Analysis/PrimeSampleCompact.lean) uses
$q_n=\sqrt{n+1}$, with half a mesh of padding at the endpoints. Put
$R_n(t)=\mathtt{PrimeMultiplicity.row}\ n\ 1\ t$. Under RH,

$$
\text{all nontrivial zeros are simple}
\quad\Longleftrightarrow\quad
\forall H>0\ \exists n\in\mathbb N\quad
\max_{j\in\mathbb Z,\ |j|\le Hq_n+1/2}R_n(j/q_n)<3/2 .
$$

For a repeated zero at $|\gamma|\le H$, rounding $q_n\gamma$ to the
nearest integer gives $(n+1)(j/q_n-\gamma)^2\le 1/4$.
The positive spectral kernel forces $R_n(j/q_n)\ge 3/2$ for every order.
This explains the strict inequality.

For the converse, the initial arithmetic sample at width $a>1/2$
is $aU_a(t)$. Continuity of the logarithmic derivative on that line
and the divided-difference recursion give continuity of every row.
Each extra factor in the positive spectral sum is at most one, so
$R_n(t)$ decreases to $m_t$. If every zero is simple, then for each
$b>1$ the increasing open sets $\{t:R_n(t)<b\}$ cover $[-H-1,H+1]$.
A finite subcover makes a single order work on the entire interval.
All later orders also work, including their moving grids. This argument
uses compactness only for strict upper bounds. The limit function
itself is discontinuous at each zero.

There are finitely many centers and finitely many widths per order.
Each evaluation still uses an infinite absolutely convergent series.
The existence of one successful grid at every height is unproved.
