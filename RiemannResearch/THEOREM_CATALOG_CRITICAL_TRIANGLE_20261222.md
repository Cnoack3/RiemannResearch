# A shrinking triangle for individual zeta gaps

**Status on 22 December 2026.** The cofinal upper bound is open. The
deterministic prime prediction, its normalization and its implication
for individual zeros are separated below. Throughout, simplicity refers
to the nontrivial zeros. The paper reduction uses RH and is also valid
under RH and Dirichlet GRH. No assumption of simplicity, pair correlation
or GUE is used.

## Formal statements

See [MontgomeryCriticalTriangle.lean](Analysis/MontgomeryCriticalTriangle.lean),
in RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle. The
inputs are the actual von Mangoldt weights and the list of actual
positive-height occurrences, with multiplicity.

Let $L=\log T/(2\pi)$, $D=TL$, $N=N(T)$, $\nu=N/D$ and
$r_T=(D\nu^2)^{-1/3}$. Write $X_j=L(\gamma_{j+1}-\gamma_j)$.
There are $N-1$ interior gaps when $N\ge1$. The comparison is

$$
 Z_T(r_T)=\sum_{j=1}^{N-1}(1-X_j/r_T)_+
 \ \le\ b_T=\frac{D H_T(r_T)}{r_T}+\frac16 .                     \tag{1}
$$

The requested conclusion needs (1) at arbitrarily large heights.
For $a_n=\Lambda(n)/(n\log T)$, $\theta_n=2\pi\log n/\log T$,
$\Phi_T(x)=\sum_{n\le T}a_n e^{ix\theta_n}$ and $m=\Phi_T(0)$, put

$$
 H_T(r)=\int_0^r\int_0^u
 \nu^2\frac{m^2-|\Phi_T(x)|^2}{m^2}\,dx\,du .
$$

The repeated integral assigns weight $r-x$ to $0\le x\le r$. Lean uses
zero for the quotient when the mass vanishes. All large heights have
positive mass.

| Declaration | Result |
|---|---|
| determinant_centered | The determinant is at most $x^2(m^2\pi^2-(\sum a_n(\theta_n-\pi))^2)$ |
| annulus | The existing middle-interval prime estimate is $H_T(2r)/2-H_T(r)$ |
| H_upper, calibration, threshold_lt_one | $H_T(r)\le\nu^2\pi^2 r^4/12$ and $b_T\le\pi^2/12+1/6<1$ |
| exact_split | $Z_T$ equals the integer count of tied adjacent ranks plus the positive-gap contribution |
| through_cutoff, global_of_comparison | (1) through one cutoff forces simple critical zeros there. Cofinal (1) implies RH and global simplicity |
| pair_bracket, H_bracket, threshold_bracket | A uniform error bound in terms of the second and fourth moments of log-frequency differences |
| threshold_limit, asymptotic_floor | $b_T\to \pi^2/36+1/6$. At successful heights every $X_j/r_T$ is at least $1-b_T$ |
| lowerPoly_bound, tent_le_square, Z_le_packet | A rational certificate for domination of the tent by squared functions with the stated polynomial lower bound |
| comparison_of_packet | A cofinal squared-packet sum of at most $7/16$ suffices for (1), given the lower polynomial hypothesis |
| packet_lower, packet_criterion | The explicit cosine integral majorizes the lower polynomial on the unit interval. The squared-packet bound implies both (1) and simplicity |
| Z_mono, envelope_criterion | A larger test width and a fourfold upper bound by a scalar statistic also suffice if that statistic is at most $7/4$ cofinally |

These use the repository results on [log moments](Analysis/MontgomeryPrimeLogMoments.lean),
[cosine remainders](Analysis/MontgomeryFourthTaylor.lean),
[prime middle intervals](Analysis/MontgomeryAveragePrimeMiddle.lean)
and [actual consecutive spacings](Analysis/ActualConsecutiveGapCriterion.lean).
The later explicit formula calculation is on paper.

## What would have to cancel

With independent angles of law $a_n/m$, let
$V_T=\tfrac12\mathbb E(\Theta-\Theta')^2$ and
$R_T=\tfrac1{24}\mathbb E(\Theta-\Theta')^4$.
The two-sided estimate at the moving width is

$$
 \frac{V_T-R_T r_T^2}{12}+\frac16
 \le b_T\le \frac{V_T}{12}+\frac16 .
$$

Indeed $x^2/2-x^4/24\le 1-\cos x\le x^2/2$. The scaled log moments
give $V_T\to\pi^2/3$, while $R_T$ stays bounded and $r_T\to0$.
This avoids exchanging a fixed-width limit with a shrinking interval.

Thus $b_T\to 0.440822\ldots$. A single tied gap costs one. Even a
positive gap below $(5/6-\pi^2/36-o(1))r_T$ would violate (1).
In ordinate units the tested width is

$$
 h_T=r_T/L\sim (2\pi)^{4/3} T^{-1/3}(\log T)^{-4/3}.
$$

No choice of a smaller width based on a measured minimum gap is allowed.
The identity for the middle interval annihilates any term linear in $r$,
including the contribution of ties to an unnormalized triangle.
A comparison restricted to positive gaps would therefore miss exactly
the integer term in the split.

## A compact Fourier majorant

Use $\widehat f(v)=\int f(x)e^{-2\pi i xv}dx$. Take $A=21/20$ and

$$
 \widehat f(v)=\frac3{2A}\left(1-\frac{4v^2}{A^2}\right)_+,\qquad
 f(x)=\frac32\int_0^1(1-t^2)\cos(\pi Axt)\,dt,\qquad F=f^2.
$$

Then $F(0)=1$ and $\widehat F=\widehat f*\widehat f\ge0$ is supported
in $[-A,A]$. Off zero $f(x)=3(\sin z-z\cos z)/z^3$ with $z=\pi Ax$.
In particular $F(x)=O((1+|x|)^{-4})$. On $[0,1]$, the sixth-order cosine
lower bound followed by integration gives

$$
 f(x)\ge1-z^2/10+z^4/280-z^6/15120
 \ge P(x)=1-1.09x^2+0.42x^4-0.09x^6\ge0 .
$$

The polynomial certificate expands $(P(x)^2+x-1)/x$ after cancellation
on each third of $[0,1]$. In the basis $t^i(1-t)^{11-i}$ all coefficients
are positive. Thus $F(x)\ge (1-|x|)_+$ on the entire real line.
It follows that

$$
 Z_T(r_T)\le\sum_{j=1}^{N-1}F((\gamma_{j+1}-\gamma_j)/h_T).
$$

The constant $7/16=0.4375$ lies strictly below the limiting value of
$b_T$. This gives a sufficient bound with no unknown constant.

### Why this bandwidth

For any normalized square $F=|f|^2$, $|f(0)|=1$ with $\widehat f$ supported
on $[-A/2,A/2]$, even $F$ and finite second moment, integration by parts,
Cauchy–Schwarz and Plancherel yield

$$
 1=\left|\int v\widehat f'(v)\,dv\right|^2
   \le\frac{A^3}{12}\int|\widehat f'|^2,\qquad
 \frac{\pi^2}{3}\int_0^\infty x^2 F(x)\,dx\ge\frac1{2A^3}.
$$

The weak derivative is in $L^2$ and the compactly supported transform
has zero endpoint traces. Equality holds for the parabolic profile.
The resulting coefficient $4000/9261=0.4319\ldots$ is below $7/16$.
This coefficient uses the local quadratic term of the sine model.
An upper bound on the actual zeta statistic is still required. Convergence
of fixed-width correlations would not by itself justify shrinking the width.

## A sufficient test involving only prime powers and smooth integrals (paper)

Under RH represent every nontrivial zero as $1/2+i\gamma$, now using
both signs and **every occurrence**. Choose a smooth height weight
as follows for $T>1$:

$$
 \rho=F/\int_{\mathbb R} F,\quad
 W_0(t)=\frac{({\bf1}_{[-T-\sqrt T,T+\sqrt T]}*\rho)(t)}
                     {\int_{-\sqrt T}^{\sqrt T}\rho(u)du},
 \qquad W(t)=W_0(t)\frac{\cosh(\log T)-\cos(2t\log T)}
                          {\cosh(\log T)-1}.
$$

Here $W$ is even, real and nonnegative on the real line, at least one on
$[-T,T]$, and vanishes at both $i/2$ and $-i/2$. Its Fourier support lies
in $[-K,K]$ with $K=A+\log T/\pi$. The pole factor removes the two Weil
pole terms exactly. At fixed $T$ the functions are entire with quartic
decay as the real part tends to infinity in each fixed horizontal strip.
This follows from the explicit formula for $f$ and integration over a
bounded interval of translates.

For $U=W$ or $W^2$ define, with $\psi_0=\Gamma'/\Gamma$,

$$
 \begin{aligned}
 S_U(u)={}&\frac1{2\pi}\int_{\mathbb R}U(t)\cos(2\pi ut)
       \big[\Re\psi_0(1/4+it/2)-\log\pi\big]dt\\
 &-\frac1{2\pi}\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
  \left[\widehat U\left(u-\frac{\log n}{2\pi}\right)+
        \widehat U\left(u+\frac{\log n}{2\pi}\right)\right].
 \end{aligned}
$$

The [Guinand–Weil formula, Carneiro and Chirre, Lemma 4, p. 9](https://arxiv.org/pdf/1702.04099#page=9)
applied to $U(t)\cos(2\pi ut)$ gives
$S_U(u)=\sum_\gamma U(\gamma)e^{2\pi i u\gamma}$ by reflection.
For the statistic below the prime sums terminate at
$\log n\le 2\pi\max(A/h_T+K,2K)$.

Set

$$
 \mathcal E_T=\int_{-A}^A\widehat F(v)|S_W(v/h_T)|^2dv-S_{W^2}(0).
$$

Absolute convergence follows from the weight decay and the ordinary zero
count. Fourier inversion and $F(0)=1$ give the exact identity

$$
 \mathcal E_T=\sum_{i\ne j}W(\gamma_i)W(\gamma_j)
                  F((\gamma_i-\gamma_j)/h_T).
$$

Only equal **indices** have been subtracted. Different indices at the
same height survive. Every summand is nonnegative. Retain the selected
adjacent positive-height pairs in both orders and their negative-height
reflections. These four disjoint sets of labeled pairs give

$$
 \mathcal E_T\ge4\sum_{j=1}^{N-1}F((\gamma_{j+1}-\gamma_j)/h_T)
              \ge 4 Z_T(r_T).
$$

Consequently the missing estimate can be attacked via

$$
 \boxed{\mathcal E_T\le 7/4\quad\text{at arbitrarily large heights}.}
$$

The width in this formula uses the prescribed counting normalization.
It can be made independent of the unknown count as described below.
No part of the explicit formula alone bounds the signed difference by
this constant. The diagonal is at least $2N(T)$, and an error $o(N(T))$
in its cancellation could still be unbounded.

### Removing the count from the arithmetic input

Take $\tilde h_T=(1+1/\sqrt{\log T})D^{-1/3}/L$. The ordinary
Riemann–von Mangoldt estimate gives $\nu=1+O(1/\log T)$ and
$h_T=D^{-1/3}\nu^{-2/3}/L\le\tilde h_T$ eventually.
Replace $h_T$ throughout $\mathcal E_T$ by $\tilde h_T$ to get a
statistic with no zero data in its definition. For each gap $g\ge0$,

$$
 (1-g/h_T)_+\le (1-g/\tilde h_T)_+\le F(g/\tilde h_T).
$$

No monotonicity of the oscillatory packet is used. The same cofinal
bound $7/4$ for this modified prime expression suffices. Its log-prime
cutoff is of order $T^{1/3}(\log T)^{4/3}$. Bounds for individual prime
sums from RH or GRH have not supplied the required absolute cancellation.
The remaining problem is to control the integrated square after subtracting
the full diagonal, without invoking simplicity or a spacing conjecture.
