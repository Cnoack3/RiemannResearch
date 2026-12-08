# Burnol’s capacity, a determinantal process, and the sine kernel

## What the capacity measures

Let $C_*$ be the supremum of the normalized legal tail capacities. The
[Hardy range theorem](RH/BurnolNymanHardyRange.lean) gives
$$
 C_* = \|P_{\mathcal N}1\|^2
     = \prod_{\rho\in Z_+} q_\rho,\qquad
 q_\rho=\left|\frac{1-\rho}{\rho}\right|^{2m_\rho}.
$$
Here $Z_+$ contains every distinct nontrivial zero with
$\Re\rho>1/2$, including both signs of the ordinate, and $m_\rho$ is
its analytic multiplicity. The product converges and is strictly positive.
RH is equivalent to its value being one.

## The finite-circle mean and the capacity

For $0<r<1$, put $a_\rho=|(1-\rho)/\rho|$ and let $J(r)$ be the angular
mean of the log modulus of the pole-removed Cayley zeta function. The
two exact charges are
$
J(r)=\sum_\rho m_\rho\max(0,\log(r/a_\rho)),\qquad
-\tfrac12\log C_* - J(r)
 = \sum_\rho m_\rho\min(\log(1/a_\rho),\log(1/r)).
$
Consequently $J(r)\to-\tfrac12\log C_*$ as $r\uparrow1$. A finite legal
stage $C_K$ adds exactly $\tfrac12\log(C_*/C_K)$ to the remainder. The
conductor-241 certificate gives $0\le J(r)<\log(1.004417)$ for every
strict positive radius. It meets the allowance $1+1/n$ for every
$1\le n\le226$. [Radial Jensen theorem](RH/BurnolRadialJensen.lean)
and [finite capacity bound](RH/BurnolJensenCapacity.lean).

The signed zero verification through height $18.17$ proves $J(r)=0$ for
every $0\le r\le660/661$. The result at $1-2^{-83}$ takes the published
Platt–Trudgian height verification as an explicit hypothesis.
[Height certificates](RH/BurnolJensenHeight.lean).

**Conditional research reduction.** A rational upper bound on $|F|$ on
each of $M$ equal arcs gives $J(r)\le\log u$ if the product of the bounds
is at most $u^M$. **Open.** The remaining task is to provide such certificates at cofinal radii
$r\uparrow1$ with allowances $u\to1$.
[Rational arc certificates](RH/BurnolJensenArcs.lean).

## The trimmed cubic Möbius window

The signed floor-difference identity for $1-v_N(j)$ holds at every
positive site and includes the terminal coefficient. In particular
$1-v_N(N+1)=2(N+1)m(N+1)/(N+2)$ for $N\ge2$.
[Signed floor differences](RH/BurnolCubicSignedFloor.lean).

For $q\ge2$, write $R=N+1$ and take the largest integer $d\le N$ with
$d^{3q}\le N^{2q}R$. The physical sum $E$ uses the squared excess over
$\lceil\sqrt R\rceil$ on $N+d<j$ and $j\lceil R^{1/q}\rceil<N^2$. The
first $d$ sites have energy at most $36d^3/N^2$. A fixed right zero of
real part $\beta$ forces $E/R^b\to\infty$ for every
$1/q\le b<2\beta-1$. [First-window energy](RH/BurnolCubicFirstPhysicalWindow.lean)
and [power-window obstruction](RH/BurnolCubicPowerStrip.lean).

Writing $W(u)$ for the Pareto mass of sites with excess at least $u$,
one has $u^2W(u)\le E$. If $2^m\ge4N$ and
$A=\sum_{k<m}4^kW(2^k)$, then $3A\le4E$ and $E\le R^{-1}+3A$.
Each amplitude level uses the weights of the actual sites.
[Weighted exceedance bounds](RH/BurnolCubicDyadicExcess.lean).

**Conditional research reduction.** The upper bound $E^q\le R$ at
arbitrarily large $N$ puts every nontrivial zero in
$|\Re\rho-1/2|\le1/(2q)$. An unbounded set of successful $q$ gives RH.
**Open.** The remaining task is to establish the cofinal arithmetic upper bound, including for
$q=2$. [Strip and RH implications](RH/BurnolCubicPowerStrip.lean).

Write $S_N$ for the signed sum of ordered row pairs outside the chosen band
$h_N$. The row estimate gives $S_N/N\to0$. Cofinal arithmetic witnesses
give a strictly increasing sequence meeting each prescribed tolerance.
[Recursive schedule](RH/BurnolCubicRowCorrelations.lean).

Let $R$ be the smallest integer satisfying $R\ge N$ and $R^3\ge N^5$. The exact ordered-pair partition and the row
moment estimate give an additive $o(1)$ error on discarding all pairs
with at least one cutoff $\ge R$, uniformly in the separation width.
**Open.** The retained separated sum must be at most $1/(k+1)$ for some
$N\ge k$ for each $k$. This is equivalent to cofinal decay of the cubic
interior. A fixed upper bound at arbitrarily large cutoffs already suffices for RH.
[Signed row-pair truncation](RH/BurnolCubicSeparatedTruncation.lean).

## A discrete gap with this exact probability

On the fixed set $Z_+$, select each site $\rho$ independently with
probability $p_\rho=1-q_\rho$. There is one site per distinct complex
zero. The exponent in $q_\rho$ accounts for its full order. This
grouping specifies the law whose trace and gap we compute.

The diagonal kernel $D(\rho,\sigma)=\mathbf 1_{\rho=\sigma}p_\rho$
defines a determinantal probability measure. Its expected total number of
selections is $\sum_\rho p_\rho<\infty$. The diagonal operator on
$\ell^2(Z_+)$ is therefore trace class. For every $w\in\mathbb C$
the spectral product is the limit of its finite matrix determinants,
$$
 F(w)=\det(I+wD)=\prod_{\rho\in Z_+}(1+w p_\rho).
$$
In particular
$$
 \mathbb P(X=\varnothing)=F(-1)=C_*,
 \qquad \mathrm{RH}\ \Longleftrightarrow\ C_*=1
              \ \Longleftrightarrow\ \sum_{\rho}p_\rho=0 .
$$
Selecting no site on a single draw gives no certificate of RH. In the
presence of a right zero the empty event still has strictly positive
probability, but its probability is strictly below one.

[BurnolDiagonalDPP](RH/BurnolDiagonalDPP.lean) constructs the probability
law, proves summability, and identifies the whole-space event by continuity
from above. The formal Fredholm determinant here uses the eigenvalue product
and limits of ordinary matrix determinants. It requires no general-purpose
operator determinant on arbitrary Hilbert spaces.

## The Hardy projection and the sine comparison

In Laplace coordinates $z=s-1/2$, write
$\Theta(z)=\mathcal B(z+1/2)$, where $\mathcal B$ is the normalized
Burnol product. The complementary evaluation vector at $z$ is
$h_z=(I-P_{U\mathcal N})k_z$, with $k_z(t)=e^{-\bar zt}$. For
$\Re z,\Re w>0$ the actual kernel is
$$
 \langle h_z,h_w\rangle
 =K_\Theta(z,w)
 =\frac{1-\Theta(z)\overline{\Theta(w)}}{z+\bar w}.
$$
All its finite Gram matrices are positive semidefinite. At any right zero
$\rho$, the row at $z=\rho-1/2$ equals the full Hardy row
$1/(z+\bar w)$, since $\Theta(z)=0$. At the distinguished
point $K_\Theta(1/2,1/2)=1-C_*$. RH makes $\Theta=1$ and kills the
entire kernel. A unit-intensity scaling of its interior diagonal would
therefore imply that RH fails. Positive semidefiniteness alone supplies no
point process on an arbitrarily chosen continuum of evaluation parameters.

Keep the same model-space formula and instead take the exponential inner
function $\Theta_0(z)=e^{-z}$. This is the Laplace multiplier for
translation by one time unit. Its complementary kernel is
$$
 K_0(z,w)=\int_0^1 e^{-(z+\bar w)t}\,dt.
$$
The integral supplies the diagonal and the boundary values at once.
At $z=2\pi ix,\ w=2\pi iy$ it equals
$$
 e^{-\pi i(x-y)}\frac{\sin\pi(x-y)}{\pi(x-y)}.
$$
The diagonal value is one. The phases cancel in every finite determinant,
giving the unit-intensity bulk sine correlation determinants. On a bounded
interval $J$, the classical sine-process gap is
$\det(I-\mathbf 1_J K_{\sin}\mathbf 1_J)$.
[BurnolModelKernel](RH/BurnolModelKernel.lean) proves the interior Gram
identity, its RH criterion, the boundary integral identity for the unit
delay and its finite determinants.

The arithmetic process samples right zeros from a fixed set. The sine
process models unfolded positions on the real line. The comparisons above
supply neither a sine limit for actual zeta ordinates nor an estimate
forcing the grouped trace to vanish. Establishing the latter would prove RH.

## Unit-delay window determinant and the actual zero mode

For the unit-delay inner function, the boundary kernel on the unfolded line is
$K_0(x,y)=e^{-\pi i(x-y)}S(x-y)$ with $S(u)=\sin(\pi u)/(\pi u)$ and $S(0)=1$.
The phase is unitary multiplication on a bounded interval. Every minor is real.
On $J=(0,d]$ the ordinary window void is the absolutely convergent series
$$
 \det(I-S_J)=\sum_{k\ge0}\frac{(-1)^k}{k!}\int_{J^k}
                 \det[K_0(x_i,x_j)]_{i,j=1}^k\,d^kx .
$$
[The Lean module](Analysis/UnitDelayFredholm.lean) identifies each coefficient
with the existing stationary sine coefficient and proves convergence to
`sineFredholmVoid` for every $d\ge0$. Its anchored two-row minor is
$1-S(u)^2$. The void shown here is the ordinary stationary void. Conditioning
on a point at the origin gives a different window operator.

For the actual ordinates, put $L_T=\log(T/(2\pi))/(2\pi)$ and sample an
occurrence from $(T,2T]$. At joint phase mode $(0,0)$ all prime characters equal
one, including for primes growing with exponents $1$ and $\sqrt2$.
For $I=[\ell,r]$ remove exactly the self-label and retain tied partners.
If $H_T(I)$ is the signed horizontal argument increment per occurrence, then
`zeroMode_delay_iff_horizontal` identifies the specific missing estimate:
$$
 Z_T(I)\longrightarrow\int_I[1-S(u)^2]du
 \quad\Longleftrightarrow\quad
 H_T(I)\longrightarrow\mathbf1_{0\in I}-\int_I S(u)^2du .
$$
The [fixed-cutoff bound](Analysis/DyadicPrimeGapContourTail.lean) changes
the left statistic by at most
$(r-\ell)\sum_{n>2}\Lambda(n)n^{-2}/(2\pi L_T)$. On a singleton this
error is zero. For $I=\{0\}$ the left side would require the normalized
number of tied partners to tend to zero. That is an open arithmetic assertion.
The [dyadic variance identity](Analysis/DyadicGapVarianceDuality.lean) retains
the signed endpoint contributions, and the [endpoint bound](Analysis/DyadicFujiiEndpointEstimate.lean)
is uniform for physical widths up to one. Fujii's mesoscopic variance theorem,
entered explicitly in the Lean transfer, controls growing triangular averages.
It gives no fixed-radius slope estimate.

### Research update for the linked chats and sites

The two-hour main-branch review began at 10:03 UTC on December 6, 2026 and
covers 08:03–10:03 UTC. The preceding cutoff bound was committed at 07:56 UTC.

| UTC | Commit | Result |
| --- | --- | --- |
| 08:33 | [1fe0e652](https://github.com/Cnoack3/RiemannResearch/commit/1fe0e6520180605b796c831d4e8c44867a61ff41) | Fixed-cutoff horizontal criterion, Fejér differences, and the exact tie count |
| 09:42 | [3ffafdbe](https://github.com/Cnoack3/RiemannResearch/commit/3ffafdbe8fbcad020a8bc6a5708011ec2d3a8cf3) | Hardy range, independent right-zero selections, and the unit-delay sine minors |
| 09:43 | [37fa0dd5](https://github.com/Cnoack3/RiemannResearch/commit/37fa0dd5a1faed2ac60a8f09b1ce20907e62ac54) | Actual dyadic count variance, signed endpoint strips, and the Fujii transfer |

**Handoff.** The arithmetic diagonal on distinct right zeros has empty-set
probability $C_*$ and zero trace exactly under RH. The unit-delay model gives
the ordinary sine Fredholm series and its two-point integrand. The actual
cutoff-two contour still needs the signed horizontal limit above. The highlighted
[GLSS declaration](https://github.com/Cnoack3/RiemannResearch/blob/cb28123333138daaa35692595682bd375b3a3820/RiemannResearch/Analysis/GLSSZeroCounts.lean#L252)
assumes positive-gap PCC and an explicit Fujii upper bound. Its conclusion is
density one of simple critical-line zeros. None of these comparisons proves PCC
or RH for the actual zeros.

## Selected declarations

| Declaration | Conclusion |
| --- | --- |
| `capacity_eq_product`, `physical_hardy_range` | Capacity and the full physical Mellin range |
| `law_isDPP`, `whole_gap` | A probability law and its exact probability of selecting no zero |
| `fredholm_hasProd`, `finite_dets_tendsto_fredholm`, `fredholm_neg_one` | Complex spectral product, determinant convergence and value at the gap parameter |
| `whole_gap_eq_one_iff_RH`, `trace_zero_iff_RH` | Two equivalent RH conditions |
| `residual_inner`, `kernel_posSemidef`, `anchor_defect` | Two-variable formula, Gram positivity and the distinguished diagonal |
| `residual_inner_at_rightZero` | The full Cauchy row at an actual right zero |
| `kernel_zero_iff_RH`, `no_unit_diagonal_limit_of_RH` | Vanishing of the actual kernel and exclusion of unit intensity under RH |
| `delayGram_eq_model`, `delay_boundary`, `delay_boundary_det` | Unit delay and its exact boundary sine determinants |

## Sources

- J.-F. Burnol, [A note on Nyman’s equivalent formulation of the Riemann Hypothesis](https://arxiv.org/abs/math/9910055), Theorem 1.2 and Lemma 2.4.
- R. Lyons, [Determinantal probability measures](https://arxiv.org/abs/math/0204325), on discrete determinantal laws.
- A. Baranov, [Stability of bases and frames of reproducing kernels in model spaces](https://doi.org/10.5802/aif.2165), on the model-space setting.
- B. Fahs and I. Krasovsky, [Sine-kernel determinant on two large intervals](https://doi.org/10.1002/cpa.22147), on sine-process gaps in the GUE bulk limit.
- J. Arias de Reyna and B. Rodgers, [On convergence of points to limiting processes, with an application to zeta zeros](https://arxiv.org/abs/2311.13441), on equivalent formulations of the GUE hypothesis for ordinates.
