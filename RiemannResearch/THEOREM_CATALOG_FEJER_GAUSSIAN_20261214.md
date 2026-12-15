# Centered Fejér ties and uniform critical-layer Gaussian integration

This development separates finite analytic estimates from the remaining
arithmetic upper comparisons. Occurrence counts retain analytic multiplicity
and distinct roots sharing an ordinate.

## Status and scope

| Result | Classification |
| --- | --- |
| Exact finite-measure Fejér Fourier pairing | Unconditional identity |
| Centered dyadic Fejér tie inequality | Unconditional finite inequality |
| Agreement with the existing dyadic tie mean | Unconditional identity for T > 1 |
| Vanishing ties from a centered Fejér upper comparison | Conditional research reduction |
| Uniform shifted-Gaussian integral and rank budget | Unconditional scalar estimates |
| Negative retained-band weights arbitrarily far out | Unconditional theorem |
| Plain cumulative Fejér criterion | Equivalence with RH and analytic simplicity |
| Actual retained-band signed upper comparison | Open |
| Strict cumulative arithmetic upper bound | Open |
| Full rank-uniform critical-layer partition bound | Separate analytic obligations |

Source: the user's DPP Atlas and Infinite Limits Pages, December 14, 2026.
The implementation reuses the exact unfolding, finite covariance, Fourier
normalization and collision certificates. No RH, PCC, GUE or vanishing-tie
premise is used in the finite estimates.

## 1. Centered Fejér identity and ties

For B > 0 define
\[
W_B(\xi)=\frac{(B-|\xi|)_+}{B^2},\qquad
k_B(u)=\operatorname{sinc}^2(\pi Bu).
\]
The code proves the sinc formula, nonnegativity, evenness, continuity,
integrability and exact mass \(\int k_B=1/B\).

Let s be a finite set of occurrence labels, p_i their positions, D=|s|>0,
and let the background be Lebesgue measure on (a,b]. For
\[
Z(\xi)=\sum_{i\in s}e^{-2\pi i\xi p_i}
-\int_a^b e^{-2\pi i\xi x}\,dx
\]
the complete identity is
\[
\begin{aligned}
\int W_B|Z|^2
={}&D+\sum_{i\ne j}k_B(p_j-p_i)
-2\sum_i\int_a^b k_B(y-p_i)\,dy\\
&+\int_{\mathbb R}(b-a-|u|)_+k_B(u)\,du.
\end{aligned}
\]
Both mixed terms and the continuous background are retained. Fubini is
proved for arbitrary finite positive measures before specialization.

Let E(s,p) count ordered distinct labels with equal positions. The pair
sum is at least E(s,p), each mixed row is at most 1/B, and the overlap term
is nonnegative. Therefore
\[
\boxed{\frac1D\int W_B|Z|^2\ge1+\frac{E(s,p)}D-\frac2B.}
\]
The generic centered_kernel_lower proves this for any continuous,
nonnegative, even, integrable unit-at-zero kernel of mass at most M,
with loss 2M.

### Actual zero occurrences

[CenteredFejerTies.lean](Analysis/CenteredFejerTies.lean) uses the actual
ranks in (T,2T], p_i=U(gamma_i), U=theta/pi, and D=N(2T)-N(T).
The declarations actual_fejer_exact and actual_fejer_tie_lower prove
the exact identity and
\[
\boxed{\int W_BP_T\ge1+\frac{E_T}D-\frac2B,\qquad P_T=|Z_T|^2/D.}
\]
Assumptions are exactly D>0, U(T)<=U(2T), and B>0. Ties are physical
equal-height occurrences. No injectivity of U is needed for this lower
bound: a coordinate map preserves every existing tie.

The declaration dyadicTies_div_eq_tieMean identifies E_T/D with the existing
DyadicAnchoredSinePairs.tieMean for T>1.
The declaration tieMean_tendsto_zero_of_fejer_upper proves that B(T) tending
to infinity, with eventual upper bound 1+epsilon for every positive
epsilon, forces this tie mean to zero.

**Open provider:** the centered upper comparison for the actual zeros.
The implication supplies no predetermined successful bandwidth schedule.

## 2. Uniform shifted Gaussian

[UniformShiftedGaussian.lean](Analysis/UniformShiftedGaussian.lean) first
proves exact square completion and
\[
\int_{\mathbb R}e^{-ax^2+bx+d}\,dx
=\sqrt{\frac\pi a}\,e^{d+b^2/(4a)}\qquad(a>0).
\]
Splitting the absolute tilt into its two linear signs gives
\[
\boxed{\int_{\mathbb R}e^{-a(x-m)^2+b|x-m|+d}\,dx
\le2\sqrt{\frac\pi a}\,e^{d+b^2/(4a)}.}
\]
This holds for every real b,d,m. Integrability is proved. The constant
is independent of the moving center.

For c>0, L>0, y>=L, H>=0, the critical-layer substitution yields
\[
\begin{aligned}
I&=\int_{\mathbb R}e^{-cy(x-m)^2-\lambda\log L+
 C\lambda\sqrt H\log L\,|x-m|}\,dx,\\
I&\le2\sqrt{\pi/c}\,L^{-1/2-\lambda}
\exp\left(\frac{C^2\lambda^2H(\log L)^2}{4cL}\right).
\end{aligned}
\]
The code retains the equivalent square-root/exponential expression
before the exact real-power rewrite.

### Explicit decay budget

For L>=1 the division-free condition
\[
C^2\lambda^2H\log L
\le4c(\lambda-\tfrac52-\varepsilon)L
\]
implies
\[
\boxed{L^3I\le2\sqrt{\pi/c}\,L^{-\varepsilon}.}
\]
This includes zero C or lambda; decay requires epsilon>0.
For fixed lambda>5/2, bounded H(log L)^2/L supplies the eventual budget
after choosing 0<epsilon<lambda-5/2.
The Gaussian component also permits H=o(L/log L).
A constant multiple of L/log L must satisfy the coefficient budget,
and the intermediate layer has its own condition.

### Application hypotheses

The declaration critical_layer_exponent_le records the pointwise
majorization from
\[
g(x)\ge c(x-m)^2,\qquad
f(x)\ge1-C\sqrt H|x-m|,
\]
with y>=0, lambda>=0 and L>=1. These bounds must hold on the region being
estimated.

For g_H=q-kappa_crit f_H, the quadratic gap is an outer-region statement:
g_H(0)=g_H(x_H)=0. Only the Gaussian majorant is integrated over the full
line. The rank-independent gap, F_H comparable to H^(-1/2), the small-layer
O(H/L) estimate and the full layer-cake provider remain separate
obligations. No Tracy-Widom law or RH conclusion follows from this scalar step.

## 3. The original signed weight and a nonnegative alternative

The actual dilation weight is
\[
w_r(\xi)=\widehat t_{2r}(\xi)-\tfrac32\widehat t_r(\xi).
\]
[RetainedBandWeight.lean](Analysis/RetainedBandWeight.lean) proves, for r>0,
\[
\boxed{w_r((2n+1)/(2r))=-\frac{6r^2}{\pi^2(2n+1)^2}<0.}
\]
Negative weights occur beyond every real cutoff for every fixed positive
width. This concerns the deterministic Fourier weight, not a counterexample
to a statement about the actual zero periodogram.

An upper bound for the periodogram alone does not establish the signed
comparison. On negative-weight regions, a periodogram below the sine form
factor contributes positively to the signed defect.

The existing [UnfoldedSpectralTail](Analysis/UnfoldedSpectralTail.lean)
controls the absolute omitted tail by K/B. Its BandUpper remains the open
provider: for each fixed positive rational r and each positive epsilon,
arbitrarily large fixed B must give an eventual signed retained-band
integral at most epsilon. B is fixed before the height limit.
The available O(r) bound does not give arbitrary epsilon at fixed r.

### Reconciliation with the newer nonnegative power comparison

The preceding sign obstruction concerns the original weight w_r. A concurrent
upstream development in
[PositiveSpectralDilation](Analysis/PositiveSpectralDilation.lean) supplies
the different weight
\[
Q_{c,r}(\xi)=c\widehat t_r(\xi)-\widehat t_{2r}(\xi)
=(c-4\cos^2(\pi r\xi))\widehat t_r(\xi)\ge0
\quad(c\ge4).
\]
For 4<c<16, the new positive comparison is also equivalent to dyadic GUE2.
Thus the negative lobes of the original test are avoidable; they are not an
obstruction to every possible spectral proof.

[PositivePowerCriterion](Analysis/PositivePowerCriterion.lean) centers the
power below |xi|=1 and uses the raw occurrence power above it.
[IntegerPowerTests](Analysis/IntegerPowerTests.lean) reduces the remaining
comparison to IntegerPowerUpper 8: for every fixed positive rational r,
every integer n>=1, and every epsilon>0,
\[
\operatorname{bandPower}(8,T,r,n)
\le M_8(r)+\varepsilon
\quad\text{eventually as }T\to\infty,
\]
where M_8(r) is the **full** sine-model integral.

[SmallWidthPower](Analysis/SmallWidthPower.lean) already proves the
unconditional, simultaneous bounds
\[
\operatorname{bandPower}(8,T,r,B)\le KBr^2,
\qquad
Br\le\delta\implies
\operatorname{bandPower}(8,T,r,B)\le\tfrac12M_8(r).
\]
The latter holds for r>=0 and B>=1 with one eventual height threshold.
At fixed r>0 it permits only B<=delta/r, so it does not establish the
arbitrarily large fixed-cutoff comparison. The preferred next analytic
target is this nonnegative IntegerPowerUpper 8 provider. Its complete
assertion remains equivalent to dyadic GUE2.

These upstream results were introduced in commit
943717fc5fb241ee3ce5d271458d31ffc8483e5c. They were reconciled during the
publication of the Fejer/Gaussian development; they are not additional
theorems proved in the four new modules above.

## 4. The strict cumulative criterion includes simplicity

The plain cumulative energy is
\[
A_T(R)=\frac1R\int_{-R}^{R}(1-|u|/R)
\left|\sum_{\gamma_i\le T}e^{iu\gamma_i}\right|^2du.
\]
It is the existing actualTriangularEnergy and counts every occurrence.
[CumulativeFejerCriterion.lean](Analysis/CumulativeFejerCriterion.lean)
proves the fixed-height limit
\[
A_T(R)\longrightarrow C_T=\sum_\gamma m_\gamma(T)^2
\quad(R\to\infty),
\]
then the finite and cofinal certificate equivalences.

For cycles bandwidth B, normalizedCumulativeFejer T B is A_T(2pi B)/N(T).
The cofinal strict inequality
\[
A_T(2\pi B)/N(T)<1+2/N(T)
\]
is equivalent to **RH and analytic simplicity of every nontrivial zero**.
Positivity of N(T) is explicit. This plain statistic has no Cauchy pair weight.

Write A_T(R)-N(T)=E_T+U_T(R), where E_T=C_T-N(T) is an even nonnegative
integer and U_T(R)>=0. The existing
[finite-gap remainder](Analysis/OrdinateCollisionRemainder.lean) gives
\[
U_T(R)\le\frac{4(N(T)^2-C_T)}{R^2\delta_T^2}
\]
for a positive lower bound delta_T on unequal-height gaps.
Increasing R suppresses U_T and leaves E_T unchanged.
The arithmetic target is the absolute inequality E_T+U_T(R)<2;
a normalized limit of one does not give this strict bound.

The existing
[bandwidth obstruction](Analysis/ActualZeroTriangularIntegral.lean)
excludes 0<R<=c log T for 0<c<1/(4pi) at all sufficiently large T.
In cycles units it excludes 0<B<=c' log T for 0<c'<1/(8pi^2).

**Open provider:** prove the strict cumulative upper bound from arithmetic.
This development proves neither RH nor simplicity.
