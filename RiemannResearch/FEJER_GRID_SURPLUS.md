# A sharper finite Fejér grid certificate

This extends the finite positive frequency certificate introduced in commit
`8ab97abb9373cc2a8b525964562a603d34e4a662`.
The sharper quadrature estimate is unconditional. The cofinal strict
arithmetic certificate remains open and equivalent to RH.

The subsequent [alias-cell extension](FEJER_ALIAS_GRID.md) removes the
diameter condition from the sufficient mesh. The estimates below remain valid
on their stated diameter mesh; the extension treats all alias cells explicitly.

## Conventions and exact identities

Every nontrivial zero with `0 < Im ρ ≤ T` occurs once for each copy of its
analytic multiplicity. Denote this finite occurrence family by `Copies T`,
its ordinates by `γᵢ`, and its size by `N = Ncount 0 T`. Different occurrences
may have equal ordinates. Put

\[
w(d)=\frac4{4+d^2},\qquad
P_T(u)=\sum_{i,j}w(\gamma_i-\gamma_j)
                      \cos(u(\gamma_i-\gamma_j)).
\]

Thus `P_T(u) = (pairSum (copyOrdinate T) u).re`; in particular the raw
zero-frequency Cauchy energy is `P_T(0)`, without division by the main zero
count. The Cauchy Gram identity proves `P_T(u) ≥ 0` for all real `u`.

For `T > 1`, `R > 0`, physical bandwidth `W = R log T`, and integer `M > 0`,
put `h = W/M` and

\[
G_{T,R,M}=\frac1{M^2}\sum_{a,b=0}^{M-1}P_T((a-b)h),
\qquad
E_T(W)=\sum_{i,j}w(d_{ij})\operatorname{sinc}^2(Wd_{ij}/2).
\]

The repository's exact normalization is

\[
E_T(W)=\frac{T\log T}{2\pi}\operatorname{fejerFormFactor}(T,R).
\]

Regrouping the finite sums gives

\[
G_{T,R,M}-E_T(W)
=\sum_{i,j}w(d_{ij})
 \left[K_M(hd_{ij}/2)-\operatorname{sinc}^2(Wd_{ij}/2)\right],
\]

where `K_M = gridKernel M`. This identity retains every ordered pair.
The new declaration `fejerArithmeticGridEnergy_surplus_eq` records it.

## The pointwise improvement

The subdivision identity is exact, including zero and aliased frequencies:

\[
\operatorname{sinc}^2(Mx)=K_M(x)\operatorname{sinc}^2(x).
\]

The elementary sine lower bound gives

\[
1-x^2/6\le\operatorname{sinc}x,
\qquad
1-\operatorname{sinc}^2x\le x^2/3.
\]

For `|x| ≤ 1`, this implies `sinc x ≥ 5/6`, and hence
`sinc² x ≥ 25/36`. When `x ≠ 0`,

\[
\begin{aligned}
K_M(x)-\operatorname{sinc}^2(Mx)
&=\frac{\sin^2(Mx)}{M^2}
  \frac{1-\operatorname{sinc}^2x}{x^2\operatorname{sinc}^2x}\\
&\le\frac{12\sin^2(Mx)}{25M^2}.
\end{aligned}
\]

For `x = 0`, `K_M(0) = 1 = sinc²(0)`, so both the surplus and this upper
bound are exactly zero. No division by zero is used. In Lean the new
declarations are `gridKernel_zero`, `sinc_sq_defect_le`,
`sinc_lower_on_unit`, and `gridKernel_sub_sinc_sq_sin_bounds` in
`Analysis/FejerFrequencyGrid.lean`.

## Application to all actual zero pairs

Because `0 < γᵢ ≤ T`, every difference satisfies `|dᵢⱼ| ≤ T`. Consequently,
the diameter condition

\[
M\ge WT/2
\]

puts every `x = hdᵢⱼ/2` in the interval `[-1,1]`. Writing
`Δ = G_{T,R,M} - E_T(W)`, the pointwise theorem yields

\[
0\le\Delta\le\frac{12}{25M^2}
 \sum_{i,j}w(d_{ij})\sin^2(Wd_{ij}/2)
\le\frac{12P_T(0)}{25M^2}.
\]

These are `fejerArithmeticGridEnergy_surplus_sin` and
`fejerArithmeticGridEnergy_surplus_cauchy`. In particular every tied pair
has zero quadrature error, even if the two occurrences come from different
complex zeros.

Retaining the oscillation gives the exact auxiliary identity

\[
\sum_{i,j}w(d_{ij})\sin^2(Wd_{ij}/2)
=\frac{P_T(0)-P_T(W)}2.
\]

Therefore the stronger checked two-tap bound is

\[
\Delta\le\frac6{25M^2}\bigl(P_T(0)-P_T(W)\bigr).
\]

This is `fejerArithmeticGridEnergy_surplus_two_taps`. The existing
nonnegativity theorem immediately implies the further corollary
`Δ ≤ 6 P_T(0)/(25 M²)`.

## Local counts and absolute error

The existing theorem `MontgomeryLocalMass.exists_actual_cauchy_row_bound`
supplies an absolute constant `C > 0` such that

\[
\sum_j w(y-\gamma_j)\le C\log(T+3)
\]

for every real `y` and every nonnegative `T`. Its proof counts occurrences
in unit cells and sums a summable inverse-square envelope. It imposes no
RH, simplicity, pair-correlation, or zero-separation premise. Summing the
row bound, or specializing its proved Gram consequence, gives

\[
P_T(0)\le C N(T)\log(T+3).
\]

The new `exists_actual_zero_frequency_bound` and
`exists_actual_zero_frequency_bound_log` record this bound and its
`N(T) log T` form for `T ≥ 9`. It follows uniformly over every permitted
`R,M` that

\[
\Delta\ll\frac{N(T)\log T}{M^2}.
\]

The Lean theorem `exists_fejerArithmeticGridEnergy_surplus_le_local_count`
uses `log(T+3)` and a positive absolute constant. Together with the existing
`N(T) ≪ T log T` provider and the diameter condition, this gives

\[
\Delta\ll\frac1{R^2T}.
\]

The declaration
`exists_fejerArithmeticGridEnergy_surplus_le_inverse_height` makes this
uniform inequality explicit for `T ≥ 9`, positive `R`, and admissible `M`.
For fixed `R > 0`, it is a vanishing **absolute** error. If `R` varies,
vanishing follows under `R(T)² T → ∞`; no such conclusion is asserted
without a condition on `R`.

## Choosing the mesh

For an absolute surplus allowance `ε > 0` and a certified upper bound
`B₀ ≥ P_T(0)`, the sufficient conditions are

\[
M\ge WT/2,\qquad M^2\ge\frac{12B_0}{25\varepsilon}.
\]

The formal declaration `fejerArithmeticGridEnergy_surplus_le_budget`
uses the equivalent denominator-free condition
`12 P_T(0) ≤ 25 ε M²`. A convenient integer choice, with strict slack, is

\[
M=1+\left\lceil\max\left\{WT/2,
             \sqrt{12B_0/(25\varepsilon)}\right\}\right\rceil.
\]

The two-tap estimate permits replacing `12 B₀` by `6 B₀`, or by a
certified upper bound for `6(P_T(0)-P_T(W))`. This optimizes the sufficient
size furnished by these estimates, up to integer rounding; it is not a
claim that no smaller quadrature can work.

With the local-count upper bound, the sufficient scale is

\[
M\asymp\max\{WT,\sqrt{N(T)\log T/\varepsilon}\}.
\]

For fixed positive `R` and fixed `ε`, the first term eventually dominates,
so `M ≍ R T log T` suffices. At this mesh the previous bound
`N(N-1)W²/(3M²)` was only `O(log² T)`, whereas the new bound is `O(1/(R²T))`.
Using the previous estimate to force a fixed error would require a
sufficient mesh of order `R T log² T / sqrt(ε)`.

The product-index definition uses `M²` terms, but only `2M-1` distinct
frequency taps:

\[
G_{T,R,M}=\frac1{M^2}\left[
  M P_T(0)+2\sum_{\ell=1}^{M-1}(M-\ell)P_T(\ell W/M)\right].
\]

Since every tap is nonnegative, there is also a necessary cost:

\[
G_{T,R,M}\ge P_T(0)/M.
\]

The declaration `fejerArithmeticGridEnergy_ge_zero_tap` proves this lower
bound. A successful strict certificate must therefore satisfy
`P_T(0) < M(A_T+2)`, where `A_T` is the analytic diagonal below.

## The remaining cofinal strict certificate

Distinguish three counts:

\[
N_T=\sum_\rho m_\rho,\qquad
A_T=\sum_\rho m_\rho^2,\qquad
C_T=\sum_\tau\left(\sum_{\rho:\,\Im\rho=\tau}m_\rho\right)^2.
\]

The first two sums range over distinct complex zeros in the cutoff, and
the third ranges over distinct ordinates. In Lean, `A_T` is
`analyticPairCount T` and `C_T` is `actualCollision T`. One cannot replace
`A_T` by `N_T` without an additional simplicity assertion.

Let `K_T = C_T-A_T`; it counts ordered equal-ordinate pairs of distinct
complex zeros, with all multiplicity weights. Let

\[
S_T(W)=\sum_{d_{ij}\ne0}w(d_{ij})\operatorname{sinc}^2(Wd_{ij}/2).
\]

The exact decomposition is

\[
G_{T,R,M}-A_T=K_T+S_T(W)+\Delta_{T,R,M},
\qquad K_T,S_T(W),\Delta_{T,R,M}\ge0.
\]

An off-line zero has a distinct reflected zero at the same ordinate.
The two orientations give `K_T ≥ 2` whenever that zero is admitted. The
new surplus estimate is zero on these tied pairs; a finer mesh cannot
reduce their contribution to the energy.

At each fixed `T`, the finite different-ordinate sum tends to zero as
`W → ∞`. A quantitative deterministic inequality is

\[
S_T(W)\le\frac4{W^2}
 \sum_{d_{ij}\ne0}\frac{w(d_{ij})}{d_{ij}^2}.
\]

The sum is finite at each cutoff, but local zero counts alone do not give
a uniform useful upper bound on this inverse-gap quantity. Two distinct
ordinates can be arbitrarily close while satisfying the same unit-cell
occupancy bound.

The repository already supplies an explicit fixed-cutoff resolution:

\[
B_T=\operatorname{fejerGapBudget}(T)
 =\frac4{(\log T)^2}\sum_{d_{ij}\ne0}\frac{w(d_{ij})}{d_{ij}^2},
\qquad R_*(T)=\sqrt{B_T+1}.
\]

`MontgomeryFejerResolution.lean` proves `S_T(R log T) ≤ B_T/R²` and that
`R ≥ R_*(T)` puts this remainder below one. The sharper grid estimate
upgrades this to a finite-frequency unit interval. Let `D` be the positive
constant in the new uniform bound `Δ ≤ D/(R²T)`. For `T ≥ 9`, `T > D`,
`R ≥ R_*(T)`, and `M ≥ R T log T/2`,

\[
S_T(R\log T)+\Delta
\le\frac{B_T+D/T}{R^2}
<\frac{B_T+1}{R^2}\le1.
\]

Consequently,

\[
\boxed{K_T\le G_{T,R,M}-A_T<K_T+1.}
\]

The declaration
`exists_fejerArithmeticGridEnergy_collision_unit_interval` proves this
unconditionally. Thus a sufficiently fine finite grid at the already
prescribed resolving radius identifies the exact distinct-zero collision
count in its unit interval. Its value `K_T = 0` is still the unresolved
arithmetic assertion; the interval theorem does not make that value zero.

The unresolved task is to produce cofinally actual arithmetic tap bounds
whose positive weighted sum is strictly less than `A_T+2`. The previously
proved `cofinal_fejerArithmeticGrid_lt_two_iff_RH` identifies exactly this
statement with RH. The new margin theorem makes a sufficient error
allocation explicit: if `E_T(W)+ε < A_T+2` and the stated mesh budget
holds, the finite grid also lies below `A_T+2` and every zero in that
cutoff is on the critical line. The strict continuous margin is an
explicit hypothesis, not a newly discharged arithmetic estimate.

An `o(N(T))` error or a relative `o(1)` statement cannot replace this
absolute threshold. No RH or simplicity conclusion is claimed here.

## Sources and formalization status

- Source of the sharpened pointwise argument: user-provided argument,
  December 3, 2026. The finite-sum improvements and mesh consequences are
  deductions spelled out above.
- Montgomery, *The pair correlation of zeros of the zeta function* (1973),
  [original paper](https://websites.umich.edu/hlm/paircor1.pdf): Cauchy weight
  and Fourier-triangle conventions. Its fixed-support asymptotic assumes
  RH and is not used as an unconditional strict-certificate provider.
- Baluyot, Goldston, Suriajaya, and Turnage-Butterbaugh, *Pair Correlation of
  Zeros of the Riemann Zeta Function I: Proportions of Simple Zeros and
  Critical Zeros*, [arXiv:2501.14545v3](https://arxiv.org/html/2501.14545v3),
  Section 2.2, equations (2.1)-(2.4): classical unconditional local counts
  and Cauchy-energy estimates with multiplicities. The separate box
  hypotheses used for the paper's proportion theorems are not imposed here.
- Lean source modules: `Analysis/FejerFrequencyGrid.lean`,
  `Analysis/MontgomeryLocalMass.lean`, and
  `Analysis/MontgomeryFejerArithmeticGrid.lean`. Publication is gated by
  the managed complete-project Bazel/BuildBuddy checkpoint.
