# Selberg density formalization: theorem catalog supplement

28 October 2026. See [proof route and remaining obligations](RH/SelbergDensityFormalization20261028.md).

**Status.** The published uniform quarter estimate still takes an analytic source as a Lean premise. The actual inclusive count, the arithmetic mollifier diagonal and the near-line transfer depend on different inputs.

## Exact tests for moving slope two

**Status.** The target `MovingSlopeTwoExcess (75 / 14)` is open.
The reductions and the exterior estimate below use no density conjecture.

Write $L=\log T$, $x=(v-1/2)L$, and
$F_T(v)=\sum_{0<\gamma\le T}(\beta-v)_+$ with multiplicity.
[ActualMovingExcessGrid](Analysis/ActualMovingExcessGrid.lean) proves
`moving_excess_iff_grid` for $B>0$. The analytic input is equivalent
to a single bound, uniform for all sufficiently large $T=2^j$ and integers
$1\le k\le B\log L$,
\[
 F_T(1/2+k/L)\le D T e^{-2k}.
\]
The forward proof removes the additive cap and the constant lower
displacement, then sums dyadic windows with a uniform geometric ratio.
The converse rounds the height upward and the displacement downward.

[ActualMovingExcessLocalization](Analysis/ActualMovingExcessLocalization.lean)
proves the unconditional estimate at $s=1/2+c\log L/L$,
$c=3(B+1)/2$, by integrating the Ingham bound,
$F_T(s)\ll T L^{-2B}$. For $m>c$, the entire contribution to a lower
strike from zeros at or beyond $1/2+m\log L/L$ is at most
$m/(m-c)$ times $F_T(s)$. This includes the full plateau and all
boundary ties. Thus the remaining weighted sum can be restricted to the
open interval between the test strike and that last abscissa.

| Detector | $c$ | $m$ | Exact declarations |
| --- | --- | --- | --- |
| $75/14$ | $267/28$ | $10$ | `moving_75_14_iff_inner_ten`, `moving_75_14_iff_signed` |
| $13/7$ | $30/7$ | $5$ | `moving_13_7_iff_inner_five`, `moving_13_7_iff_signed` |

[ActualMovingSignedLog](Analysis/ActualMovingSignedLog.lean) gives a
second equivalent criterion on the same grid. For $a=1/2+k/L$, choose
a common upper height $T<U<T+1$, and regular lines
$1/2\le l\le a<s\le r\le2$ with $r-l\le3(s-a)$.
One fixed lower height $4<H<5$ is used. The open signed estimate is
\[
 \int_H^U \log|\zeta(l+it)|\,dt -
 \int_H^U \log|\zeta(r+it)|\,dt \le D T e^{-2k}.
\]
One choice per grid point suffices. Both horizontal cap errors are
controlled by the proved adjacent Littlewood formula. The converse
allows all extra zeros introduced by increasing the upper height.

## A shorter polynomial test for the moving detector

[ActualMovingBlockGrid](Analysis/ActualMovingBlockGrid.lean) proves
`moving_excess_iff_block_grid`. Equivalently, it suffices to bound
$W_T(\sigma_k)=F_T(\sigma_k)-F_{T/2}(\sigma_k)$ by $D T e^{-2k}$ for
$T=2^j$ and $2\le k\le B\log L$, where $\sigma_k=1/2+k/L$.
Two consecutive blocks with the same integer strike cover every real
block above the fixed lower displacement. This avoids an iteration of
rounding losses.

[ConreyBaluyotMovingCutoff](Analysis/ConreyBaluyotMovingCutoff.lean)
sets $y=\exp(L-L/k)$ and $N=\lceil 10 y L\rceil$. Lean proves
$y^{-2k/L}=e^2 e^{-2k}$ and $N L^A\le T$ eventually for every fixed
real $A$, uniformly on this grid. The exponent of $T$ in $y$ still
approaches one. A theorem for a single smaller fixed exponent would
require further uniformity.

[ConreyBaluyotMovingExcess](Analysis/ConreyBaluyotMovingExcess.lean)
uses the actual normalized Mellin coefficients $a_n(\sigma_k,y)$ in
\[
 M_{T,k}=\int_{T/2}^{T}\left|\zeta(\sigma_k+it)
       \sum_{1\le n\le \min(\lfloor y^2\rfloor,N)}
       a_n(\sigma_k,y)n^{-\sigma_k-it}\right|^2\,dt .
\]
**Unconditional.** `eventually_movingMoment_detector` proves
$4\pi W_T(\sigma_k)\le M_{T,k}-T/2+C\log T$ for all sufficiently
large real $T$. Clipping the longer polynomial costs at most 1458
in the integral. In particular `eventually_movingMoment_lower` gives
$M_{T,k}\ge T/2-C\log T$.

**Open sufficient input.** `MovingMomentUpper B` asks only for
$M_{T,k}-T/2\le K T y^{-2k/L}$ at the indicated dyadic points,
with one $K$ across the grid. The implication at $B=75/14$ is
`moving_75_14_of_clipped_moment`. No converse for this particular
mollifier is asserted. The two zero-sum grids and the signed logarithm
criterion above are equivalences.

### The linear term is controlled unconditionally

Write $P_{T,k}(t)$ for the product inside the integral, $N_*$ for its
actual integer cutoff, and put
\[
 J=\int_{T/2}^T(P_{T,k}(t)-1)\,dt,\qquad
 E=\int_{T/2}^T |P_{T,k}(t)-1|^2\,dt .
\]
[MovingZetaBoundary](Analysis/MovingZetaBoundary.lean) bounds zeta on
the two horizontal edges by $16\sqrt{T}$ using Euler summation at
$\lceil T\rceil$. [ConreyBaluyotMovingFirstMoment](Analysis/ConreyBaluyotMovingFirstMoment.lean)
shifts the product minus one to real part two. The integral on the
right edge is bounded independently of the height and the length.
The two horizontal sides give $|J|\ll\sqrt{T N_*}$.

[ConreyBaluyotMovingEnergy](Analysis/ConreyBaluyotMovingEnergy.lean)
proves `moving_linear_log_saving`, so $|J|\ll_{A,B}T/L^A$ for every fixed
$A$, uniformly over the moving grid. The exact identity is
$M_{T,k}-T/2=E+2\Re J$. Thus `moving_moment_iff_energy` gives a
two-way passage between the clipped upper moment and
`MovingEnergyUpper B`, the estimate $E\ll T e^{-2k}$.
At $75/14$, `moving_75_14_of_energy` deduces the detector from
this **open** positive mean square. No estimate for the latter is
implicit in the linear cancellation.

## Why passing through slopes below two needs uniform control

[MovingExcessProfileBarrier](Analysis/MovingExcessProfileBarrier.lean)
first gives the unconditional bound for the actual excess on the
whole requested strip. `moving_excess_with_log_loss` gives
$W_T(v)\ll T e^{-2x} L^{2+2B/3}$, with $x=(v-1/2)L\le B\log L$.
At $75/14$ the extra factor is $L^{39/7}$. This quantifies the
gap in this particular upper bound.

[ActualMovingAnalyticComparison](Analysis/ActualMovingAnalyticComparison.lean)
combines this estimate with the actual clipped energy. Write $R=T e^{-2k}$.
With no moment assumption `moving_analytic_comparison` proves
\[
  4\pi W_T(\sigma_k)
  \le \min\{D R L^{2+2B/3},\ E+C R/L\}.
\]
The error on the energy side saves a full log relative to the target.
The bound holds for every sufficiently large real $T$ and every
integer $2\le k\le B\log L$.

The integer profile file proves `one_log_profiles_insufficient` for abstract
block counts.
For every $B>0$ and every proposed constant $D$ there is an integer
$k\ge2$ such that for all sufficiently large $T$, $k\le B\log L$.
Put all the points of one block at
\[
 \beta=\tfrac12+(k+1)/L,\qquad
 m=\lfloor k e^{-2(k+1)} T L\rfloor .
\]
For every $0\le a<2$, their right count is bounded by
$T L e^{-a(\sigma-1/2)L}/(2-a)$, simultaneously. It also satisfies
the one-log Ingham curve with constant 8 at lower height $T/2$.
But $m(\beta-\sigma_k)>D T e^{-2k}$. The family of upper bounds
alone therefore cannot supply the missing uniform constant. This is
a statement about integer block profiles. It gives no counterexample
for zeta and uses none of zeta's further analytic structure.

## Overlap improves the shrinking detector

Put $L=\log T$ and $x=(\sigma-1/2)L$. The proved Ingham–Littlewood
profile bounds the count by $FTL^3 e^{-4x/3}$. For $x\ge d\log L$ it
therefore gives $FTL^{1-r}e^{-ax}$ whenever $(4/3-a)d\ge2+r$.
[ActualMovingDetectorOverlap](Analysis/ActualMovingDetectorOverlap.lean)
proves this implication unconditionally in `eventually_ingham_moving_outer`.

**Conditional.** Assume `MovingSlopeTwoExcess B`. At $x=B\log L$
the detector gives $CTL^{1-2B}$. Monotonicity keeps this bound up to the
Ingham switch. The required condition is $ad+r\le2B$. For $r=0$ take
$d=3(B+1)/2$ and $a=4B/(3(B+1))$. Thus $B=75/14$ gives $100/89$,
and $B=13/7$ gives $13/15$. These improve the earlier sufficient slopes
below. The analytic detector remains open.

## Shrinking slope-two excess and global subcritical density

**Conditional research reduction.** Let $L=\log T$. The new hypothesis
`MovingSlopeTwoExcess B` requires the dyadic detector only at
$A/L\le v-1/2\le\min(1/4,B\log L/L)$. It retains the additive
$E\log T$ term. The proof in
[ActualMovingSlopeTwoDetector](Analysis/ActualMovingSlopeTwoDetector.lean)
gives a cumulative one-log count there. Every fixed compact detector
through $b>1/2$ implies this moving input for each fixed $B$.

[ActualMovingDetectorDensity](Analysis/ActualMovingDetectorDensity.lean)
proves `MovingSlopeTwoExcess.uniform`. If $B\ge0$, $a\le4/3$ and
$(4/3-a)B\ge3$, the moving hypothesis gives full-strip
`UniformSelbergDensity a`. The verified Ingham profile has logarithmic
power at most four, so three extra logarithms must be absorbed. At
$B=75/14$, equality gives $a=58/75$. The same input gives the local
FMZ bound in the [FMZ catalog](THEOREM_CATALOG_FMZ_20261028.md).
The shrinking detector is **open**. This calculation does not replace
the compact input for the full-strip $8/5$ assembly.

## Compact slope-two detector and one-log Ingham assembly

**Conditional research reduction.** [ActualSelbergDetectorIngham](Analysis/ActualSelbergDetectorIngham.lean)
proves the exact margin `slopeTwo_detector_margin`. For $4/3<a<2$, the
Ingham exponent meets the target at $c=2-2/a$. Inclusive monotonicity
lets the slope-two detector stop at $b=(3a-2)/4$.
`uniformSelbergDensity_of_two_detectors` takes both
`SlopeTwoDetectorExcess b` and `DyadicInghamDetectorExcess` as **open**
analytic inputs. The latter supplies `DyadicInghamOneLog`.
`SlopeTwoDyadicWindows.of_strict_overlap` uses the proved Ingham bound
when the detector extends strictly past $b$. Hence at $a=8/5$ the detector
through $7/10$ suffices with one-log Ingham, and any fixed extension
beyond $7/10$ suffices alone. The dyadic power floor is $1/5$.
Neither statement supplies a detector or a slope-two endpoint.

## Physical detector levels for a variable compact strip

**Conditional research reduction.** In
[ActualSlopeTwoFiniteLargeValues](Analysis/ActualSlopeTwoFiniteLargeValues.lean),
`compact_windows_of_middle_dyadic_levels` works up to any fixed $b<1$.
The last test scale is $S^{b-1/2}$, and it suffices to check dyadic
amplitudes through $S^{2b-1}$. For $8/5$,
`uniformSelbergDensity_eight_fifths_of_middle_dyadic_levels` uses $b=7/10$
and amplitudes through $S^{2/5}$. The existing endpoint route still uses
$b=4/5$ and the separate far strip.

**Open** are the contour estimate `MiddleQuarticContourComparison b`,
the physical $4/3$ moment, the weak-square level bounds for the same
middle inverse, and one-log Ingham at exact contact. With a fixed
$b>7/10$, `SlopeTwoDyadicWindows.of_strict_overlap` removes the last input
at $8/5$. Reaching slope two requires a right-strip estimate.

## The endpoint and the right strip

**Conditional research reduction.** Put $p=2(1-\sigma)$.
[ActualSlopeTwoRightWindows](Analysis/ActualSlopeTwoRightWindows.lean)
proves `dyadic_power_log_increment` and the uniform comparison
\[
T^p(1+p\log T)\ \le\ \frac{2}{\log 2}
 \left(T^p\log T-(T/2)^p\log(T/2)\right)
 \quad (0\le p\le1,\ T\ge1).
\]
`SlopeTwoRightWindows.count` sums this bound including the finite
initial interval. The constant stays bounded as $p$ decreases to zero.
`uniformSelbergDensity_two_of_detector_right_windows` needs both
`SlopeTwoDetectorExcess b` on the compact strip and
`SlopeTwoRightWindows b` above $b$. Both **remain open**. The
right-strip condition costs $O(T^p)$ at $p\log T=O(1)$ and allows
$O(T^p\log T)$ away from the boundary. This implication is sufficient
only. No estimate at a fixed subcritical slope supplies either input.

## The diagonal and the best quarter coefficient

- [Exact radical cutoff](Analysis/SelbergRadicalDiagonal.lean) proves the retained and discarded Dirichlet mass and the bound `optimal_diagonal_excess_le`. The upper bound has coefficient one for every integer length greater than one and every real order greater than one.
- [Actual moving thresholds](Analysis/ActualSelbergDiagonalCounts.lean) proves the exact Ingham surplus criterion with a height-dependent tilt. The theorem at every fixed tilt below 8/7 on arbitrary diverging microscopic displacements takes Baluyot’s density range as a premise.
- [The maximum at the critical line](Analysis/SelbergQuarterAnchor.lean) proves the strict half-total bound and the exact maximizing abscissa from the fixed-strike Conrey estimate, the 5/12 critical-line proportion and one Selberg slope above one quarter. Its general coefficient covers every subcritical tilt with the corresponding published Selberg slope.
- [Lamzouri’s proportion](Analysis/SelbergLamzouriTilt.lean) gives a quarter coefficient strictly below 0.271749 on the punctured strip and a unique critical-line maximum at the rational tilt 169/210. The native deductions take the 67.25% critical-line lower proportion as a premise.
- [The paper proof](RH/SelbergRadicalDiagonalAndQuarter.md) derives the uniform square-root remainder and relative asymptotic for the optimal arithmetic diagonal, and evaluates the general subcritical coefficient with the published critical-line proportion.

## Analysis/ActualZeroSelbergDensity.lean

- `ConreyBaluyotDensityHypothesis`: the explicit proposition
  `∀ a : ℝ, 0 < a → a < 8 / 7 → UniformSelbergDensity a`, citing Baluyot's
  proof of the theorem announced by Conrey. The endpoint is excluded and
  constants may depend on a.
- `ConreyBaluyotDensityHypothesis.classical`: checked extraction of the
  classical `UniformSelbergDensity (1 / 4)` premise.
- `ConreyBaluyotDensityHypothesis.one`: checked extraction of exponent 1.

The selectors and downstream ordinate deductions are **conditional research
reductions**. The domain-specific density input is Open in Lean and
deliberately deferred, although it is an unconditional theorem in the
literature. The classical consumers are not strengthened to require the
whole range: pass `hDensity.classical` only when the stronger hypothesis
is available. No proof of the density hypothesis itself is claimed.

## Analysis/ActualSelbergDensityAssembly.lean

Established unconditional endpoint and transfer lemmas:

- `selbergDensityBound_mono_exponent`
- `uniformSelbergDensity_mono`
- `uniformSelbergDensity_zero`
- `exists_selberg_form_on_logarithmic_strip`
- `rightInclusiveCount_antitone`
- `selbergDensityBound_of_partial`
- `uniformSelbergDensity_quarter_of_five_sixteenths`
- `selberg_shift_count_exact`
- `densityWindow_le_of_shifted_logExcess`
- `selberg_shift_optimal`

The partial-strip and shifted-log-excess consumers are **conditional research
reductions** when invoked as Selberg estimates: their displayed analytic
source estimates are open. The zero-exponent provider is unconditional but
gives no sigma-dependent power saving. The narrow-strip estimate has the
essential restriction (sigma-1/2)log T <= A.

## NumberTheory/DivisorIncidence.lean

- `moebius_right_inverse`: the finite divisor incidence right inverse,
  deduced from the established left inverse and finite matrix algebra.

## Analysis/SelbergMollifierOptimization.lean

- `diagonalMass`
- `diagonal_completion`
- `diagonal_lower_bound`
- `diagonal_optimizer_normalized`
- `divisorCoordinate`
- `divisorCoordinate_moebius_normalization`
- `divisorEnergy`
- `divisorEnergy_completion`
- `sum_gcd_divisors_eq`
- `gcdKernel_energy_eq`
- `divisorInverse`
- `divisorCoordinate_inverse`
- `cutoffSet`
- `cutoffMass`
- `cutoffTarget`
- `cutoffOptimizer`
- `cutoffOptimizer_eq_zero_above`
- `cutoffOptimizer_one`
- `divisorCoordinate_eq_zero_above`
- `cutoffEnergy_completion`
- `cutoffEnergy_lower_bound`
- `cutoffEnergy_optimizer`
- `cutoffSet_factorial`
- `cutoffMass_factorial`
- `gcd_energy_eq_totient`
- `one_le_totient_cutoffMass`
- `totient_cutoff_optimizer`

Finite exact identities and minimization statements, with their displayed
nonzero/positive-weight hypotheses. The totient specialization discharges
these weight premises for the ordinary gcd kernel. The cutoff is genuinely
n<=X, not a larger divisor lattice. No zeta-integral estimate is assumed or
concluded.

## Analysis/ComplexLogSecondMoment.lean

- `logSecondMomentDefect`
- `integral_log_norm_second_moment_exact`
- `log_norm_le_half_sq_sub_one`
- `logSecondMomentDefect_nonneg`
- `integral_log_norm_le_half_second_moment_excess`
- `integral_log_norm_le_of_second_moment`

Exact integrated residual and direct uncentered second-moment transfer.
Nonvanishing and interval integrability are explicit; the actual analytic
moment upper bound remains open.

## Open (intentionally deferred analytic proof)

Uniform generalized-Jordan arithmetic estimates; approximate functional
equation and twisted zeta second moment; optimized-mollifier moment;
compatible horizontal argument bounds for the direct mollifier; final
height-window and inclusive-count assembly. The research note distinguishes
the direct Selberg mollifier from the existing Mobius quadratic detector.

The final server checkpoint controls source verification and publication.
