# Selberg density formalization: theorem catalog supplement

28 October 2026. See [proof route and remaining obligations](RH/SelbergDensityFormalization20261028.md).

**Status on 14 December 2026.** The inclusive one-log estimate is proved
through $a=1$, including Selberg's $1/4$. The slope-two moving detector
remains open. The width $B$ in its definition is independent of $a$.

## Signed corner at slope 9/8

Put $L=\log T$, $y=T^{9/16}$, $N=\lceil10 yL\rceil$,
$\sigma=1/2+k/L$, $z=\exp(-9k/8)$, and
$A=64 N^2 k/(T\exp(7k/8))$. Write $R$ for the original signed
`cornerPrefix T k (powerScale T (9/8)) (9/8)`.

### Established inequalities

[PowerDepth](Analysis/ConreyBaluyotPowerDepth.lean) gives the exact
signed product split `scaleRows_split`. For any admissible scale,
`ScaleFits.prefix_tail_power` retains the power $H^{-2\sigma}$
in the weighted Fourier remainder. At $9/8$ this gives
$|{\rm scaleRows}-{\rm scalePrefix}(H)|\,H^{2\sigma}\le400Az$
for every integer $H\ge1$. The divisor-shift prefix bound in
[FreezeShifts](Analysis/ConreyBaluyotFreezeShifts.lean) now permits
independent choices of the scale and cutoff.

[NineEighths](Analysis/ConreyBaluyotNineEighths.lean) proves
`nine_eighths_corner_bounds`. For each fixed $B>0$, uniformly
for integers $2\le k\le B\log L$ at every sufficiently large real $T$,

$$
 -26768z\le R,\qquad
 |R|\le (1328+400\cdot7744 e)\,T^{1/16}\sqrt{k}\,L\,e^{-13k/8}.
$$

The lower bound follows by keeping the nonnegative head integral.
For the upper bound use $V=T^{1/16}\sqrt{k}\,L\,e^{-k/2}$,
$H=\lceil V\rceil$. The initial products cost at most $64Hz+32L^4$.
The estimate $k^2\le L$ implies $A\le7744e\,V^{1+2\sigma}$.
The fourth log power is eventually absorbed by $Vz$. Thus the
upper bound still costs $V$ relative to the target. Its height
exponent is half the one from estimating all rows by absolute mass.

### Conditional research reduction

`ScaleFits.powerDepth_iff` and `ScaleFits.powerDepth_le` give the
least integer $H\ge1$ satisfying $A\le H^{2\sigma}$, hence
$H=\max(1,\lceil A^{1/(2\sigma)}\rceil)$, no larger than the old
depth. Keep the original divisor cutoff and clip the product length at
$\lfloor TH\rfloor$. `ScaleFits.short_approx` bounds the difference
from the complete signed rows by $1168z$. `ScaleFits.short_sub_corner`
bounds the difference from $R$ by $2336z$. Thus `nine_eighths_corner_iff`
equates the original one-sided test with the absolute bound on the shorter
signed total. `uniformSelbergDensity_nine_eighths_of_shortCorner` needs
only an upper bound $Cz$ for this shorter signed sum at
$2\le k<(48/5)\log L$. **Open:** the required cancellation in that
range. No external density theorem enters the unconditional estimates.

`uniformSelbergDensity_nine_eighths_of_blocks` further relaxes the
sufficient test. Fix $K,M,A,C$ independent of $T$. For every integer
$K\le k<(48/5)\log L$, one successful $j\in[\max(2,k-M),k]$
suffices. At this $j$ one may choose any $1\le c\le4/3$ with
$(9/8-c)j\le A$ and prove the upper test with $y=T^{c/2}$ and
$C\exp(-9j/8)$. Monotonicity of the log excess costs only the
constant $\exp(9(M+1)/8)$. This gives a sufficient condition for
density and does not establish the fixed-length signed estimate.

## Longer Mellin scales and the original moving rows

Let $L=\log T$, $S=1+\log L$ and $\sigma=1/2+k/L$.
The centered integral in `scaleEnergy` is for the actual zeta product on
$[T/2,T]$. The real Mellin scale and integer cutoff in
`ConreyBaluyotLongScaleEnergy` are
\[
 y=\sqrt T\,\frac{L}{\sqrt S}\frac{2e^{k/2}}{k},\qquad
 N=\lceil10yL\rceil .
\]
For all sufficiently large real $T$ and every integer $2\le k\le L/4$,
`longScale_energy` bounds this integral by $C T e^{-k}$ with an absolute
constant. `longScale_moving_energy` specializes it to every fixed width
$k\le B\log L$. The scale is larger than the square root by logarithmic
factors in the moving range. The energy rate is still $e^{-k}$.
The proof uses `firstPole_at_scale` and `cutoffEnergy_le_head` at arbitrary
real scales and the exact identity
$y^2(2\sigma-1)^2 S=16T e^k$.

* `residueError_box_sharp` in `ConreyBaluyotBoxAbel`
  uses $Tq\le 2r$ on the support of the first difference. For $s\ge1$
  the caps telescope, removing the shift harmonic factor.
* In `ConreyBaluyotWeightedBox`, `mellin_multiples_mass` and `weighted_grid_total`
  charge opposite indices for the Fourier term and its boundary.
  `residueRows_weighted_box` bounds the absolute difference of signed rows
  above $TH$ by $31680(TH)^{-2\sigma}Ny(2\sigma-1)R_N^2$, where
  $R_N=\sum_{n=1}^N 1/n$.
* In `ConreyBaluyotLogLogRows`, `residueError_short` and `residueRows_short`
  truncate the inner shift sum exactly at twice the short depth.
  Splitting at $H=\lceil L^4\rceil$, `residueRows_loglog` gives
  $O(T^{-2\sigma}y^2(2\sigma-1)^2 S)$ for the full signed rows under its
  explicit length and normalization bounds. The saving against the earlier
  Lambert estimate is a factor $(2\sigma-1)S$ when this tends to zero.

The proof also treats a genuine fixed power. At $y=T^{9/16}$,
`scaleEnergy_signed` and `nineSixteenths_signed` give
\[
 E\le C T e^{-9k/8}+512\pi T R,\qquad
 |R|\le 6144\, e^{L/8-2k}(2\sigma-1),
\]
where $R$ is the actual signed `scaleRows` at `scaleLength`.
Thus `nineSixteenths_energy` gives $E\ll T e^{-9k/8}$ for
$L/7\le k\le L/4$, or $9/14\le\sigma\le3/4$ on the grid.
This is an energy theorem away from the critical line. This range does
not overlap $k\le B\log L$ for large $T$ at fixed $B$.

At the original $y=T^{1-1/k}$, `ConreyBaluyotWeightedMoving` gives
`movingSeparated_weighted` and `movingEnergy_weighted` for each fixed $B>0$,
uniformly for $3\le k\le B\log L$. With
$V=T^{1/2-1/k}\sqrt{k}\,L e^{-k/2}$ the bounds are
\[
 |\mathrm{movingSeparated}|\ll V e^{-2k},\qquad
 \mathrm{movingEnergy}\ll_B (1+V)T e^{-2k}.
\]
The estimate at $k=3$ is $O(T^{1/6}L)$ for the separated rows.
Taking $H=\lceil V\rceil$ retains $H^{1-2\sigma}\le e^{3-k}$.
The power of $T$ remains even at depth three. The original
`MovingEnergyUpper` at $B=3/7$ and $B=1$ is open.

### Literature and dependency boundary

[Baluyot, Theorem 1.2.1 and Chapter 3](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)
gives the one-log density estimate with $a=2\theta$, $0<\theta<4/7$.
In particular $a=9/8$ uses $\theta=9/16$.
[Conrey (1989)](https://aimath.org/~kaur/publications/24.pdf) explains
where averages of Kloosterman sums enter for longer mollifiers.
[Pascadi, Section 1.2](https://arxiv.org/abs/2611.34917) reaches
$\theta<207/389$ for a general twisted second moment. That range alone
does not reach $9/16$. These are comparisons only. No paper estimate,
density conclusion, FMZ transfer, or conjectural cancellation enters
the new energy proofs. For a fixed strike the absolute CRT bound at
$y=T^{9/16}$ still carries the factor $y^2/T=T^{1/8}$.
The formal one-log exponent and the existing Ingham envelope below are
unchanged.

## Moving excess at variable scales

Put $L=\log T$, $k=(v-1/2)L$ and $E_{H,T}(v)=\sum_{H<\gamma\le T}(\beta-v)_+$ for nonnegative $H$.
All bounds below count multiplicities.

### Unconditional results

* [ActualSelbergMovingRates](Analysis/ActualSelbergMovingRates.lean) proves
  `moving_excess_rates`. For a fixed allowance $J$ and any $a\ge1$,
  one constant gives $N(v,T)\ll TL e^{-ak}$ and
  $E_{H,T}(v)\ll T(e^{-ak}-e^{-aL/2})$ whenever either
  $(a-1)k\le J$ or
  $(5-4v)\log L\le(2-a(2-v))k$.
  `moving_excess_full_strip` gives the count and excess bounds throughout
  the strip at $a=1+c/\log L$ for any fixed $c>0$. This is a uniform
  specialization of the established interpolation profile, with the
  fixed cost $\exp(6c)$ absorbed into the constant.
  `moving_excess_outer` gives $a=4/3-2/b$ from $k=b\log L$
  onward for every fixed $b>6$. `moving_excess_nine_eighths`
  includes $k\le2$ and $k\ge(48/5)\log L$.
* [ConreyBaluyotMovingMain](Analysis/ConreyBaluyotMovingMain.lean)
  extends the first-pole bound to every admissible length in `firstPole_at_scale`.
  [ConreyBaluyotFlexibleScale](Analysis/ConreyBaluyotFlexibleScale.lean)
  proves `ScaleFits.center`, `ScaleFits.energy`, `excess_le_scaleEnergy` and `excess_le_scaleRows`.
  On a dyadic window with scale $y$ and $N=\lceil 10yL\rceil$, the
  signed residue term enters the excess upper bound as $128T R$.
  The other terms cost at most $CT(y^{-2k/L}+e^{-2k})$.
* [ConreyBaluyotBalancedScale](Analysis/ConreyBaluyotBalancedScale.lean)
  proves `balance_identity`, `balanced_energy`, `balanced_excess` and `balanced_excess_moving`.
  At integer $k\ge2$, take $b=(k+\log(L/k))/(L+k)$ and
  $y=T^{(1+b)/2}$. The centered energy is $O(Te^{-(1+b)k})$
  for $k\le L/16$. The same bound holds for $E_{T/2,T}$ through
  $\eta L$ for some fixed $\eta>0$, hence on every fixed log-log grid.
  `balance_minimax` minimizes the maximum of the two normalized
  majorants. `balanceGain_moving_small` shows $bk=o(1)$ uniformly
  for $2\le k\le B\log L$ at each fixed $B>0$.
  The improvement on this grid does not give any fixed global slope above one.
* [ConreyBaluyotLogLogBalance](Analysis/ConreyBaluyotLogLogBalance.lean)
  uses the sharper row estimate in the same energy and excess argument.
  For $S=1+\log L$ set
  \[
    b_*=\frac{k+\log((L/k)^2/S)}{L+k},\qquad y=T^{(1+b_*)/2}.
  \]
  The two dimensionless costs at this scale are exactly
  $e^{-(1+b_*)k}$ and $4e^{-(1+b_*)k}$ before the absolute constants.
  `balanced_logLog_energy` and `balanced_logLog_excess` prove the
  corresponding bounds $O(Te^{-(1+b_*)k})$ on every fixed moving grid.
  `logLogGain_moving_small` proves $b_*>b$ eventually on the entire grid
  and $kb_*=o(1)$ uniformly. This sharpens the variable exponent while
  leaving the fixed one-log density exponent unchanged.
* [ConreyBaluyotScaleCorner](Analysis/ConreyBaluyotScaleCorner.lean)
  proves `residueRows_corner`, `ScaleFits.corner_approx` and `excess_le_cornerPrefix`.
  Write $D=\lfloor Te^{(2-a)k}/y\rfloor$. Retain only $d,e>D$ and use
  $P=\max(1,\lceil 64kN^2/(Te^{(2-a)k})\rceil)$.
  `ScaleFits.weighted_corner_cost` replaces the fourth power of the
  augmented harmonic sum through $18N$ by $64k$ in this depth.
  If $P\le N$, truncate the product variable at $\lfloor TP\rfloor$.
  Otherwise keep the full product length. The error in the signed sum is
  at most $1168e^{-ak}$, with $768$ from the divisor strips and $400$
  from the product tail. `long_excess_le_corner` puts every term except
  the retained sum on the slope-two scale at the full moving length.
  `movingSlopeTwoExcess_of_corner` needs an upper bound on that sum only
  at powers of two. This implication alone gives no full-strip estimate.

### Conditional research reduction

`uniformSelbergDensity_of_transitionCorner` reduces $1\le a<4/3$ to
a one-sided bound $O(e^{-ak})$ for the retained sum at one scale
$y=T^{c/2}$ per strike, $1\le c\le4/3$, $(a-c)k\le A$ for a fixed $A$.
**Open** at $a=9/8$ is the bound in
`uniformSelbergDensity_nine_eighths_of_corner` for $y=T^{9/16}$,
$2\le k<(48/5)\log L$. The full-strip slope two and the moving
slope-two bound on a growing log-log grid remain open.

## Square root mollifier and the Ingham envelope

Write $L=\log T$, $x=(\sigma-1/2)L$, $q=3(1-\sigma)/(2-\sigma)$.
For $T\ge 2$ and $1/2\le\sigma\le 1$ the actual inclusive count with
analytic multiplicity satisfies
\[
 N(\sigma,T)\ll \min\{T^{3/2-\sigma} L,\ T^q L^{2+q}\}.
\]
[ActualSelbergOne](Analysis/ActualSelbergOne.lean) proves
`uniformSelbergDensity_one`, `uniformSelbergDensity_quarter` and
`selberg_ingham_envelope`. The interpolation
`selberg_ingham_log_profile` gives log exponent $6a-5$ for
$1\le a\le4/3$. Thus `selberg_ingham_eight_sevenths` has $L^{13/7}$
at $a=8/7$. The one-log endpoint at $8/7$ is open.

### Proof dependencies

1. The Mellin scale $y=T^{1-1/j}$ and strike $1/2+k/L$ are independent
   for $2\le j\le k$. The earlier diagonal $j=k$ is retained.
   `gridMoment_center` keeps the linear integral exactly.
   `eventually_gridMoment_detector`, `grid_energy_comparison`,
   `gridRemote_sq_log_saving` and `grid_firstPole_bound` supply the
   Littlewood, first-moment, Euler-tail and normalization estimates.
2. [FullProductGram](Analysis/ConreyBaluyotFullProductGram.lean)
   proves `full_product_gram` with the exact diagonal and all signed
   backward shifts. `full_shift_error` bounds the freezing and
   linearization cost by $176(J/T)(F-1)$, where $F$ is the first pole
   factor. `productHead_haar` keeps the complete divisor-shift sum.
   `principalRows_at_strike` uses the sign of the bulk term and retains
   the square endpoint before estimating it.
3. [SquareRootEnergy](Analysis/ConreyBaluyotSquareRootEnergy.lean)
   sets $j=2$, so $y^2=T$ and the integer cutoff is
   $\min(\lfloor T\rfloor,\lceil10\sqrt T L\rceil)$.
   The pole factor minus one is at most $16e^{-k}$ and
   `squareRoot_residue_bound` costs at most $12288(k/L)e^{-2k}$.
   Both `squareRoot_energy` and `squareRoot_excess` give
   $O(T e^{-k})$ uniformly for $2\le k\le B\log L$ at each fixed
   $B>0$. This is a different rate and scale from `MovingEnergyUpper`.
4. In the interval $2<x<6\log L$ round down to $k=\lfloor x\rfloor$.
   The true excess decreases with the strike. The existing transition
   criterion uses the total count and the proved Ingham–Littlewood profile
   elsewhere. It needs no assumed zero density or pair correlation law.

### Applications and literature

[ActualSelbergOneFMZ](Analysis/ActualSelbergOneFMZ.lean) gives the
horizontal comparison for $|u|<L$, all even remainder orders on strict
inner bands, and the rational joint contour estimate. The uniform constants
in `selberg_ingham_uniform_slopes` allow $a=1+1/(6\log L)$. Hence
`selberg_ingham_horizontal_closed_band` covers $|u|\le L$, with a
normalized error $O((\log L)u^2/L)$ even at the endpoint. The normalized
prime-torus error is $O(1/L)$ times the squared mode-weight mass.
The critical signed error for $d$ distinct primes is
$O(L^{-d/(d+4)})$ times the energy norm. The earlier estimates contain an extra factor
$1+(\log L)^2$. In [ZeroDensityLiterature](Analysis/ZeroDensityLiterature.lean)
`movingPrimeTorus` and `quadraticPCCCondition` require no literature
instance. The latter is an equivalence and leaves the two limits open.

- [Conrey (1989)](https://aimath.org/~kaur/publications/24.pdf), introduction
  and Theorem 2, uses averaged Kloosterman estimates for mollifiers with
  exponent below $4/7$. A proportion of critical-line zeros alone does
  not give a uniform density bound.
- [Baluyot (2017)](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320),
  Theorem 1.2.1 and §3.6, gives $a=2\theta$ for fixed $0<\theta<4/7$.
  The present proof uses the Mellin weights with a different off-diagonal
  estimate. Beyond the square root scale its absolute residue budget grows
  by $y^2/T$.
- [Chourasiya–Simonič](https://arxiv.org/abs/2507.15184), Theorem 1,
  gives the Ingham profile used for comparison.
  [Ford–Meng–Zaharescu](https://arxiv.org/abs/1511.06814), Lemma 2,
  gives the original ordinate versus Landau comparison.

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

### Sharp moving moment and its two arithmetic terms

Write $s=2\sigma$, $Z=\zeta(s)w(\sigma,y)$ and
$g(n)=n^{-s}(n/y)/(\exp(n/y)-1)$. For $s>1$ the Lambert series gives
$Z=\sum_{n\ge1}g(n)$. When $b_d=\mu(d)\sum_{d\mid n,\ n\le N}g(n)$,
[SelbergWeightedRadical](Analysis/SelbergWeightedRadical.lean) proves
`signedMultiples_gcdForm` and `signedMultiples_contraction`. In particular
\[
 \sum_{d,e\le N} b_d b_e (d,e)^s =
 \sum_{r\mid N!} J_s(r)\mu(r)^2
 \left(\sum_{\substack{n\le N\\\mathrm{rad}(n)=r}}g(n)\right)^2
 \le \sum_{n\le N} g(n).
\]
Here $J_s$ is the real Jordan function. This contraction holds for
arbitrary masses in $[0,n^{-s}]$.

[ConreyBaluyotLambertMain](Analysis/ConreyBaluyotLambertMain.lean)
controls the difference between the product cutoff in $b_d/Z$ and
the actual coefficients $a_d d^{-s}$. For $w(\sigma,y)\ge1/2$ and
$N\ge1$ the full first factor satisfies
\[
 1\le F=\zeta(s)\sum_{d,e\le N}a_da_e(d,e)^s(de)^{-s}
 \le 1/w(\sigma,y)+8N^2\zeta(s)\exp(-N/(2y)).
\]
[ConreyBaluyotMovingMain](Analysis/ConreyBaluyotMovingMain.lean)
applies this to $N=N_*$ and proves `moving_firstPole_bound`.
For every fixed $B>0$, on the entire grid at all sufficiently large
real heights,
\[
 0\le (T/2)(F-1)\le(4e^2+4)T e^{-2k}.
\]

[ConreyBaluyotSharpTwists](Analysis/ConreyBaluyotSharpTwists.lean)
groups the exact sharp block using positive coprime $p,q\le N$,
$c_n=a_n n^{-\sigma}$ and
$B_{p,q}=\sum_{d\le N/\max(p,q)}c_{dp}c_{dq}$.
Each $B_{p,q}$ has the factor $\mu(p)\mu(q)$ times a nonnegative mass.
Let $I_{p,q}$ denote the real twisted integral with phase $t\log(q/p)$
and $P_{p,q}=(T/2)\zeta(s)(pq)^{-\sigma}$. Then the moment is
$(T/2)F+\mathcal R$, where
\[
 \mathcal R=\sum_{(p,q)=1} B_{p,q}(I_{p,q}-P_{p,q}).
\]
The fraction $(1,1)$ is included. The coefficients still carry their
signs. [ConreyBaluyotMovingRemainder](Analysis/ConreyBaluyotMovingRemainder.lean)
proves `moving_energy_iff_remainder`. The bound
$\mathcal R\ge-C_B T e^{-2k}$ is unconditional.
**Open.** The matching upper bound on dyadic heights is equivalent to
`MovingEnergyUpper B`. A one-sided $O(T/L^A)$ estimate suffices
for $A\ge2B$. At $3/7$ one log gives $L^{-1/7}$ to spare.
`rational_FMZ_of_sharp_remainder` applies the joint rational FMZ theorem
conditionally at this width. For $75/14$, `moving_75_14_of_sharp_remainder`
requires the one-sided estimate with $A=75/7$.

[ConreyBaluyotDualPole](Analysis/ConreyBaluyotDualPole.lean) also proves
that the sum of the reference terms
\[
 B_{p,q}\,\zeta(2-s)(pq)^{\sigma-1}
 \int_{T/2}^T(t/(2\pi))^{1-s}\,dt
\]
is nonpositive for $1/2<\sigma<1$. Subtracting them from $\mathcal R$
leaves the signed sum $\mathcal R_2$ defined by `movingTwoPoleRemainder`.
For every real $A$, `moving_energy_twoPole_upper` gives
\[
 E \le (4e^2+4)Te^{-2k} + \mathcal R_2 + C_{A,B}T/L^A.
\]
The estimate $\mathcal R_2\ll T/L$ for $B=3/7$ remains open.
The formulas use the shape of [Pratt and Robles, Theorem 1.1](https://arxiv.org/abs/1706.04593).
Their smoothed error bound is not assumed here.

### Product indices through the full height

Write $b_m=\sum_{d\mid m,\,d\le N_*}a_d$.
[ConreyBaluyotProductHead](Analysis/ConreyBaluyotProductHead.lean)
proves `centeredProductCoeff_hasSum` and `moving_head_bound`
\[
 \sum_{m\ge2}|b_m|^2 m^{-2\sigma}=F-1,\qquad
 \int_{T/2}^T\left|\sum_{2\le m\le T} b_m m^{-\sigma-it}\right|^2dt
 \ll T e^{-2k}.
\]
The coefficient identity uses the lcm of two divisors. The integral
bound uses the proved finite Dirichlet polynomial mean inequality.
The range is the entire moving grid for any fixed $B>0$ and all
sufficiently large real $T$.

[ConreyBaluyotProductTail](Analysis/ConreyBaluyotProductTail.lean)
gives the exact splitting `movingProduct_split` with $z=\sigma+it$.
The remainder after removing this polynomial from $P_{T,k}-1$ is
\[
 U_{T,k}(t)=\sum_{d\le N_*}a_d d^{-z}
 \left(\zeta(z)-\sum_{j\le T/d} j^{-z}\right).
\]
**Open.** `moving_energy_iff_tail` makes the original energy bound
equivalent to $\int_{T/2}^T |U_{T,k}(t)|^2dt\ll_B T e^{-2k}$
uniformly at dyadic upper heights. The parenthesized differences are
finite subtractions from analytic zeta values. This argument never
expands zeta into a convergent ordinary Dirichlet series on this line.

### The analytic tail beyond a common product cutoff

Put $N=N_*$, $X=\lceil 8T\rceil N$ and $s=\sigma+it$.
[EulerShiftBlock](Analysis/EulerShiftBlock.lean) proves
`value_error_above_height` by averaging a translated Dirichlet
block and iterating the derivative estimate one abscissa to the right.
For $T\ge 2$, $T/2\le t\le T$, $1/2\le\sigma\le1$ and integer $M\ge8T$,
\[
 \left|\zeta(s)-\sum_{j\le M}j^{-s}-\frac{M^{1-s}}{s-1}\right|
 \le 16 M^{-\sigma}.
\]
[ConreyBaluyotMovingEulerTail](Analysis/ConreyBaluyotMovingEulerTail.lean)
uses $M=\lfloor X/d\rfloor$ in each row. Write $R(t)$ for the same
sum as $U_{T,k}$ with $T/d$ replaced by $X/d$ in the inner cutoff.
For every fixed $B>0$ and real $A$, `movingRemote_sq_log_saving`
proves, uniformly for sufficiently large real $T$ and all admissible $k$,
\[
 |R(t)|^2\le2704\,N(\log T)^2/T,\qquad
 |R(t)|^2(\log T)^A\le2704 e^{-2k}.
\]
The first estimate includes the integral correction and uses
$\sum_{d\le N}1/d\le1+\log T$.

### Sharp finite off-diagonal criterion

Set $S=\{n\in\mathbb N:T<n\le X\}$ and
$c_n=b_n n^{-\sigma}$ on $S$, extended by zero elsewhere.
[ConreyBaluyotFiniteTail](Analysis/ConreyBaluyotFiniteTail.lean)
proves `movingTail_split`
\[
 U_{T,k}(t)=\sum_{n\in S}c_n n^{-it}+R(t).
\]
For $r=(\log T)^A$ and $A\ge0$, the two energies of $U$ and the finite
polynomial satisfy $r E_1\le(r+1) E_2+2704 T e^{-2k}$ in both orders.
The finite diagonal is at most $(4e^2+4)T e^{-2k}$.
`moving_tail_iff_band_offDiagonal` and `movingBandOffDiagonal_eq`
reduce `MovingTailUpper B` **equivalently** to the signed upper bound
\[
 \Re\!\sum_{\substack{m,n\in S\\m\ne n}}
 c_m\overline{c_n}\,
 \frac{e^{iT\lambda}-e^{iT\lambda/2}}{i\lambda}
 \ll_B T e^{-2k},\qquad \lambda=\log n-\log m .
\]
This is an upper bound on the whole real sum. No termwise absolute
values or unproved moment asymptotics enter the equivalence.

### A sufficient short-shift estimate with constant rows removed

[HaarLogWindow](Analysis/HaarLogWindow.lean) uses
$K(x)=4(1-|x|)_+-(2-|x|)_+$. The Fourier multiplier
$4\widehat{\mathrm{tent}}_1-\widehat{\mathrm{tent}}_2$ vanishes
at the origin and is at least $1/64$ on the scaled block.
`weightedSquare_integral` and `block_le_gram` give
\[
 \int_{T/2}^T\left|\sum_{n\in S} c_n n^{-it}\right|^2dt
 \le128\pi T\Re\sum_{m,n\in S} c_m\overline{c_n}\,K(T\log(n/m)).
\]
[ConreyBaluyotShortShifts](Analysis/ConreyBaluyotShortShifts.lean)
shows that the support forces $|m-n|<18N$. The part with
$|m-n|\le H$ is $O((H+1)e^{-2k})$ before multiplication by $T$.
The signed sum outside these neighbors needs only an upper bound for
any one fixed nonnegative integer $H$.

[ConreyBaluyotLinearShifts](Analysis/ConreyBaluyotLinearShifts.lean)
orients the pairs by $m>n$ and replaces $T\log(m/n)$ by $T(m-n)/m$.
The error in the ordered-pair sum is $O_A(e^{-2k}(\log T)^{-A})$
for every fixed $A$ by `linearShifts_log_saving`.
[ConreyBaluyotShiftDifferences](Analysis/ConreyBaluyotShiftDifferences.lean)
pairs shifts $2j-1,2j$ in `shiftWeight_sum`. Each complete row has
$-2\le\sum_{h=1}^{18N} K(Th/m)\le0$. The contribution of the constant
coefficient is nonpositive, with absolute value at most
$2\sum_{m\in S}|c_m|^2$.

With $D_{T,k}$ the signed difference sum displayed below, `movingTailEnergy_le_differences`
gives the unconditional comparison
\[
 \int_{T/2}^T |U_{T,k}(t)|^2\,dt \le 512\pi T D_{T,k}+
 \bigl(256\pi\cdot11844(4e^2+4)+2704\bigr)\,T e^{-2k}.
\]

**Open sufficient estimate.** `MovingDifferenceUpper (3 / 7)`
asks for one $C$ and one threshold for all dyadic upper heights and
all integers $2\le k\le(3/7)\log\log T$,
\[
 \sum_{m\in S}\sum_{h=1}^{18N}
 K(Th/m)\Re\!\left(c_m\overline{(c_{m-h}-c_m)}\right)\le C e^{-2k}.
\]
The zero extension retains the lower boundary. The implication to the
tail and hence to the energy is proved. The short-shift majorant gives
a sufficient condition only. The sharp off-diagonal criterion above
is the exact equivalence. Neither uniform signed estimate is assumed
in the unconditional bounds.

[Band comparison](Analysis/ConreyBaluyotBandComparison.lean)
proves that the two forms of the adjacent-interval kernel coincide.
The sharp and tapered high polynomials differ pointwise by at most
$104(\log T)^{-A}$ on $[T/2,T]$ for each fixed $A$ eventually.
`bandShifts_eq_localPairs` evaluates the existing `localPairs`
functional on the short, untapered band. At this cutoff its off-diagonal
upper estimate is equivalent to the difference estimate by
`moving_shortShifts_iff_differences`. This comparison does not
identify local-pair sums with different cutoffs.

### Paired shifts, complete residues and the first admissible depth

Here $s=2\sigma$, $J=9N$, $X=\lceil8T\rceil N$. Put $g=(d,e)$,
$D=d/g$, $E=e/g$, $P=DE$ and $W(r)=\sum_{j=1}^{2J}K(Tj/r)$.
[Paired defect](Analysis/ConreyBaluyotPairedDefect.lean) proves
$0\le1+W(r)\le T/(2r)$ for $1\le r\le X$ by pairing the odd and
even half-steps. [Freezing the shifts](Analysis/ConreyBaluyotFreezeShifts.lean)
retains the lower band boundary in the error estimate.
[The exact residue decomposition](Analysis/ConreyBaluyotCRTDiscrepancy.lean)
splits the frozen sum into $A+\sum_{d,e\le N}a_da_e R_{d,e}$, where
\[
 A=\sum_{d,e\le N}\frac{a_da_e}{P g^s}\sum_{r\le X/g} r^{-s}W(r),
 \qquad R_{d,e}=g^{-s}\sum_{r\le X/g}\sum_{j=1}^{2J}
 \left(\mathbf1_{D\mid r,\ r\equiv j\bmod E}-\frac1P\right)
 r^{-s}K(Tj/r).
\]
All indices here start at one. The completed bulk is a nonpositive
multiple of the Selberg gcd form at exponent $2-s$ on $a_d/d$.
[Complete rows](Analysis/ConreyBaluyotCompleteRows.lean) and
[power tails](Analysis/ConreyBaluyotPowerTail.lean) retain the exact
square tail at $X$. The endpoint error is summable using
$\sum_{d,e\le N}g^2/(de)\le32N$ from
[Gcd mass](Analysis/ConreyBaluyotGcdMass.lean).
[Principal bound](Analysis/ConreyBaluyotPrincipalBound.lean)
gives $A\le (8e^2+42)e^{-2k}$ on every fixed positive width.

Write $H_s(M)=\sum_{j=1}^M j^{-s}$.
[The bounded primitive](Analysis/ConreyBaluyotResiduePrimitive.lean)
of the centered progression gives
$|R_{d,e}|\le24 T^{-s}g^{-s}H_s(2J)$ by
[weighted summation](Analysis/ConreyBaluyotWeightedResidue.lean).
[Reduced products](Analysis/ConreyBaluyotReducedProducts.lean)
bounds the absolute value of the contribution with
$P\le Y=T/(H_1(N)H_s(N)H_s(2J))$ by $24e^{-2k}$.
On the remaining pairs the Möbius product is $\mu(P)$ for
squarefree $gP$ and zero otherwise. Let $L$ be this remaining sum.
[Large moduli](Analysis/ConreyBaluyotLargeModuli.lean) proves
\[
 D_{T,k}\le L+\bigl(163(8e^2+8)+58\bigr)e^{-2k}.
\]
The upper bound $A+L\ll_B e^{-2k}$ in the one-sided sense is
equivalent to `MovingDifferenceUpper B` by
`moving_difference_iff_principal_large`. The corresponding upper
bound for $L$ alone suffices.

**First depth.** [Lambert mass](Analysis/ConreyBaluyotLambertL1.lean)
proves $\zeta(2\sigma)\sum_{d\le N}|a_d|\le16y$ for
$\sigma>1/2$, $y>0$ and $\Re w(\sigma,y)\ge1/2$.
At $k=2$, $y^2=T$. [First depth](Analysis/ConreyBaluyotFirstDepth.lean)
therefore bounds the full centered residue sum in absolute value by
$24576e^{-4}/\log T$. Theorems `shiftDifferences_two`,
`movingTailEnergy_two` and `movingEnergy_two` prove the difference,
tail and energy upper bounds with the original cutoff for all
sufficiently large real $T$ at this depth.

### Uniform estimates after splitting the product range

Fix $B>0$. All estimates here hold at sufficiently large real $T$ for
$2\le k\le B\log\log T$, with the original clipped coefficients. Write
$s=2\sigma=1+2k/\log T$, $y=T^{1-1/k}$, $R=$ `movingResidueRows T k`
and $W=(s-1)y^2/T=(2k/\log T)T^{1-2/k}$. The
[row comparison](Analysis/ConreyBaluyotMovingRowCost.lean)
gives the identity $E=1024\pi T R+\mathcal E$ with
$\mathcal E\le C_B T e^{-2k}$. Consequently $R\ge-C'_B e^{-2k}$.
The direct absolute estimate is $|R|\le6144 W e^{-2k}$.

**Improved absolute estimate.** For $1\le H\le N$,
[the product split](Analysis/ConreyBaluyotProductSplit.lean) gives
\[
 |R|\le 4H(8e^2+8)e^{-2k}+2\zeta(s)
       \left(\sum_{n=1}^N \frac1n\right)^3
       +26112 W e^{-2k}H^{1-s}.
\]
Through $\lfloor TH\rfloor$, `divisorShifts_prefix` in
[FreezeShifts](Analysis/ConreyBaluyotFreezeShifts.lean) keeps the signed
divisor coefficients together. At most $2H$ additive shifts survive.
The completed rows cost the harmonic cube above. For the
[late discrepancy](Analysis/ConreyBaluyotLateDiscrepancy.lean),
the shifted progression primitive controls the small reduced shifts
and the power tail controls the rest. Both estimates include the terminal
terms.

For $k\ge3$ choose $H=\lceil T^{1-3/k}\rceil$. Then
$e^{-2k}H^{1-s}\le e^{6-4k}$. The spare factor $T^{1/k}$ absorbs the
first two costs uniformly. `movingResidueRows_gain` and
[`movingEnergy_split_gain`](Analysis/ConreyBaluyotMovingGain.lean) give
\[
 |R|\le K W e^{-4k},\qquad
 E\le C_B T e^{-2k}+1024\pi K T W e^{-4k},\qquad
 K=8(8e^2+8)+32+26112e^6 .
\]
The energy inequality includes $k=2$ by the first-depth theorem.
The exponential gain concerns the excess. At $k=3$ the factor
$W e^{-2k}=6 e^{-6} T^{1/3}/\log T$ is still unbounded.

**Restriction of the signed sum.** Write $d=gD$, $e=gE$ with
$g=\gcd(d,e)$. From the large reduced products one may remove all
$g>G=\max(1,\lceil\sqrt W\rceil)$ and, for each $g,D$, any list of
at most $L T/y$ partners in either orientation. The
[absolute deletion bound](Analysis/ConreyBaluyotReducedPartners.lean)
costs at most $24(64L+512)e^{-2k}$ on this grid.
In [MovingCore](Analysis/ConreyBaluyotMovingCore.lean) take $L=2$,
$r=\lfloor T/y\rfloor$ and remove $E\le r$ and $D<E\le D+r$
together with their transposes. The remaining signed sum $S$ satisfies
$|R-S|\le15384e^{-2k}$ including the earlier small-product deletion.
`movingSeparated_lower` proves $S\ge-C_B e^{-2k}$.

**Conditional research reduction.** `moving_separated_iff_largeModuli`
equates the one-sided large-modulus bound with `MovingSeparatedUpper B`.
The latter needs only $k\ge3$ at dyadic heights. Its implication to
`MovingEnergyUpper B` is proved by `moving_energy_of_separated`.

### Completing the shift interval before the product sum

**Unconditional.** [BoxMass](Analysis/ConreyBaluyotBoxMass.lean)
gives the signed formula `boxDeviation_fourier` for the centered count in
$1\le r\le M$, $1\le j\le Q$, $D\mid r$, $r\equiv j\bmod E$.
Fourier inversion on $\mathbb Z/E$ leaves the nonzero modes and the
endpoint $-(M\bmod D)Q/(DE)$. The Fourier bound for a nonzero frequency
uses reciprocal distances for both intervals. To sum over $D$ at
frequency $b$, put $g=(b,E)$ and index $D$ by
$((bD\bmod E)/g,\lfloor D/(E/g)\rfloor)$. These coordinates are
injective. The reciprocal cost of a nonzero image has an extra factor
$1/g$, cancelling the increase in multiplicity. This also handles
composite moduli.

[BoxAbel](Analysis/ConreyBaluyotBoxAbel.lean) differences each tent in
the shift first. For $q,r>0$ and $0\le b\le2$ the exact difference is
\[
 (b-Tq/r)_+-(b-T(q+1)/r)_+
 =\min(2/q,T/r)\min(1,(br/T-q)_+).
\]
Multiplication by $r^{-s}$ gives a decreasing times an increasing
factor. Abel summation in $r$ therefore uses the rectangle bound, with
only a harmonic loss on summing over $q$. No cancellation of the two
Möbius factors is required in the late part.

Write $H_j=\sum_{m=1}^j1/m$, $N=$ `movingLength T k` and
$A=N^2(1+H_{18N})^4/T$. Let $P_h$ be the centered residue sum truncated
at $\min(X,\lfloor Th\rfloor)$, with $X=\lceil 8T\rceil N$.
[BoxTail](Analysis/ConreyBaluyotBoxTail.lean) proves simultaneously for
all integers $h\ge1$ on the original grid
\[
 |R-P_h|\le 400(A/h)e^{-2k},\qquad
 |S-P_h|\le (15384+400A/h)e^{-2k}.
\]
Choosing $h=1+\lceil\sqrt A\rceil$ and keeping the complete product
coefficients in the prefix gives the [power bound](Analysis/ConreyBaluyotBoxPower.lean).
For every fixed $B>0$ at all large real heights and $3\le k\le B\log\log T$,
\[
 |S|\ll T^{1/2-1/k}(\log T)^3 e^{-2k}, \qquad
 E\ll_B (1+T^{1/2-1/k}(\log T)^3)T e^{-2k}.
\]
At depth three the exponent falls from $1/3$ to $1/6$. The factor
$T^{1/6}(\log T)^3$ is still unbounded.

**Conditional research reduction.** Choosing $h=1+\lceil A\rceil$
instead gives an error at most $15784 e^{-2k}$ between $S$ and $P_h$.
`moving_separated_iff_boxPrefix` proves that the one-sided bound
$P_h\le C_B e^{-2k}$ on the dyadic grid starting at three is equivalent
to `MovingSeparatedUpper B`. It suffices for `MovingEnergyUpper B`.
The prefix and energy bounds remain **open** at $B=1$ and $B=3/7$.

### Finite reduction of the positive moving mean square

Use the same coefficients $a_d$, length $N=N_*$, divisor sums $b_n$
and evaluation point $s=\sigma+it$ as above. Put $X=4TN$ and
$w_X(n)=\int_1^2 {\bf1}_{n\le Xu}\,du$. In particular $w_X(n)=1$
through $X$ and $w_X(n)=0$ above $2X$.

[Real cutoff](Analysis/ConreyBaluyotRealCutoff.lean) and
[averaging](Analysis/ConreyBaluyotTaperedProduct.lean) retain the Euler
pole $(Xu)^{1-s}\sum_{d\le N}a_d/d\,/(s-1)$ with its phase. Integration
in $u$ supplies the additional denominator $2-s$. For $2\le T$,
$T/2\le t\le T$, $1/2<\sigma\le1$, $y>1$, $N\ge1$, and any $X\ge2N$,
the pointwise error in replacing the centered product by the tapered
polynomial from $2$ through $\lfloor 2X\rfloor$ is at most
\[
 \frac{12TN}{\sqrt X}+
 (1+\log N)\frac{20\sqrt X}{T^2}.
\]

[Cell cancellation](Analysis/EulerCellCancellation.lean) and
[height truncation](Analysis/EulerHeightTruncation.lean) prove an
improvement at every integer $M\ge 1$ with $M\ge2\|s+1\|$,
$\Re s\ge1/2$ and $s\ne1$,
\[
 \left|\zeta(s)-\sum_{j\le M}j^{-s}-\frac{M^{1-s}}{s-1}\right|
 \le 6 M^{-\Re s}.
\]
The normalized error on a unit cell is a multiple of the difference
of the endpoint powers. Its multiplier is bounded by $2$ and its
variation from inverse step $z$ to $w$ is at most
$6\|s+1\||z-w|$ in this range. Summation by parts removes the factor
of the height. Thus for $T\ge4$ and $X\ge 4TN$ the first term in the
displayed product error improves to $14N/\sqrt{X}$. At $X=4TN$ and
$1\le N\le T$ the total error is at most $47\sqrt{N/T}$.

[Moving taper](Analysis/ConreyBaluyotMovingTaper.lean) proves
`movingTaper_error`. At $X=4TN$ the bound saves every prescribed
power of $\log T$ on the moving grid. For each fixed $B>0$,
`moving_energy_iff_high` gives an exact equivalence of upper-bound
statements after removing the full low polynomial. The finite target is
\[
 \int_{T/2}^T\left|\sum_{T<n\le 2X} c_n n^{-it}\right|^2\,dt
 \ll_B T e^{-2k}, \qquad c_n=w_X(n)b_n n^{-\sigma}.
\]

[Finite sine sum](Analysis/ConreyBaluyotFiniteSine.lean) also
preserves the exact sharp window. Put $q_{mn}=\log n-\log m$.
The finite integral above is exactly
\[
 \frac T2\sum_n c_n^2+
 \sum_{m\ne n}c_mc_n
 \frac{\sin(Tq_{mn})-\sin(Tq_{mn}/2)}{q_{mn}} .
\]
Consequently `moving_energy_iff_sine` makes the desired energy
estimate equivalent to the one-sided $O_B(Te^{-2k})$ upper bound
on the second sum, called `MovingSineUpper B`. This sum includes
**all** distinct ordered pairs in the finite range. The following
localized alternative is a sufficient criterion.

[Adjacent intervals](Analysis/AdjacentIntervalEnergy.lean) takes the
difference of two adjacent unit intervals at $q_n=T\log n$. Plancherel
gives a sufficient estimate involving the autocorrelation
$K(v)=2\Lambda(v)-\Lambda(v-1)-\Lambda(v+1)$, where
$\Lambda(v)=\max(1-|v|,0)$. It has $K(0)=2$ and vanishes for $|v|\ge2$.
[Local pairs](Analysis/ConreyBaluyotLocalPairs.lean) proves
`highCoeff_diagonal` and `movingHighEnergy_local`. In particular
$\sum c_n^2\le (8e^2+8)e^{-2k}$ eventually uniformly, and the finite
target integral is bounded by
\[
 128\pi T\left(2\sum c_n^2+
 \sum_{\substack{T<m,n\le 2X\\m\ne n,\ |q_m-q_n|<2}} c_m c_n K(q_m-q_n)\right).
\]

[Shift range](Analysis/ConreyBaluyotShiftRange.lean) then removes
every fixed band $0<|m-n|\le H$. Its contribution in absolute value
is bounded by $2(2H+1)\sum_n c_n^2$. The constant depends on $H$.
`local_shift_bound` also proves $|m-n|<16N$ for every retained
pair, by the logarithmic mean-value inequality and $m,n\le8TN$.

**Open analytic estimate.** `MovingLocalPairsUpper B` asks for an
upper bound $C_B e^{-2k}$ on the signed ordered sum alone, uniformly
at all sufficiently large dyadic heights and $2\le k\le B\log\log T$.
Equivalently, `moving_local_iff_beyond` allows one to bound only
$H<|m-n|<16N$ inside this log window for any fixed $H$. The input is
`MovingBeyondUpper B H`. This is sufficient. The reverse implication for this local majorant
has not been established. The specializations at $3/7$ and $75/14$,
including the rational FMZ and moving excess corollaries, keep the
local estimate explicit. Neither density two nor RH is concluded.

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
