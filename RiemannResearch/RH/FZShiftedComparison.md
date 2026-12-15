# Shifted comparison, short gaps and an annular alternative

The original pointwise comparison would impose a gap in the support of
the limiting consecutive spacing distribution. In particular it is
incompatible with the sine-Palm consecutive spacing law used in this
repository. Neither the spacing law nor the unconditional negation of
the comparison has been proved here. The conflict does not apply to
the statement of `LocalMass` itself.

## 1. The two incompatible conclusions

Write $L=\log T$, $V=\log L/(1-c)$, $\delta=V/L$ and
$h=1/(2\alpha L)$. Use fixed parameters

$$
\alpha>0,\qquad 0<c<1,\qquad \kappa\ge1,\qquad K\ge0,
\qquad 2\alpha\kappa\ge1 .
$$

The implication to separation needs no restriction $c\kappa<2$.
The previous conditional endpoint theorem uses that extra restriction.
At phase $z$ and index $j$, put $t_j=(j+z)/\alpha$ and
$B_j^2=1+S_j$. Here $S_j$ is the sum of the actual shifted error
energies in the dyadic stack down to the first height below $H$.
See [the level definition](../Analysis/FZShiftedDistribution.lean) and
[the original comparison](../Analysis/FZShiftedTransfer.lean).

1. [separatedBulk_of_shiftedComparison](../Analysis/FZComparisonSpacing.lean)
   gives a fixed $b>0$ and at every sufficiently large real $T$ a
   deletion of $o(N(T))$ **occurrences**. All retained zeros are simple,
   lie on the line, and have pairwise ordinate distances greater than $b/L$.
2. [small_gap_cdf_zero](../Analysis/FZComparisonGapLaw.lean) gives
   $F_T(s)\to0$ for every $0<s\le b/(4\pi)$. Here $F_T$ uses consecutive
   gaps starting in $(T,2T]$, normalized by $\log T/(2\pi)$. The last
   successor can lie beyond the block.
3. Under `GUESpacings P` the same CDF tends to the sine-Palm CDF.
   Its ratio to $s^3$ tends to $\pi^2/9$ as $s\downarrow0$.
   The contradiction at one fixed small $s>0$ proves
   `not_shiftedComparison_of_gue`. The alternative theorem
   `not_shiftedComparison_of_conditionIV` takes both `SinePalmForwardLaw P`
   and `ConditionIV P`. A two-point correlation assertion alone is
   outside both statements.

## 2. Why the small levels force separation

Choose $a>0$ with $3a<1$, $2\alpha a\le1$ and
$36\kappa a\exp(2\kappa(K+1))<1$. On a good node set
$r=\kappa(1+\log B_j)$. In the regime $256r<L$ the original
[ProductControl](../Analysis/FZProductControl.lean) has two consequences.

* Evaluate the error inequality at a zero on the right, using reflection
  on the left. Every zero in the tube satisfies
  $L|\beta-1/2|\le\kappa\log B_j$. Retaining the exact logarithm matters.
* When $\log B_j\le a/(2\kappa)$ the product at
  $1/2+a/L+i t_j$ has modulus at least $a/(4\kappa)$. The maximum
  principle bounds it on the circle of radius $1/L$ around this new
  center by $\exp(2\kappa(K+1))$. Jensen gives strictly fewer than two
  occurrences in the closed disk of radius $3a/L$.
  This disk includes the core zeros with $|\gamma-t_j|\le a/L$.

The small-level restriction automatically puts $256r<L$ for all
sufficiently large $T$. At larger levels the count of crowded copies
costs at most a constant times $B_j^2-1$, using the unweighted tube
estimate. Crowded means a core copy with another core copy within
$a/(2L)$ vertically. Equal ordinates and multiplicities are included.

The [joint energy estimate](../Analysis/FZMeshEnergy.lean) is unconditional.
For $D\ge1$, $1\le N\le D L$, any common finite index set $J$ and
each admissible stack above the fixed starting height,

$$
\sum_{\ell=0}^{N-1}\sum_{j\in J} S_j(\ell/N)\le C D^2 T .
$$

Interlace the phases with key $Nj+\ell$. At depth $i$ the Cauchy
weight sum is bounded by $32D^2(i+1)^2$. The scaled square moment
then costs a constant times $T/2^i$, and the polynomial weight is
summable against $2^{-i}$. See [the sampling identity](../Analysis/FZInterlacedSamples.lean).

A mesh of order $L$ covers all crowded copies. The exceptional nodes
in each phase number at most $O(T e^{-V})$ under the comparison, and
each costs $O(L)$ by the unit-interval estimate. Hence the
[crowded count](../Analysis/FZComparisonPacking.lean) is

$$
O(T)+O(TL^2 e^{-V})=o(TL),
\qquad Le^{-V}=L^{-c/(1-c)}.
$$

The strict exterior costs $O(T)$ by the checked slope-one estimate.
Reflection and multiplicity put all remaining off-line or multiple
copies in the crowded set. After chronological relabeling at $2T$,
deleting $d$ labels can spoil at most $2d+1$ candidate gaps, including
one boundary term. This proves the CDF assertion. The factor
$Le^{-V}$ need not tend to zero for $c=0$.

## 3. Count clusters using both circles

For any analytic function in a neighborhood of the closed outer disk,
write

$$
J_f(w,R)=\operatorname{avg}_{|v-w|=2R}\log|f(v)|
       -\operatorname{avg}_{|v-w|=R}\log|f(v)| .
$$

[The exact Jensen difference](../Analysis/FZAnnularJensen.lean) cancels
the trailing coefficient even at a center zero. Every divisor copy
within the closed inner disk has weight $\log 2$. In the annulus it has
weight $\log(2R)-\log|v-w|$, zero at the outer boundary. If the disk
avoids the pole, the number of actual cutoff occurrences in the inner
disk is at most $J_\zeta(w,R)/\log 2$.

Let $M_T$ be the same square-root-scale integer mollifier as in the
shifted moment at strike $\lceil\log L\rceil$ and put $Q_T=\zeta M_T$.
The moment bound is eventually strictly less than $T/2$, ruling out
the identically zero polynomial. Analytic continuation gives finite
order everywhere. [Divisor additivity](../Analysis/FZShiftedMollifierGain.lean)
therefore gives, simultaneously in every admissible disk,

$$
J_\zeta=J_{Q_T}-J_{M_T}.
$$

This equality retains zeros of the multiplier with their full
multiplicity in the subtraction. No nonvanishing center is required.

## 4. A sufficient one-sided bound that remains open

Use $R=1/L+h$, $w_{jn}=1/2+n/L+i t_j$, and sum over all integers
$\lfloor-L\delta\rfloor\le n\le\lfloor L\delta\rfloor$. Set

$$
A_j=\sum_n e^{c(|n|+1)}
 \frac{J_{Q_T}(w_{jn},R)-J_{M_T}(w_{jn},R)}{\log 2},
\qquad X_j=\big[\min(A_j,e^V)-B_j^2\big]_+ .
$$

[The cover](../Analysis/FZAnnularCover.lean) assigns a zero to the
floor of $L(\beta-1/2)$. The radius covers its vertical and horizontal
errors, and the weight dominates the tilt. The outer disks avoid the
pole once $\delta+2R<1/2$. The [row equality](../Analysis/FZAnnularShiftedRow.lean)
expresses precisely the Lean excess using the two actual products.

**Open — AnnularComparison.** For arbitrarily large $H$ there should
exist a constant $C\ge0$ such that for all sufficiently large real $T$
and every $z\in[0,1]$, with the full stack down to $H$,

$$
\sum_{j\in\mathrm{nodes}(\alpha,T,z)} X_j\le CT.
$$

The quantifiers allow the constant and the starting height to depend
on $H$. If $\log B_j\ge V/2$ then $X_j=0$ exactly. The cap is justified
by the unit-interval bound $\mathrm{thinRow}_j\le D e^V$.
In particular, the two independent upper bounds on the row give

$$
\mathrm{thinRow}_j\le (D+1)(B_j^2+X_j).
$$

[The transfer](../Analysis/FZAnnularTransfer.lean) uses the established
square sum, the lattice identity and the slope-one exterior estimate.
It gives `LocalMass` for $0\le c<1$. For $0<c<1$ the existing
[smoothing theorem](../Analysis/FZActualSmoothing.lean) then gives
$D^*(T)\ll 1/\log T$ and the absolutely continuous periodic test limit
with the stated profile hypotheses.

This is an aggregate sufficient condition. No implication between
`ShiftedComparison` and `AnnularComparison` is asserted. The square
sum alone does not bound the sum of the positive excesses. There is
no unconditional endpoint or RH conclusion here.

## Dependencies

The pointwise target is the hypothesis of the earlier shifted transfer.
The spacing argument uses the project's
[dyadic first-gap transfer](../Analysis/AriasRodgersDyadicFirstGap.lean)
and [sine-Palm asymptotic](../Analysis/SinePalmFirstGapFredholm.lean).
The circle formula uses Mathlib's `MeromorphicOn.circleAverage_log_norm`.
See [the endpoint notes](FZEndpointEstimates.md) for the earlier
analytic proposal, separate from the checked implications above.
