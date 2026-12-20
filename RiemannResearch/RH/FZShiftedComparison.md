# Positive-gap PCC excludes the retired pointwise comparison

The pointwise target is retired. Under RH the [annular proof](FZAnnularEquivalence.md#every-prescribed-frequency-under-rh)
gives a linear bound for every fixed positive frequency, uniformly in
phase and stack depth. It does not use the pointwise hypothesis.

Positive-gap PCC alone rules out the original pointwise comparison at
positive tilt. Full dyadic GUE2 therefore rules it out as well. The
consecutive spacing argument below remains a separate proof using the
sine-Palm law. These implications establish neither PCC nor an
unconditional rejection of the comparison. The obstruction concerns
the pointwise hypothesis. The [frequency argument](FZAnnularEquivalence.md)
proves `LocalMass` and `AnnularComparison` for almost every positive
frequency, independently of any pair law.

## 1. Consequences of the pointwise comparison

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
   and `ConditionIV P`.
4. [small_dyadic_pairs_zero](../Analysis/FZComparisonPCC.lean) gives
   zero limiting mass for *all* distinct-label pairs at sufficiently
   small fixed widths. This yields `not_shiftedComparison_of_positiveGapPCC`
   and `not_shiftedComparison_of_dyadicGUE2`. See Section 3.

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

## 3. Why positive-gap PCC alone suffices

Let $\lambda_T=\log T/(2\pi)$ and $Q=b/(2\pi)$. Write $P_T(w)$
for the unnormalized ordered count of pairs of occurrence labels at
physical distance at most $w$ in $(0,T]$, including self-pairs. Then
$P_T(w)-N(T)$ retains distinct labels at the same height. Under
separation, every pair in this difference at $w=Q/\lambda_T$ touches a
deleted label. The [exact relabeling identity](../Analysis/FZComparisonPCC.lean)
identifies the difference with twice the chronological count of affected pairs.

At rank distance at most $J$, each deleted label has at most $J$
predecessors and $J$ successors. Counting both orientations costs at
most $4Jd$ for $d$ deleted labels. For larger ranks put $h=Q/\lambda_T$.
Each orientation of a pair at distance $|x-y|\le h$ has weight

$$
(2h-|x-y|)_+-\tfrac{3}{2}(h-|x-y|)_+
=\tfrac{1}{2}(h+|x-y|)\ge h/2.
$$

Thus the discarded dilation weight controls the omitted pair count. Write
$A_{T,J}$ for the truncated dilation and $A_T$ for the complete dilation,
both with the same sine term subtracted. For each integer $p\ge1$,
the [rank comparison](../Analysis/MicroscopicPairDeletion.lean) and
the [dilation tail bound](../Analysis/MicroscopicRankDilation.lean)
give the following estimate for all $J\ge1$ once $T$ is large enough.

$$
0\le\frac{P_T(Q/\lambda_T)-N(T)}{T\lambda_T}
\le 4J\frac{d}{T\lambda_T}+\frac{2}{Q}(A_T(Q)-A_{T,J}(Q))
\le 4J\frac{d}{T\lambda_T}+\frac{C_{Q,p}}{J^p}.
$$

For fixed $J$, the first term tends to zero since $d=o(N(T))$
and $N(T)/(T\lambda_T)\to1$.
Take the upper limit in $T$, then send $J$ to infinity with $p=1$.
In particular, the normalized positive-gap count tends uniformly to zero
on $0\le q\le Q$. The same argument includes the distinct-label tie count.

### Exact dyadic corrections

Set $D_T=N(2T)-N(T)$ and let $C_T(w)$ count pairs crossing $T$ from
$(0,T]$ to $(T,2T]$ within distance $w$. For $w=q/\lambda_T$ the
[dyadic identity](../Analysis/DyadicBoxDeletion.lean) is

$$
P_{2T}(w)-N(2T)=P_T(w)-N(T)
  +D_T\bigl(\mathrm{tieMean}(T)+2\,\mathrm{forwardMean}(T,q)\bigr)
  +2C_T(w).
$$

Here $D_T\,\mathrm{tieMean}(T)$ counts the ordered distinct labels
with equal ordinates in the block. The forward count uses
$0<\lambda_T(\gamma_j-\gamma_i)\le q$ with both labels in the block.
All three terms on the right are nonnegative. For fixed $0\le q<Q$ one eventually
has $\lambda_{2T}w\le Q$ and $2T\lambda_{2T}/D_T\to2$. Hence the
dyadic closed box and strict forward count both tend to zero. Allowing
the partner to extend past $2T$ adds exactly $C_{2T}(w)/D_T$ once
$w\le1$. This term tends to zero by the unit-interval count bound.

### Incompatibility and the cost of separation

[Positive-gap PCC](../Analysis/MontgomeryPositiveGapDensity.lean)
gives the [dyadic forward limit](../Analysis/DyadicAnchoredPairTransfer.lean)

$$
m(q)=\int_0^q (1-\operatorname{sinc}^2(\pi u))\,du>0 \qquad(q>0).
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero.
[Strict positivity](../Analysis/MontgomeryLatticeSineComparison.lean)
at $q=Q/2$ contradicts the zero limit. Even positive limiting
forward mass at arbitrarily small fixed widths suffices. The argument
needs no assumption on the atom at gap zero. Full dyadic GUE2 implies
positive-gap PCC, so it also contradicts the original comparison.

There is a [quantitative consequence](../Analysis/FZComparisonPCC.lean).
For every $b>0$, under PCC, every deletion enforcing separation
$>b/\log T$ at any sufficiently large cutoff costs at least
$\delta_b N(T)$ labels. Indeed, choose $J$ so $C_{Q,1}/J<m(Q)/2$.
Eventually the normalized box is at least $m(Q)$ by the positive-gap
limit at $Q$, and $N(T)\le2T\lambda_T$. One can take
$\delta_b=m(Q)/(16J)$. This uses no assumption on the retained
real parts or multiplicities.

## 4. Count clusters using both circles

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

## 5. A one-sided bound for almost every frequency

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

**AnnularComparison.** For arbitrarily large $H$ there should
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

[The converse and unconditional bounds](FZAnnularEquivalence.md)
show that this aggregate condition is equivalent to local mass. In
particular, whenever the earlier pointwise transfer applies, its local
mass conclusion implies the aggregate condition. The square sum alone
does not control the full rows. The uniform linear bound now holds
for almost every positive $\alpha$, simultaneously for $0\le c<1$.
The lift to every prescribed positive frequency uses RH in
[annularComparison_of_RH](../Analysis/FZAnnularRH.lean). The unconditional
version for every prescribed frequency remains open in Lean.

## Dependencies

The pointwise target is the hypothesis of the earlier shifted transfer.
The spacing argument uses the project's
[dyadic first-gap transfer](../Analysis/AriasRodgersDyadicFirstGap.lean)
and [sine-Palm asymptotic](../Analysis/SinePalmFirstGapFredholm.lean).
The circle formula uses Mathlib's `MeromorphicOn.circleAverage_log_norm`.
See [the endpoint notes](FZEndpointEstimates.md) for the earlier
analytic proposal, separate from the checked implications above.
