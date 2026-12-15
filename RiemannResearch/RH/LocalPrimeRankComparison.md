# Local arithmetic comparison for positive-gap PCC

The earlier upper test is [positiveGapPCC_iff_interiorAdjacentRanks](../Analysis/MontgomeryAdjacentPrimeRanks.lean).
It treats every occurrence in height order with multiplicity. It makes
no assumption on the limiting proportion of equal ordinates.

The [signed shell comparison](SignedPrimeCancellation.md) gives a second
criterion without a rank parameter. In its rank formulation, a lower
certificate at one cutoff works at every larger cutoff.

## What is proved

Write $L=\log T$, $D_T=TL/(2\pi)$ and $h=2\pi r/L$. For $r>0$ let

$$
w_r(x)=(2r-|x|)_+-2(r-|x|)_+,\qquad
A_{T,J}(r)=\frac1{D_T}\sum_{|i-j|\le J}
 w_r\!\left(\frac{L(\gamma_i-\gamma_j)}{2\pi}\right).
$$

Both orientations count. The weight at zero vanishes even for two
different occurrences with the same ordinate. Let $S(r)=r+2\int_0^r G(u)\,du$
be the sine second moment, with $G$ the cumulative positive-gap sine mass,
and $A_*(r)=S(2r)-2S(r)$. Write $Z_T$ for the repository's
[cesaroSignedTrace](../Analysis/MontgomerySignedCesaroTrace.lean),

$$
Z_T(r)=\frac2r\int_0^r
 \left(\operatorname{sampledArgumentIncrement}(T,q)
        +\operatorname{primeProbeEnergy}(T,q)\right)dq.
$$

The zero counts and the finite prime-power energy are the actual arithmetic
quantities from [the PCC problem](../PCC_REMAINING_PROOF.md). Define

$$
U_{T,J}(r)=A_{T,J}(r)-A_*(r)+\frac r2\min(1,|Z_T(r)|),
\qquad c_J=4J+2-\sqrt{8J(J+1)} .
$$

* **Unconditional.** For every fixed $r>0$ and integer $J\ge1$,
  $\limsup_T U_{T,J}(r)\le(c_J+1/2)r-A_*(r)$.
  In particular $\limsup_T U_{T,J}(r)\le0$ if $2r\ge c_J+1$.
  The simpler sufficient range $(4-\sqrt8)J+2\le2r$ includes
  $J\le(1+1/\sqrt2)(r-1)$. Each width and cutoff can have its own
  height threshold. For the exact comparisons see `adjacentScore_upper`,
  `adjacentScore_wide` and `adjacentScore_linear`.
* **Open.** Prove $\limsup_T U_{T,J}(r)\le0$ for every fixed rational $r>0$
  and integer $J\ge1$ in the remaining range $A_*(r)<(c_J+1/2)r$.
  This family is equivalent to strict positive-gap PCC. At a fixed
  width the free range covers only finitely many ranks.

## The ordered-window calculation

For an origin $t$ let $a,b$ be the populations of two adjacent windows
of length $h$, using $[\!t,t+h)$ and $[t+h,t+2h)$ on the list through $T$.
At one origin the labels of each window are consecutive. Among $k$ labels,
the number of ordered pairs at distance at most $J$ in rank is

$$
F_J(k)=k^2-2\binom{(k-J)_+}{2}.
$$

The long pairs come in both orientations. The count of retained pairs
across the shared boundary is exactly $F_J(a+b)-F_J(a)-F_J(b)$.
Integrating over the whole real line and dividing by $T$ gives $A_{T,J}(r)$
without discarding either endpoint. The [finite count](../Analysis/MicroscopicRetainedProfile.lean),
[window identity](../Analysis/MicroscopicRankWindows.lean) and
[rank integral](../Analysis/MicroscopicAdjacentRankPairs.lean) are exact.

Convexity gives $2F_J(a+b)\le F_J(2a)+F_J(2b)$. For $J/2\le k\le J$,

$$
F_J(2k)-2F_J(k)=(4J+2)k-J(J+1)-2k^2\le c_J k.
$$

For $2k\le J$ the left side is $2k^2$, and for $k\ge J$ it is $J(J+1)$.
Both obey the same bound. Integrating the resulting upper bound
$c_J(a+b)/2$ proves $A_{T,J}(r)\le c_J N(T)h/T$. Finally
$A_*(r)\ge2r^2-r/2$ for $r\ge3/4$ by
[monotonicity of the sine variance and the quartic estimate](../Analysis/SineDilationLower.lean).

## Why the bounded correction suffices

Put $D(r)=2r^{-1}\int_0^r(G(u)-P_T(u))\,du$ and $e(r)=D(r)+Z_T(r)$.
For each fixed $r>0$, $e(r)\to0$. Let $A_T$ use all ranks.
The exact signed identity is

$$
U_{T,J}(r)+\big(A_T(r)-A_{T,J}(r)\big)=
2r\left[Z_T(2r)-Z_T(r)+\tfrac14\min(1,|Z_T(r)|)\right]
+2r(e(r)-e(2r)).
$$

The equal-height atom cancels. On every bounded range $0\le r\le Q$,
the omitted term lies between zero and $C_Q r e^{-cJ}$ for all sufficiently
large $T$. This uses the [exponential window theorem](MicroscopicExponentialCounts.md).
Consequently the rank tests are equivalent to the one-sided arithmetic
comparison

$$
Z_T(2r)+\tfrac14\min(1,|Z_T(r)|)\le Z_T(r)+o(1).
$$

The [two bounds on the deficit](../Analysis/MicroscopicGapDeficitBounds.lean)
give, with an absolute $K$, eventually at each fixed $r>0$,

$$
-(K+2)\le Z_T(r)\le (K+1)(1+r)+1.
$$

A negative trace bounded away from zero would decrease by a fixed
amount under each doubling. A positive trace bounded away from zero
would increase by a fixed amount under each halving. Each contradicts
the corresponding bound after finitely many steps fixed before taking
$T$ large. See [the clipped comparison](../Analysis/MontgomeryClippedPrimeComparison.lean).
Thus $Z_T(r)\to0$ at each positive rational width, exactly PCC.
The converse follows from that limit.

## Keeping the diagonal instead

The earlier raw dilation uses the multiplier $3/2$ in place of $2$.
This keeps ties. For that test the same midpoint method gives
$b_J=4J+2-\sqrt{6J(J+1)}$ in place of $2J+1$. At $J=1$ the
integer calculation gives $5/2$. The [exact loss](../Analysis/MicroscopicRankReserve.lean)
is the sum of the losses against the two individual majorants and the
nonnegative midpoint difference. The [raw fixed-rank upper bound](../Analysis/MicroscopicProfileDilation.lean)
holds if $b_J+1/4\le5r/2$, in particular when
$(4-\sqrt6)J+5/4\le5r/2$, and holds at $J=1$ for $r\ge11/10$.
The old sufficient range was $4J+5\le5r$.

The raw comparison at all ranks and widths is equivalent to dyadic
GUE2, which also requires vanishing tie density. The separate
[corrected comparison](../Analysis/MontgomeryLocalPrimeRanks.lean)
uses the measured collision mass and the full signed trace. Its
[unconditional range](../Analysis/MontgomeryLocalRankBound.lean)
uses the proved uniform collision bound. The adjacent test above
avoids this constant altogether.
