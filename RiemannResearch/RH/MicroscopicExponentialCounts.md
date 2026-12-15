# Exponential tails for translated zeta counts

Let $L=\log T$, $h=2\pi b/L$ and $K(t)$ be `actualWindowCount T h t`.
For $0\le b\le B$, this is the number of zero occurrences in
$(t,\min(T,t+h)]$ for almost every $0<t\le T$, extended by zero
outside that interval of starting points. Repeated ordinates count with
their full multiplicity. Write $P_j=T^{-1}|\{t:K(t)>j\}|$.

## Main declarations

1. [MicroscopicExponentialTails](../Analysis/MicroscopicExponentialTails.lean)
   proves `expTranslatedCountTail_unconditional` and
   `translated_fourth_and_square`. For each fixed width the normalized fourth
   moment is bounded and the truncated second moment has a pure exponential
   tail. The latter applies the original
   [expTranslatedSquareTail_of_exceedances](../Analysis/MicroscopicCountTail.lean)
   to the proved count estimate.
2. [MicroscopicUpperMoments](../Analysis/MicroscopicUpperMoments.lean)
   proves `uniform_upper_moments`. There is an absolute $c>0$. For each
   $B\ge0$ there are $A_B,H_B$ such that for every real $T\ge H_B$,
   $0\le b\le B$ and integers $J,p\ge0$,

   $$P_J\le A_B e^{-cJ},\qquad
   \frac1T\int_{K>J}K^p\,dt\le
   A_B\left(\sum_{j\ge0}(j+1)^p e^{-cj}\right)(J+1)^p e^{-cJ}.$$

   Thus one retains the count exponent with the polynomial factor.
   For each $0<d<c$, `uniform_pure_moment_tails` absorbs that factor into
   $C_{B,d,p} e^{-dJ}$ without changing the height threshold. At $J=0$
   this gives the full moments of positive order.
3. [MicroscopicExponentialRanks](../Analysis/MicroscopicExponentialRanks.lean)
   proves `uniform_rank_exponent` and `dilation_rank_tail_exponential`.
   For every $Q>0$ the error from cutting at neighbor rank $J$ lies in
   $[0,C_Q r e^{-cJ}]$ uniformly on $0\le r\le Q$, including coincident
   ordinates. This controls the omitted ranks. Identifying the retained
   local correlations with the sine law is a separate problem.
4. [MicroscopicUniformTruncation](../Analysis/MicroscopicUniformTruncation.lean)
   proves the bound $C_Q e^{-cJ}$ for the error in the positive-gap mass
   throughout $[0,Q]$. Theorem `positiveGapPCC_iff_divergent_ranks`
   makes the reduction to any divergent rank schedule unconditional.
   For any set $S$ of chronological labels, put
   $d=|S|/(T L/(2\pi))$. If $d\le1$, `uniform_deleted_pairs` bounds
   its normalized lost pairs by $C_Q d(1-\log d)$ across the same
   widths, with zero cost when $S$ is empty. This normalization uses
   the main term in the count. Theorem `prime_triangleLoss_iff_deleted`
   identifies vanishing prime projection loss on all fixed intervals
   with convergence of the normalized deleted count to zero.
   Neither side of that equivalence is assumed in the rank estimates.

## The analytic step

* [Square-root row](../Analysis/ConreyBaluyotSquareRootStrip.lean).
  Hold the mollifier on row 2 while shifting to $1/2+k/L$.
  The length $N$ satisfies $NL^2 e^{L/4}\le T$ eventually. The signed
  divisor shift decomposition, the CRT remainder and the remote term
  give `gridEnergy T k 2` at most
  $(2\cdot128\pi\cdot512+2704)T e^{-k}$ for $2\le k\le L/4$.
* [Disk and exterior](../Analysis/MicroscopicStripCrowding.lean).
  For a block with top $S$, put $x=k/\log S$. For $2\le k\le(\log S)/96$
  and $h\le x$, more than $30001k$ occurrences force the disk cost plus
  the exterior count divided by $k$ to be at least one on the interior.
  Jensen's estimate controls the disk. The integral of the exterior
  count has a factor $2x$, so dividing by $k$ cancels the logarithm from
  the slope-one density bound. The combined cost is $O(S e^{-k})$.
* [Blocks](../Analysis/MicroscopicExceedanceBlocks.lean) and
  [prefix](../Analysis/MicroscopicExceedancePrefix.lean).
  The two end strips cost at most two. Above the disk range the unit
  count bound $C\log(|t|+3)$ makes the event empty at threshold $Dk$
  with $D=\max(30001,192C)$. Sum the dyadic estimates with a common $k$
  and use a finite count bound on the initial segment. The result holds
  at every sufficiently large real $T$ whenever $k\ge2$, $h\le1$ and
  $2h\log T\le k$. Choose $k=\lfloor J/D\rfloor$ when
  $J/D\ge4\pi B+3$, and use $P_J\le1$ for the rest. This gives $c=1/D$.

## From exceedance to moments

[tail_layers](../Analysis/MicroscopicTailLayers.lean) gives the exact
finite identity for every real sequence $w$. With $N_T$ the number of
occurrences through $T$,

$$\frac1T\int_{K>J} w(K)\,dt=
  \sum_{j=0}^{N_T-1}w(J+j+1)(P_{J+j}-P_{J+j+1}).$$

The difference selects exactly the count $J+j+1$. For powers, bound it
by $P_{J+j}$ and use $J+j+1\le(J+1)(j+1)$. For ranks, the
[shifted binomial cover](../Analysis/MicroscopicRankBinomialTail.lean)
uses weights $j+1$ independent of $J$, so no polynomial in $J$ is needed.

The input estimates concern the translated counts of the actual zeta
occurrences. No RH, pair correlation, simplicity or random matrix
hypothesis enters these conclusions.
