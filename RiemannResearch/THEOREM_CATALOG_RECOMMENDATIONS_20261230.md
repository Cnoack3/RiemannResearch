# Four arguments from Write Up Theorems Recommended

The [Recommendations tab](https://write-up-theorems-recommended.dreamymeter1.chatgpt.site/#recommendations) records the proposals and outcomes. The implications below distinguish the tested criteria from the remaining arithmetic inputs.

## Reciprocal-height probes

[ReciprocalUnitTests.lean](Analysis/ReciprocalUnitTests.lean), namespace `RiemannResearch.Analysis.UnitProbe`.

Under RH, `reciprocal_transform_bound` compares the transforms for the actual xi readings and the reciprocal terms, with multiplicities and weights retained. If $L=\log T/(2\pi)$ and $d=2/(LT)<1$, the absolute difference is at most $(d+d^2)/(e(1-d))$ for every finite family of centers and nonnegative weights. The error tends to zero even for growing families by `reciprocal_transform_zero`. For any reference law, `reciprocal_iff_unit` transfers the convergence criterion in both directions. For the ordinary sine law, `jointLaplace_of_reciprocal` gives the full joint law from that criterion.

**Open.** Establish the reciprocal convergence for the actual ordinates. The comparison only transfers the limit.

## Two screened jump thresholds

[PrimorialBandDecay.lean](Analysis/PrimorialBandDecay.lean) and [PrimorialEndpoints.lean](Analysis/PrimorialEndpoints.lean), namespace `RiemannResearch.Analysis.PrimorialProjection.Adjacent`.

The shared estimate is unconditional. Combine the pole at zero with the gamma integral before taking absolute values. The remaining error of the localized row is $O(X^{-2})$. The theorem `deviation_bound` gives $|D_X(q)|\le K/X$ with one constant for all positive moduli.

Assume Dirichlet GRH in the repository formulation. In both results the screen requires $X\equiv2\pmod 3$ and excludes perfect powers at $2X+1$ and $2X+3$. A miss means at least one of the two candidates is composite.

- `modulus_three_miss_limsup` gives the sharp upper limit $9/4+(3/2)\log 3 <4$ on misses. For sharpness take $X=3^{1+420j}-1$. The theorem `four_test` detects hits eventually on the screen, and `twins_iff_four` gives the cofinal equivalence.
- `logarithmic_miss_limsup` gives the sharp upper limit $1$ for $J_1(X)-\log X$ on misses. The theorem `endpoint_false_positives` gives cofinal crossings with both candidates composite for any fixed additive offset below one. The theorems `logarithmic_test` and `twins_iff_offset` apply for every fixed offset above one.

**Open.** Prove cofinal screened crossings above either separating threshold. The equality case for the additive offset one is separate.

## Localized Möbius pairs

[MertensShortPairs.lean](RH/MertensShortPairs.lean), namespace `RiemannResearch.RH.MertensWeightedEnergy.ShortPairs`.

The exact expansion `exact_energy` and the two-sided dilation bound `comparison` retain the clipped upper endpoint and the diagonal. For every fixed $r>1$, `fixed_iff` gives the equivalence of the localized estimate with sparse subcubic energy. This includes $r=101/100$ by `one_percent_iff`. The theorem `sequence_iff` gives both directions along the same divergent sequence. The moving radius is $r=\exp(1/\log X)$. The theorem `rh_and_simple_of_moving` derives RH and simplicity from the one-sided bound `SparseMoving`, with neither conclusion assumed. The sufficient condition `moving_of_liminf` uses a nonpositive lower limit for the signed sum divided by $\log X$.

**Open.** Prove the signed estimate for the actual Möbius function. The shrinking-window direction is sufficient only.
