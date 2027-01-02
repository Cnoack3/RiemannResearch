# Four arguments from Write Up Theorems Recommended

The [Recommendations tab](https://write-up-theorems-recommended.dreamymeter1.chatgpt.site/#recommendations) records the proposals and outcomes. The implications below distinguish the tested criteria from the remaining arithmetic inputs.

## Reciprocal-height probes

[ReciprocalUnitTests.lean](Analysis/ReciprocalUnitTests.lean), namespace `RiemannResearch.Analysis.UnitProbe`.

Under RH, `reciprocal_transform_bound` compares the transforms for the actual xi readings and the reciprocal terms, with multiplicities and weights retained. If $L=\log T/(2\pi)$ and $d=2/(LT)<1$, the absolute difference is at most $(d+d^2)/(e(1-d))$ for every finite family of centers and nonnegative weights. The error tends to zero even for growing families by `reciprocal_transform_zero`. For any reference law, `reciprocal_iff_unit` transfers the convergence criterion in both directions. For the ordinary sine law, `jointLaplace_of_reciprocal` gives the full joint law from that criterion.

**Open.** Establish the reciprocal convergence for the actual ordinates. The comparison only transfers the limit.

## Two screened jump thresholds

[PrimorialBandDecay.lean](Analysis/PrimorialBandDecay.lean) and [PrimorialEndpoints.lean](Analysis/PrimorialEndpoints.lean), namespace `RiemannResearch.Analysis.PrimorialProjection.Adjacent`.

The shared estimate is unconditional. Combine the pole at zero with the gamma integral before taking absolute values. The remaining error of the localized row is $O(X^{-2})$. The theorem `deviation_bound` gives $|D_X(q)|\le K/X$ with one constant for all positive moduli.

In both results the screen requires $X\equiv2\pmod 3$ and excludes perfect powers at $2X+1$ and $2X+3$. A miss means at least one of the two candidates is composite.

- **Unconditional at modulus three.** `card_limit_three` and `mean_limit_fixed_three` turn the fixed-class prime number theorem `WeakPNT_AP` into the required block means. `nonunit_limit_three` controls the class of zero even after multiplication by a logarithm. By `miss_three_unconditional` every fixed threshold above $9/4+(3/2)\log 3$ eventually excludes all screened misses. `four_test_unconditional` detects hits and `twins_iff_four_unconditional` identifies the cofinal criterion. This uses a one-sided bound and requires no rate for the reduced-class means.
- **Sharp limits without GRH.** For $J_3(t)$ the screened miss limsup is $L=9/4+(3/2)\log 3<4$ by `modulus_three_miss_limsup_unconditional`. For the corrected jump $J_3^*(t)=J_3(t)-(3/2)\Lambda(t+1)$ it is $9/4$ by `corrected_miss_limsup`. The tests `sharp_test` and `corrected_test` eventually detect exactly the hits at every fixed cutoff strictly above the corresponding limit. `corrected_iff_fixed_cutoffs` applies to all positive schedules. The signs at the fixed boundaries are left open.
- **Exceptional misses.** `three_split` retains the means from the two adjacent blocks and the signed deviation difference. The curves `backgroundThree` and `crestThree` tend to $9/4$ and $L$. Every late screened miss is at or below the first curve or equals the second. For any $9/4<c<L$, `false_positive_iff_spike` says that a late screened miss exceeds $c$ exactly when $t+1$ is a positive power of three and $\Lambda(2t+1)=\Lambda(2t+3)=\Lambda(t+3)=0$. The moving cutoff `crest_test` separates hits from misses even at the upper curve itself.
- **Counting false positives.** [PrimorialSpikeCount.lean](Analysis/PrimorialSpikeCount.lean) bounds the number of screened misses above a given cutoff. The perfect-power exclusion `power_screen_all` in [PrimorialPowerScreen.lean](Analysis/PrimorialPowerScreen.lean) holds for every pair $2\cdot3^k\pm1$ with $k>0$. The progression $k=13+12n$ gives genuine screened misses tending to the upper level. With $K=\lfloor\log_3(X+1)\rfloor$ and $9/4<c<L$, `falsePositiveCount_bounds` proves $\lfloor(K-1)/12\rfloor-O_c(1)\le F_c(X)\le K+O_c(1)$. These are counts of misses. The recurrence of hits remains open.
- The [screened jump notes](https://write-up-theorems-recommended.dreamymeter1.chatgpt.site/#screened-jumps) also use `normalizedJump` for $\widetilde J_q$ and `crossingMass` for $H_X^{\mathrm{jump}}$. The growing-modulus comparison is a separate paper result.
- **With Dirichlet GRH.** `logarithmic_miss_limsup` gives the sharp upper limit $1$ for $J_1(X)-\log X$ on misses. The theorem `endpoint_false_positives` gives cofinal crossings with both candidates composite for any fixed additive offset below one. The theorems `logarithmic_test` and `twins_iff_offset` apply for every fixed offset above one.

**Open.** Prove cofinal screened crossings above either separating threshold. The equality case for the additive offset one is separate.

## Localized Möbius pairs

[MertensShortPairs.lean](RH/MertensShortPairs.lean), namespace `RiemannResearch.RH.MertensWeightedEnergy.ShortPairs`.

The exact expansion `exact_energy` and the two-sided dilation bound `comparison` retain the clipped upper endpoint and the diagonal. For every fixed $r>1$, `fixed_iff` gives the equivalence of the localized estimate with sparse subcubic energy. This includes $r=101/100$ by `one_percent_iff`. The theorem `sequence_iff` gives both directions along the same divergent sequence. The moving radius is $r=\exp(1/\log X)$. The theorem `rh_and_simple_of_moving` derives RH and simplicity from the one-sided bound `SparseMoving`, with neither conclusion assumed. The sufficient condition `moving_of_liminf` uses a nonpositive lower limit for the signed sum divided by $\log X$.

For $\log X\ge1$, `moving_diagonal_bound` gives $0\le D_X\le2$ and `moving_signed_lower` gives $S_X\ge-2$ for the signed off-diagonal sum. The theorems `moving_iff_abs` and `moving_iff_energy` identify `SparseMoving` with the same cofinal test applied to $|S_X|$ and to the full short-interval second moment $S_X+D_X$, respectively.

The comparison in `diagonal_insufficient` keeps the same clipped overlap weights and takes every coefficient equal to one. The diagonal still satisfies the bound of two, while `unitPairs_lower` gives off-diagonal mass at least $(\log X)/12$ for all sufficiently large $X$. This rules out an argument based solely on the diagonal bound and window support.

**Open.** Prove the cofinal upper bound `SparseMoving` for the actual Möbius coefficients. Its implication for RH and simplicity is one-way.
