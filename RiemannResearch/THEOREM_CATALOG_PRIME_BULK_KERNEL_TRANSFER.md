# From the prime weights to the GUE bulk kernel

The input is the finite von Mangoldt probe from Compact Orbit. Its phases use logarithmic frequencies, and its sum includes prime powers. Ordinary positive-gap PCC is the assertion about the physical ordinates of zeta, counting occurrences with multiplicity and taking strictly positive gaps.

## Finite Hermite and limiting Fourier projections

`GUEHermite.orthogonalProjection_eq_integral` gives the integral action on complex L² of the orthogonal projection onto the first n scaled Hermite functions. `kernel_on_mode` retains precisely the indices below n. `UnitBand.projection_fixed_iff` characterizes the retained Fourier coefficients of a translated unit band. Its integral kernel is `kernel_eq_phase_sinc`, and `kernel_det` gives phase cancellation at every order. `fixedCenter_kernel_eq_unitBand` and `movingCenter_kernel_eq_unitBand` identify the auxiliary Mellin bands [0,1] and [1,2] in the negative-exponential convention. The centered finite-GUE limit and its rate are given below.

### First gap from finite Hermite matrices

The module `Analysis/GUEHermitePalmGap.lean` uses the first n probabilists' Hermite functions at length π/√n around the bulk center. `GUEHermite.PalmGap.bulkKernel_origin_pos` proves that every positive size has a valid anchor. `palmFeature_gram` identifies the projected features with the reduced kernel, and `windowDet_eq_series` gives the exact n by n determinant expansion.

For $s\ge0$ put $C_s=1+3\pi s+(9/2)\pi^2s^2$. At $n\ge\max(2,\pi^2s^2)$, `bulkKernel_error_le` bounds the entrywise error on the closed square $[0,s]^2$ by $C_s/n$, including the diagonal. `bulkLimitOn_hermite` supplies `BulkLimitOn s` directly from the adjacent Hermite modes and the finite Wallis product. `windowDet_tendsto_hermite` gives the reduced sine survival `palmTwoGapVoid 0 s` for the finite window determinants.

At $n\ge2C_s$, `palmKernel_error_le` bounds the reduced kernel error by $8C_s/n$. For every $0\le w\le s$, `windowDet_error_le` bounds the absolute error of the finite determinant by $(8C_s/n)w(1+3w/2)e^{3w/2}$. The proof controls the cofactors of positive semidefinite tuple matrices at each correlation order and sums their integrated bounds using `windowDet_eq_series`.

`iterated_windowDetIntegral_hermite` first takes the matrix size to infinity and then removes the Fourier cutoff. Its characteristic-function target retains the explicit `SinePalmForwardLaw P` specification. The estimate `signedFredholmDifference T ξ (R T) → 0` for actual dyadic zeta occurrences and growing cutoffs remains open at nonzero frequencies.

## The two kernels and the phase

Put $h=x-y$, $k(h)=\operatorname{sinc}(\pi h)$, with $k(0)=1$, and for $T>1$ set

$$
\lambda_n=\frac{\log n}{\log T},\qquad
w_n=\frac{\Lambda(n)}{n\log T},\qquad
\Phi_T(h)=\sum_{0<n\le T} w_n e^{2\pi i h\lambda_n},\qquad
m_T=\Phi_T(0).
$$

The continuum Fourier transform of the uniform distribution on $[0,1]$ is $e^{\pi i h}k(h)$. Lean proves $m_T\to1$ and the explicit bound

$$
\left|e^{-\pi i h}\Phi_T(h)-k(h)\right|
\le \frac{\log 4+4}{\log T}(1+2\pi |h|).
$$

Thus the centered prime kernel converges uniformly on bounded differences. More generally the error tends to zero along any moving differences $|h_T|=o(\log T)$, and the kernel tends to zero if also $|h_T|\to\infty$. Dividing by $m_T$ calibrates its diagonal to one when $m_T>0$, in particular for $T\ge 2$. Every fixed-size determinant of the unnormalized prime matrix converges to the corresponding sine determinant. The finite matrix is positive semidefinite. On the full real line an atom of mass $w>0$ gives a test function on $[0,B]$ with Rayleigh quotient at least $wB$. Taking $B=2/w$ violates the contraction condition for a Lebesgue DPP.

The auxiliary residue–Mellin kernel uses the opposite sign in its logarithmic phase. At center $t_0$, write $t(x)=t_0+2\pi x/\log(N+1)$. Its unfolded kernel and $e^{-2\pi i h}\Phi_T(h)$ approach the same $e^{-\pi i h}k(h)$ at fixed $t_0,x,y$. The finite comparison bound retains the center dependence. Both cutoffs can grow independently. Reduced Palm kernels at the origin converge as well, with every fixed determinant tending to the determinant of $k(x-y)-k(x)k(y)$.

Lean declarations include `centeredPrimeProbeKernel_error`, `centeredPrimeProbeKernel_moving_sub_sine`, `primeProbeKernel_det_tendsto`, `normalized_centeredPrimeProbeKernel_tendsto`, `exists_primeProbeRayleigh_exceeds_one`, `unfoldedResidueKernel_sub_orientedPrimeKernel_bound`, and `orientedPrimeKernel_palm_det_tendsto`.

## Pure primes and sampling a dyadic gap

[PrimeOnlySineKernel.lean](Analysis/PrimeOnlySineKernel.lean) gives the exact discarded higher-power Fourier sum and its norm bound. For primes weighted by log(p)/p the normalized unfolded CDF tends to the uniform CDF on [0,1]. The centered characteristic function tends to sinc(πh), the unnormalized prime-only kernel has error at most C(1+|h|)/log T, and every fixed determinant tends to its sine determinant.

[DyadicPrimeSineGap.lean](Analysis/DyadicPrimeSineGap.lean) selects a uniform consecutive pair entirely in (T,2T], retaining zero multiplicities. Its sum of unfolded gaps is the unfolded first-to-last span. The empirical first moment is eventually bounded and the mean absolute difference between the prime-only kernel and sinc(πh), evaluated at that sampled gap, is O(1/log T). The sine–Palm limit for the distribution of actual spacings remains Open.

The multiplicity-weighted count splits into its critical-line boundary and twice its strictly right tail by reflection. The empirical law of each fixed chronological block of prime-torus observations converges on continuous tests to the diagonal Haar law, both through height T and for genuine starts in \((T,2T]\). In particular three consecutive observations converge to \( (U,U,U) \), and the covariance of two fixed-lag observables is their covariance on a single Haar torus. At a genuine consecutive dyadic ordinate gap, the difference of a Lipschitz test applied to the prime and sine kernels is bounded in absolute empirical mean by its Lipschitz constant times the measured kernel error. The limit for either evaluation therefore exists with value \(L\) exactly when the other has that value. [Multiplicity, covariance and dyadic observations](Analysis/OrdinateSineObservables.lean)

The zeta spacing hypothesis has two fields. The Palm field prescribes the finite-dimensional cumulative-position law by reduced sine determinants. The blocks field asserts convergence of the actual rooted zeta positions to those finite-dimensional laws. The finite prefix-difference identity and the dyadic Riemann–von Mangoldt mass transfer each weak occurrence-label block limit to starts whose entire block lies in \((T,2T]\). Thus the blocks field gives the dyadic block convergence in the repository’s cumulative-position unfolding, while the Palm field identifies its limit. [Dyadic transfer](Analysis/DyadicOrdinateBlockTransfer.lean) A separate cofinal strict collision-score criterion is equivalent to RH together with pointwise simplicity. [Spacing hypothesis](Analysis/ActualSinePalmThreePrimeFirstGap.lean) · [Pointwise criterion](Analysis/PrimePowerMultiplicityTower.lean)

## Two points and the physical PCC test

The two-by-two determinant is exactly

$$
d_T(h)=m_T^2-|\Phi_T(h)|^2
=\sum_{m,n} w_m w_n \bigl[1-\cos(2\pi h(\lambda_m-\lambda_n))\bigr]\ge0.
$$

The limiting bulk determinant is $1-k(h)^2$. Conditioning the limiting process at the origin and deleting that point gives the two-point reduced Palm determinant $1-a^2-b^2-c^2+2abc$, where $a=k(x)$, $b=k(y)$, $c=k(x-y)$. Wolfram independently evaluated the determinants and the continuum Fourier transform. The probe square itself is the Fourier transform of the weighted measure on literal log-frequency differences. Its normalized limit equals the transform of the triangular density $(1-|s|)_+$, namely $k(h)^2$. Consecutive unscaled prime log ratios have a further, distinct, degeneracy.

For a positive rational $q$ let $P_T(q)$ be the repository's normalized count of actual positive zero gaps up to width $q$. The integrated finite determinant is $q m_T^2-B_T(q)$ with $B_T(q)=\int_0^q |\Phi_T(h)|^2\,dh$. Lean proves

$$
\mathrm{PositiveGapPCC}\quad\Longleftrightarrow\quad
\forall q\in\mathbb Q_{>0},\quad
P_T(q)-\frac{1}{m_T^2}\int_0^q d_T(h)\,dh \longrightarrow 0.
$$

The arithmetic integral on the right tends unconditionally to $\int_0^q(1-k(h)^2)\,dh$. Identifying it with the physical zero statistic is the unsolved step. These assertions are `primePairDeterminant_eq_sum`, `normalizedPrimeLogPairTransform_tendsto_tent`, `integral_primePairDeterminant`, and `positiveGapPCC_iff_normalized_primePairMass`.

For the strictly positive dyadic count, `positiveGapPCC_iff_rational_horizontal_prime_pairs` makes ordinary cumulative `PositiveGapPCC` equivalent to the vanishing of `horizontalForwardIncrement T q + primeOnlyHole T q` at every positive rational width. The dyadic split subtracts the equal-ordinate count at each prefix before normalization and bounds pairs that cross the split. **Open:** the signed limit at the actual zero ordinates. [Dyadic signed criterion](Analysis/DyadicPositivePairContour.lean)

## The random physical height in the GUE hypothesis

In [Theorem 2(i)](https://arxiv.org/html/2311.13441v2#S1.SS1), draw one Lebesgue-uniform height $t$ from $(T,2T)$. Keep all actual zero occurrences in their usual chronological order, translate each by the same $t$, and multiply each displacement by $\log T/(2\pi)$. For each compact continuous test, the sum over ordered tuples of distinct labels agrees throughout the dyadic interval with a single finite sum. Coincident physical ordinates keep their distinct occurrence labels. The resulting test is interval-integrable. `conditionI_iff_dyadic_integrals` proves equality of the random-height and integral formulations of this conjecture.

Writing $N(t)$ for the positive occurrence count and $\gamma_1,\gamma_2,\ldots$ for its sorted ordinates, for every label $j\ge 1$ the sampling law gives
$$
\Pr(N(t)=j)=\frac{[\min(2T,\gamma_{j+1})-\max(T,\gamma_j)]_+}{T}.
$$
Lean proves this with labels starting at zero in `height_count_cell_probability`. A zero-length gap receives zero interval length. The point-rooted statistic in §5.2 gives each starting label equal weight, and all coordinates use the same root. For a finite periodic configuration, `periodized_root_test_average` verifies the calculation in Proposition 23 that cancels the common translation when recentering at each label on the circle.

In §§3–5, the paper passes between physical and unfolded correlations by Theorem 18, between unfolded correlations and distribution by Theorems 11 and 13, and between the local process and ordered spacings by Palm rooting in Theorem 26. [Corollaries 35 and 36](https://arxiv.org/html/2311.13441v2#S5.SS3) bound all fixed moments of local counts. `countMoment_iff_uniform_height` proves the probability interpretation for every order and `fourthMoment_iff_uniform_height` identifies the repository's fourth-order specialization. The published existence of the moment bounds and the four-way comparison remain external to these Lean declarations. All-order sine correlation convergence for the actual ordinates is open. [Physical height and finite correlation tests](Analysis/AriasRodgersHeightCondition.lean)

For a Lean proof of Corollary 36, the last display in the v2 PDF needs the moving upper endpoint $x+C|I|/\log T$, as on the preceding line. Cover its physical range $[AT/\log T,2BT/\log T]$ by a bounded number of dyadic intervals. On each one Corollary 35 supplies the moment bound for the moving count. The reference to Proposition 31 at the end of that proof concerns a different, sine-model counting formula.

## The fourth GUE formulation

Arias de Reyna and Rodgers sample a root uniformly from the positive labels 1 through N. Each coordinate is a cumulative displacement from that same root. Their Riemann–Siegel angle uses the logarithm of Gamma continued from its positive real value at height zero. Lean constructs that logarithm and proves that the angle divided by π equals the exact integrated gamma density. A change from N positive labels to the repository's labels 0 through N−1 gives identical finite test averages. [Gamma unfolding](Analysis/RiemannSiegelUnfolding.lean) · [Theorem 2(iv) and §5.2](https://arxiv.org/abs/2311.13441v2)

For a prescribed sine–Palm forward law P, `gueSpacings_iff_conditionIV` identifies `GUESpacings P` exactly with the paper's weak limit on bounded continuous tests. `conditionIV_unique` gives uniqueness of the full candidate law. The reduced sine factorial moment identities on marked tuples imply the joint lower-orthant determinant formula by inclusion–exclusion. This model implication is independent of zeta ordinates. **Open** remains the actual convergence of the zero-rooted blocks to the sine–Palm model, equivalently the paper's other three GUE formulations. [Lean equivalence and model identification](Analysis/AriasRodgersSpacingCondition.lean)

## Transforming the readings $p^{i\gamma}$

For a fixed prime $p$, the repository's circle value at an actual ordinate $a$ is precisely the complex power $p^{ia}$. If the exponent instead uses a whole complex zero $\rho=\beta+i\gamma$, then $p^\rho=p^\beta p^{i\gamma}$ and $|p^{i\rho}|=p^{-\gamma}$. No assumption on $\beta$ enters either identity.

Set $L_T=\log T/(2\pi)$. For any fixed prime and bounded unfolded window, eventually every physical ordinate $a$ in that window satisfies
$$
L_T(a-t)=\frac{L_T}{\log p}\operatorname{Arg}\left(\frac{p^{ia}}{p^{it}}\right).
$$
Before rescaling the centered phase differs from 1 by at most $R\log p/L_T$ in a window of radius $R$. Filtering only by the wrapped one-prime angle can also select distant ordinates. For any three primes $p<q<r$, the two relative coordinates $B(a)=((p/q)^{ia},(q/r)^{ia})$ determine $a$ exactly. Dividing $B(a)$ by $B(t)$ permits exact recovery of $a-t$ at every height. Lean proves equality of the resulting decoded correlation statistic with the zero statistic before integration and equality of the decoded, $\vartheta/\pi$-unfolded chronological blocks before taking a weak limit. The inverse in the three-prime construction acts on exact data. No continuity on the ambient torus, numerical stability or independent proof of a sine spacing law is assumed or inferred.

[Lean phase transformations](Analysis/AriasRodgersPrimeHeight.lean) include `eventually_lift_on_window`, `conditionI_iff_primeReadings`, `gueSpacings_iff_primeConditionIV`, and the conditional pushforward of adjacent unfolded gaps `unfolded_gap_phases_of_conditionIV`. For the separate raw physical phases, [the dyadic chronological block law](Analysis/DyadicOrdinateBlockTransfer.lean) has one repeated Haar state in all fixed successor slots when averaging over admissible starting occurrences in $(T,2T]$.

## Direct GUE spacings and the pointwise threshold

[The direct GUE note](DIRECT_GUE_GAP_RIGIDITY.md) gives the definitions, proofs, open arithmetic input and numerical checks. The main target averages the ordered pair statistic of the full prefix under a uniform cutoff in $(T,2T)$ at the fixed radius $R^3=N(2T)$. In [GUECubicFormFactor](Analysis/GUECubicFormFactor.lean), `four_band_sub` converts two smoothed squared traces to the fourth power of sinc. `pairReference_eq` evaluates the sine triangle reference as $1/(6R^3)-1/(20R^4)$. The exact decomposition `pairError_split` retains the analytic diagonal, the collisions of distinct roots and the nonnegative remainder. `rh_of_dyadic_cubic_formFactor_error` gives RH from a cofinal signed error at most $11/6$. Subtracting the occurrence count as diagonal gives `rh_and_simple_of_dyadic_ordinate_error`, which uses only the ordinates. The quantitative upper bounds remain open.

For the first forward gap, [SinePalmGapResolvent](Analysis/SinePalmGapResolvent.lean) bounds the Janossy series by a cubic and [GapResolvent](Analysis/GapResolvent.lean) controls the regularized inverse-square model moment. [GUEGapRigidity](Analysis/GUEGapRigidity.lean) proves `simple_critical_density_of_gue` from ordinary GUE spacings and `rh_of_gue_of_corrected_resolvent` with an additional cofinal bound. [SineGapResolventBand](Analysis/SineGapResolventBand.lean) and [GUEGapCosine](Analysis/GUEGapCosine.lean) give a compact cosine test and a dyadic upper criterion. [GUEGapAiry](Analysis/GUEGapAiry.lean) proves `airy_tilted_by_gap` under the chronological product inputs and convergence of the total resolvent weight to its Palm limit. All pointwise and sheet conclusions retain their explicit hypotheses.

## The legal Pareto spaces

For the legal full-divisor trial space at $L=\operatorname{lcm}(1,\ldots,M)$, its rank $r_L$ is at most $\tau(L)$. A rank-$r$ orthonormal projection has total integrated two-point determinant $r(r-1)$. Moreover, any selection of ordered pairs among $r_L$ labeled points has at most $r_L^2$ pairs. If $T_M\to\infty$ and $L\le T_M^k$ eventually for any fixed positive integer $k$, both bounds divided by $D_{T_M}=T_M\log(T_M)/(2\pi)$ tend to zero. The sine gap mass is positive for every $q>0$. This rules out the proposed direct global pair transfer at those matched periods and heights. It leaves open the local behavior at other centers and scales.

For the inverse-Gram legal kernel let $Z(t)=\zeta(1/2+it)/(1/2+it)$ and write $A_n$ for the kernel core. Its actual two-by-two determinant at $t,u$ is
$$
|Z(t)|^2 |Z(u)|^2\bigl[A_n(t,t) A_n(u,u)-|A_n(t,u)|^2\bigr].
$$
The finite legal Mellin features vanish at a critical-line zeta zero. Lean factors their inverse-Gram kernel determinants by the zeta envelopes and proves exact zero rows at those ordinates. A unit-modulus phase preserves this vanishing. If scaled sampled critical zeros tend to a nonzero offset, local uniform convergence there to the reduced sine diagonal is impossible because $1-k(x)^2>0$ at every such offset.

Lean declarations include `total_pair_det_integral`, `lcm_divisorTrial_not_sine_gap_mass`, `lcm_divisorTrial_total_pair_det_tendsto_zero`, `kernel_two_point_det_factorization`, `kernel_sample_det_factorization`, and `not_locallyUniform_palm_at_sampled_criticalZeros`.

## Absolute precision and the Hilbert–Pólya question

At height $T$, let $N_T$ count occurrence labels, and let $C_T$ count ordered pairs with identical ordinate, including the diagonal. Reflecting a nontrivial off-line zero across the critical line produces a second zero of the same ordinate. A multiple zero also produces two distinct occurrence labels there. Either gives $C_T-N_T\ge2$ at every sufficiently large height. Adjoining one extra copy of an existing bounded ordinate in an abstract labeled configuration eventually preserves every bounded strictly-positive unfolded-gap test, while it increases $C_T-N_T$ by twice that ordinate's multiplicity. The normalized contribution of that change tends to zero.

For bandwidth $R\ge1$ and the actual normalized Fejér form factor $F_T(R)$ put

$$
\Delta_T(R)=D_T F_T(R)-N_T-\frac{D_T}{3R^2}.
$$

Lean proves the exact decomposition of $\Delta_T(R)$ into $C_T-N_T$, a nonnegative contribution from unequal ordinates, and $-D_T/(3R^2)$. If $R(T)\ge1$ eventually, $\Delta_T(R(T))\to c$, $D_T/R(T)^2\to\kappa$, and $c+\kappa/3<2$, then RH holds and every nontrivial zero has multiplicity one. For $c=0$ the permitted range is $\kappa<6$. The missing input is an absolute estimate on the actual Fejér energy. Bulk determinant convergence by itself loses the two-label signal. A Hilbert–Pólya approach would additionally need an exact spectral correspondence with all nontrivial zeros and multiplicities. Neither finite kernel supplied here establishes that correspondence.

There is also an exact equivalence when the bandwidth is free. Given any lower bandwidth schedule $B(T)$, global RH with simple zeros is equivalent to the existence of $R(T)\ge\max(1,B(T))$ for which both $\Delta_T(R(T))$ and $D_T/R(T)^2$ tend to zero. At fixed height, the limit as $R\to\infty$ of $\Delta_T(R)$ is exactly $C_T-N_T$. Constructing a bandwidth under the assumption of global simplicity and RH proves the forward implication. Establishing the estimates independently for physical zeros is the open direction.

The related declarations are `eventually_adjoin_actualPositiveTest_eq`, `extra_excess_invisible_after_normalization`, `fejerSineRampDiscrepancy_eq`, `global_of_fejerSineRamp_limits`, and `global_iff_exists_fejerSineRamp_schedule`.

## Sources

- [Compact Orbit, signed prime–zero calculation](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/proofs/signed-prime-zero.html) and [three-prime gap tests](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html#three-prime-gap-tests), published version 47, source revision `b79a2e68c5be3ed2fd19b3d04d9b03d7098a2969`.
- [Mellin sine kernels, prime words, and the collision criterion](THEOREM_CATALOG_MELLIN_PRIME_ORBIT_TRANSFER.md) gives the earlier unconditional model limits and the exact global criterion.
