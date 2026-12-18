# What RH gives for prime pairs and zero statistics

**18 December 2026.** This note tracks the 43 [Prime Pair Correlation editions](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#library). The statements in Lean refer to Mathlib's zeta function and the project's actual zero copies. RH enters as a theorem argument wherever needed. No proof of RH or assumption of global simplicity is part of the program.

## 1. Twin primes

For each integer $n>1$, use the statistic

$S_T(n)=-\frac{2\pi\sqrt n}{T\log n}\sum_{0<\gamma\le T}\cos(\gamma\log n).$

The cutoff includes multiplicities. [PrimeSpectrumHeight](Analysis/PrimeSpectrumHeight.lean) starts from the repository's proof of the real Landau estimate. Every integer is at least one unit away from any distinct integer prime power. Controlling this nearest-frequency term gives an absolute $K$ such that for $1<T\le X^2$ and $1<n\le X$, on the critical line through $T$,

$$T\left|S_T(n)-\frac{\Lambda(n)}{\log n}\right| \le KX\log X.$

Under RH a single $A>0$ therefore gives accuracy $1/8$ for all such integers at $T=AX\log X$, for every sufficiently large $X$. Both constants are existential. The reference value $\Lambda(n)/\log n$ is one at primes and at most one half on composites. The continuous function $P(s)=\min(1,\max(0,4s-5/2))$ gives exactly the prime indicator at this height. Multiplying over any finite offset set and summing recovers its count, without rounding or polynomial amplification.

[PrimeWordSignedTransfer](Analysis/PrimeWordSignedTransfer.lean) gives the following test. Fix **any** function $w:\mathbb N\to\mathbb N$, put $X=N+w(N)+2$, and use the same $A$ as above for every choice of $w$. Under RH, infinitely many twins are equivalent to simultaneous readings above $3/4$ at $n,n+2$ for some $N\le n\le N+w(N)$ at arbitrarily large $N$. The set of successful windows still has to be proved unbounded. The signed comparison theorem preserves a positive cofinal margin when two expansions of the same quantity are known. It does not establish such a margin.

[HaarFMZAdaptiveEnergy](Analysis/HaarFMZAdaptiveEnergy.lean) controls the prime energy under RH for **any** selected set $P$ of primes up to $Y$ and real weights of modulus at most one. With $B=K\log^2(2YT)/T$, the error is at most $|P|B(2+2BY)$. This gives the paper's rate by $|P|\le Y$ without invoking a separate prime-count bound. The estimate handles adaptive weights, including signs.

### The Gaussian shortfall

For the exact observable from the shortfall paper, [HaarFMZGaussianHalf](Analysis/HaarFMZGaussianHalf.lean) strengthens the linear upper estimate to a limit. For every $\varepsilon>0$ and all sufficiently large $k$, simultaneously for all positive integers $m$ and every $Y\ge\exp(2mk^4)$,

$|R_{k,m}(Y)-1/2| \le \varepsilon.$

The proof keeps the prime-square correction $1/2$. The short zero trace and the remainder both tend uniformly to zero under RH. The adaptive energy transfer can be made arbitrarily small as well. After taking positive parts and summing,

$\left|D_k(Y)-k/2\right|\le k\varepsilon\qquad(Y\ge\exp(2k^5)).$

The finite block estimate even allows different observing heights for each selected order. This result concerns a one-prime statistic. No shift-two lower bound follows just from its value.

[PrimeDiagonalSecondTerm](Analysis/PrimeDiagonalSecondTerm.lean) proves the unconditional expansion coefficient for the squared Mangoldt diagonal over $(AX,BX]$. In the notation of equation (25), $\log X\,(D_X-(B-A))$ tends to $B\log B-A\log A-(B-A)$. The finite transfer keeps the two prefix errors explicit. The paper's proposed square-root error requires a sharper estimate than the unconditional log-power theorem here.

## 2. Simplicity

For a cutoff $H$, sum over distinct ordinates $0<x\le H$, with multiplicity $m_x$. Set $M_H(t)=2\sum_x m_x e^{-t x^2/2}$ and $V_H(t)=2\sum_x m_x^2 e^{-t x^2}$. [GaussianZeroExcess](Analysis/GaussianZeroExcess.lean) identifies the unnormalised difference

$$V_H(t)-M_H(2t)=2\sum_{0<x\le H}m_x(m_x-1)e^{-t x^2}.$

A double zero forces a persistent contribution of at least $4e^{-t x^2}$. For any fixed real $B$, RH and global simplicity together are equivalent to the following test. For every $\varepsilon>0$, at arbitrarily large $H$ there exists some $t\le B$ such that $V_H(t)\le M_H(2t)+\varepsilon$. The criterion is spectral. To replace these quantities by the two prime-array limits, one must identify both limits. The separate strict integer criterion requires fewer than two ordered excess pairs cofinally. A normalized excess tending to zero leaves open even one isolated double zero.

[ZetaVerticalCurvature](Analysis/ZetaVerticalCurvature.lean) proves, at each critical zero, that for $D(t)=|\zeta(1/2+it)|^2$ one has

$$D''(\gamma)=2|\zeta'(1/2+i\gamma)|^2.$

Under RH this covers every nontrivial zero. The proof derives the equivalence of multiplicity one and nonvanishing derivative via analytic order. Strict positivity at all zeros is still unproved.

## 3. Ordinate statistics and GUE

[MontgomeryOrdinateTransfer](Analysis/MontgomeryOrdinateTransfer.lean) uses $\rho_i-\rho_j=i(\gamma_i-\gamma_j)$ to identify the two pair sums exactly at every frequency, even with arbitrary complex weights on pairs of labels. For the ordinary sum the proof retains the nonnegative integral of the squared Fourier signal. The relative-error conversion is conditional on the indicated absolute error.

[MontgomerySignedOrdinateProfile](Analysis/MontgomerySignedOrdinateProfile.lean) connects this calculation to the repository's signed residual. For $\alpha>0$, write $R_T(\alpha)$ for `normalizedThirdAndPrimeOffDiagonal`. Assuming RH,

$$F_T(\alpha)\to v \quad\Longleftrightarrow\quad R_T(\alpha)\to v-\alpha.$

Taking $v=\min(\alpha,1)$ gives the exact target $-\max(\alpha-1,0)$. The coordinatewise equivalence holds jointly in the product topology. Proving the target limit, controlling an integral over varying frequencies, and proving higher correlations are distinct steps. Pair convergence alone cannot identify the full GUE point process or the joint law of several zeta functions.

[AdaptiveInversePrimePower](Analysis/AdaptiveInversePrimePower.lean) treats a different joint statistic. Pick countably many offsets depending on height and starting rank, all between zero and a common lag $o(\log T)$. Under RH the vectors $(p^{-\rho_{j+k}})_p$ converge against continuous tests of the full array to repeated copies of $(p^{-1/2}\overline{U_p})_p$ for **one** Haar sample. This result leaves the microscopic spacing law open.

## What remains for the three goals

1. **Twin primes.** Prove that the minimum of the two readings exceeds the threshold on arbitrarily large windows, or produce a signed lower bound with a strictly positive cofinal margin and controlled prime-power leakage.
2. **All zeros simple.** Establish an unnormalized comparison at arbitrarily large cutoffs. A lower bound for a proportion of simple zeros leaves the strict collision criterion open.
3. **GUE.** Estimate the residual beyond frequency one. A joint model of zeta functions also needs mixed higher correlations and control of the passage to the limiting process.

## Primary sources reviewed

- [Ford, Meng and Zaharescu, Lemma 1](https://arxiv.org/pdf/1511.06814) supplies the uniform Landau formula used for the integer score. Its Lean input is `fmzRealLandauFormula_unconditional`.
- [Ebadi, December 2026 preprint](https://arxiv.org/abs/2612.25640) gives a lower bound involving a remaining signed term at shift two. The estimate over many shifts does not discharge this particular remainder.
- [Xu, 8 December 2026 revision](https://arxiv.org/abs/2611.34546v3) reports an RH lower bound of 71.274066% for simple zeros. [Goldston, Lee, Schettler and Suriajaya](https://arxiv.org/abs/2503.15449) obtain density one under PCC. Neither controls the unnormalized excess required above.
- [Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, revised September 2026](https://arxiv.org/abs/2501.14545v3) gives the complex-difference normalization. [Lamzouri, November 2026](https://arxiv.org/abs/2611.14486) studies small gaps. The signed criterion here keeps the full positive-frequency remainder.

The literature informs the formulation. No preprint is introduced as an axiom. Wolfram checked the detector threshold, the energy expansion, the Gaussian and curvature identities, the change of target at frequency one, the finite Pareto tail and the Gaussian prime-square normalization. Those symbolic checks supply no Lean proof.

## Coverage of all 43 editions

Each row concerns the new RH deduction on the opening page. Seven opening-page results have a direct proof here and two calculations use an alternative statistic. The remaining 34 rows require more work or record a previously proved component. No row certifies an entire manuscript.

| Status | Papers | Meaning |
|---|---:|---|
| Direct | 7 | The principal mathematical claim identified in the row is checked, with the qualifications in the last column. |
| Alternative | 2 | The target calculation follows by another verified statistic. The paper’s original argument remains distinct. |
| Conditional | 14 | The reduction has explicit extra hypotheses. They still require proof for the specific application. |
| Part | 17 | The indicated component is checked. Other steps remain. |
| Prior | 3 | Existing repository result. No new Lean proof is counted for this row. |

| # | Paper | Status | Lean evidence | Scope or remaining task |
|---:|---|---|---|---|
| 1 | [Logarithmic sampling and twin primes](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-log) | Alternative | `plateau_count`, `constellation_height` and `twins_iff_windows` | The smoothed infinite sampling formula and its tail remain separate. |
| 2 | [Haar phases at the twin-prime scale](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-haar) | Part | `marked_collapse`, `signed_transfer` | Bound the phase replacement and prove the signed expansion for the specific window. |
| 3 | [Prime-dependent paths and pair correlation](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-paths) | Part | `root_difference`, `phase_modulus`, `weighted_pair_transfer` | Diagonal cancellation and the uniform tail for the path weight. |
| 4 | [Twin prime correlation and parity](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-twin) | Part | `centered_exact`, `centered_shift`, `twins_iff_windows` | Prove the von Koch endpoint estimates in the chosen normalization and control the signed product. |
| 5 | [Prime deletions and the signed Haar test](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-delete) | Conditional | `signed_transfer` for any two expansions with a common main observable | Prove both expansions and obtain the cofinal margin for the localized model. |
| 6 | [Averaging the separated-window test](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-sep) | Prior | `separatedContrast_eq_sum` in `DyadicSeparatedWindows` includes tie cancellation | The one-sided separated lower estimate remains open. |
| 7 | [Periodic centering of the prime-pair spectrum](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-period) | Conditional | `exact_parts`, `arc_pointwise`, `arc_energy` in angular frequency | Supply the prime prefix bound including the chosen periodic baseline. |
| 8 | [Zeta ordinates and prime tuple laws](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-tuple) | Direct | `mean_square_error`, `drifting_mean`, `tie_limit`, `cutoff_simple` | The mean uses a fixed sample. A joint height limit needs control of the reciprocal gaps. |
| 9 | [Marked zeta zeros, prime words and twin primes](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-words) | Direct | `marked_identity`, `integer_landau_bound`, `uniform_score`, `common_height` | Finite recovery only. Any one window schedule must succeed cofinally to prove twins. |
| 10 | [The stationary law of a marked zero path](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-traces) | Alternative | `plateau_exact`, `constellation_height` at one common height | Exact continuous test. The original polynomial-amplifier proof remains separate. |
| 11 | [From spectral interval masses to logarithmic prime pairs](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-interval) | Conditional | `lag_expansion`, `lag_error` | Prime-specific endpoint budgets and mass normalization. |
| 12 | [Quantitative logarithmic prime pairs](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-quant) | Part | `diagonal_budget`, `diagonal_log_powers`, `diagonal_second_limit` | The second coefficient is unconditional. The sharper square-root rate needs a von Koch prefix estimate, including the prime-power correction. |
| 13 | [Where uniform spectral discrepancy fails](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-discrep) | Part | `centered_exact` and the earlier `odd_centered_gap_error_bound` | Uniform annulus and first cosine coefficient. |
| 14 | [A one-sided criterion for zeta pair correlation](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-pcc) | Part | `actualCollision_eq_count_add_excess`, `pairs_exact` | The normalized excess requires an extra pair estimate. |
| 15 | [Projected zeros and a one-sided test for PCC](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-project) | Part | Earlier `glss_finite_count_chain` at a cumulative cutoff | A dyadic finite-discrepancy upper inequality still needs the paper’s window input. |
| 16 | [Montgomery pair correlation on the critical line](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-mont) | Conditional | `weighted_pair_transfer`, `factor_exact`, `peak_relative` | Formalize the sharp half-band absolute estimate. The conversion preserves the peak. |
| 17 | [The edge of unit Fourier support](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-edge) | Conditional | `sharp_eq_ordinate`, `edge_bounds` | Supply the three diagonal, energy and form-factor comparison bounds. |
| 18 | [A path to ordinate pair correlation](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-oct) | Part | `pole_integral`, `arctan_difference` at either sign of the shift | Absolute tail summability for the complete zero expansion. |
| 19 | [Simplicity of zeta zeros and the absolute tie count](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-es) | Direct | `collision_cofinal_iff`, `moving_heat_iff` and earlier `glss_finite_count_chain` | An unnormalized strict bound must still be proved at unbounded heights. |
| 20 | [Exterior stop-loss at equal ordinates](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-ex) | Part | `horizontal_vanish`, `strict_tail_empty` | The median exponent still needs the manuscript’s asymptotic theorem. |
| 21 | [The modular map and zeta-zero discrepancy](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-mod) | Direct | `tilt_vanish`, `strict_tail_empty`, `marked_collapse`, `inversePower_line` | A repeated ordinate keeps all labels. |
| 22 | [Marked zeta zeros and the signed Mellin contour](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-marked) | Part | `marked_collapse` and `defect_zero` | A quantitative bound on all four contour sides and the complete prefix. |
| 23 | [Fourier inversion over primes](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-invert) | Conditional | `kernel_inversion` for arbitrary off-centre budgets | Prove the prime kernel estimate by RH partial summation. |
| 24 | [Consecutive zero phases and diagonal Haar limits](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-phase) | Direct | `inversePower_rank`, `adaptive_inverse_limit` | Diagonal law for prime phases. It does not identify unfolded gaps. |
| 25 | [Primewise zero phases and exact conjugate pairing](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-pairing) | Conditional | `paired_eq`, `paired_divisor` under RH at every point to the right of the line | Prove analytic nonvanishing of the correction J from the quadratic Euler-product budget. |
| 26 | [Finite prime sums, the Airy sheet and zero multiplicities](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-air) | Conditional | `heat_exact`, `double_zero_floor`, `heat_limit_iff` | Prove convergence and identify both prime-array limits. The cofinal criterion works without computing separate limits. |
| 27 | [Prime phases and the Airy sheet under RH](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-sheet) | Part | `disk_margin` for every real centre | Fixed-stage distribution limit and finite sign certificates remain separate. |
| 28 | [Where does the KPZ polymer start?](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-kpz) | Part | `strict_tail_empty` | Stochastic comparisons at zero displacement, including the symmetry arguments. |
| 29 | [What one interval of primes can detect](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-window) | Conditional | `prefix_bound` with separate prefix and total errors | Insert the uniform prime-counting estimate and the logarithmic integral scale. |
| 30 | [Haar–FMZ prime energy on the critical line](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-energy) | Direct | `normalization`, `increment_exact`, `adaptive_energy` | The finite estimate suffices for the displayed order using cardinality ≤ Y. No numerical Landau constant is supplied. |
| 31 | [Haar–FMZ shortfalls and dyadic prime weights](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-ind) | Part | `reading_half`, `block_half` and `deficit_average` sharpen the Gaussian estimate | The separate dyadic B(M) inequality still requires numerical explicit-formula bounds. |
| 32 | [Signed FMZ bounds on the critical line](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-fmz) | Prior | `eventually_prime_rh_sobolev_dual` and `rh_scaled_signed_norm_tendsto_zero` in `FMZPrimeRHComparison` | Existing theorem covers integer Sobolev parameters. The new general-weight formula needs a tail proof. |
| 33 | [Prime phases and winding classes](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-winding) | Part | `winding_nonresonance`, `winding_limit` and `winding_test` | Pass from the winding harmonics to the prescribed absolutely continuous test with uniform derivative control. |
| 34 | [A squared tent at zeta ordinates](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-tent) | Conditional | `finite_mode_bound` even without RH | Insert the concrete tent Fourier coefficient bound. The estimate holds for fixed finite frequencies. |
| 35 | [Divisor logarithms and the reduced Palm bound](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-palm) | Conditional | `reduced_palm`, `multiplicity_one` | Requires the legal trial bound at a simple anchor. RH alone gives no nonzero derivative. |
| 36 | [Sparse Mellin quadrature at zeta ordinates](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-sparse) | Part | `gram_entry` for arbitrary pairs of features | Spectrum, determinant and sampling-law assertions beyond entrywise compression. |
| 37 | [Arithmetic projections and the Mellin sine limit](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-dpp) | Prior | `IsDPP.full_occupation_ae_iff` in `Probability/DeterminantalProcess.lean` | Identify the physical projection under RH and supply trace control for the arithmetic sine limit. |
| 38 | [Squarefree Pareto recursion and its infinite DPP](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-infinite) | Part | `stageError_antitone`, `stageError_zero` and `screened_zero` on the complete primorial stages | Supply domination for the particular J, the fixed coefficient limit and the extra-point criterion. |
| 39 | [Counting fluctuations of occupied Pareto Mellin modes](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-occ) | Part | `variance_split`, `noise_floor`, `noise_zero` | Identify the second trace with leakage and pass to infinitely many modes. |
| 40 | [A determinantal process for the mixed Parseval tower](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-tower) | Conditional | `one_hole_minor`, `occupied_prefix`, `hole_tail` and the existing `singleHole_isDPP` | Identify the mixed process with this kernel and verify the stated Pareto masses. |
| 41 | [Inverse Pareto Gram operator and its determinantal laws](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-gram) | Conditional | `signed_limit_of_approx` for arbitrary varying finite-mode approximations | Prove Hlawka discrepancy in the required norm and control approximations by absolutely continuous tests. |
| 42 | [Continuum determinantal laws for Pareto occupations](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-laws) | Conditional | `inactive_product`, `void_probability` with no summability premise on the inactive-event product | Supply the almost-sure void identification for the continuum process and distinguish its window compression. |
| 43 | [Pareto Mellin pairs and the multiplicity of zeta zeros](https://prime-pair-correlation.dreamymeter1.chatgpt.site/#paper-kpzedge) | Direct | `critical_curvature`, `simple_iff_positive` for actual zeta | For the full marginal use the manuscript’s identification with the squared modulus. Positivity everywhere remains open. |

## Lean modules

The 20 new files contain 107 public theorem declarations. The 52 listed checks guard the axioms of selected principal results. Private lemmas and definitions are excluded from the count.

| Source | Theorems | Guarded declarations |
|---|---:|---|
| [PrimeSpectrumHeight.lean](Analysis/PrimeSpectrumHeight.lean) | 8 | `integer_landau_bound`, `uniform_score`, `constellation_height`, `common_height` |
| [PrimeWordSignedTransfer.lean](Analysis/PrimeWordSignedTransfer.lean) | 4 | `centered_shift`, `signed_transfer`, `twins_iff_windows` |
| [HaarFMZAdaptiveEnergy.lean](Analysis/HaarFMZAdaptiveEnergy.lean) | 6 | `adaptive_energy` |
| [GaussianZeroExcess.lean](Analysis/GaussianZeroExcess.lean) | 6 | `moving_heat_iff`, `collision_cofinal_iff`, `heat_limit_iff` |
| [ZetaVerticalCurvature.lean](Analysis/ZetaVerticalCurvature.lean) | 4 | `simple_iff_positive` |
| [MontgomeryOrdinateTransfer.lean](Analysis/MontgomeryOrdinateTransfer.lean) | 14 | `weighted_pair_transfer`, `pairs_gram`, `factor_exact`, `peak_relative`, `cutoff_simple` |
| [MontgomerySignedOrdinateProfile.lean](Analysis/MontgomerySignedOrdinateProfile.lean) | 6 | `pointwise_iff`, `joint_profile_iff`, `edge_bounds` |
| [AdaptiveInversePrimePower.lean](Analysis/AdaptiveInversePrimePower.lean) | 4 | `adaptive_inverse_limit` |
| [FiniteOrdinateTests.lean](Analysis/FiniteOrdinateTests.lean) | 5 | `finite_mode_bound`, `gram_entry`, `kernel_inversion`, `marked_collapse`, `signed_limit_of_approx` |
| [ParetoOccupation.lean](Analysis/ParetoOccupation.lean) | 6 | `variance_split`, `noise_floor`, `noise_zero`, `occupied_prefix` |
| [PairedZetaQuotient.lean](Analysis/PairedZetaQuotient.lean) | 6 | `paired_divisor` |
| [OrdinateKernelIntegrals.lean](Analysis/OrdinateKernelIntegrals.lean) | 5 | `arctan_difference`, `reduced_palm` |
| [PrimeArc.lean](Analysis/PrimeArc.lean) | 3 | `arc_energy` |
| [OrdinateCollisionMean.lean](Analysis/OrdinateCollisionMean.lean) | 3 | `mean_square_error`, `drifting_mean`, `tie_limit` |
| [InfiniteOccupationVoid.lean](Probability/InfiniteOccupationVoid.lean) | 2 | `void_probability` |
| [PrimeWindowErrors.lean](Analysis/PrimeWindowErrors.lean) | 3 | `prefix_bound`, `lag_error` |
| [HaarFMZGaussianHalf.lean](Analysis/HaarFMZGaussianHalf.lean) | 7 | `reading_half`, `block_half`, `deficit_half_uniform`, `deficit_average` |
| [PrimeDiagonalSecondTerm.lean](Analysis/PrimeDiagonalSecondTerm.lean) | 4 | `diagonal_budget`, `diagonal_log_powers`, `diagonal_second_limit` |
| [FixedWindingModes.lean](Analysis/FixedWindingModes.lean) | 5 | `winding_limit`, `winding_test` |
| [SquarefreeStageError.lean](RH/SquarefreeStageError.lean) | 6 | `stageError_antitone`, `stageError_zero`, `screened_zero` |

## Verification and publication

Each row is a successful server checkpoint. The target is the full Bazel `//:RiemannResearch` build with BuildBuddy. Build time is the server's reported verification duration. Queue time is start minus submission. The job total includes the build, source audit, commit and publication. The first status check was scheduled after at least 30 seconds. Subsequent polls used the server interval, typically 60 seconds. Opening round-trip and terminal notification lag were not timed independently.

| Group | Checked SHA | Pushed SHA | Server job | Queue (s) | Build (s) | Total (s) | BuildBuddy |
|---|---|---|---|---:|---:|---:|---|
| Prime detection | `14fa4b7103d6b58cac9091befdf9609cd4fdacb1` | [14fa4b7103d6b58cac9091befdf9609cd4fdacb1](https://github.com/Cnoack3/RiemannResearch/commit/14fa4b7103d6b58cac9091befdf9609cd4fdacb1) | `job_0e4T1mIM4FBOEVvYjxWAu08uZpO11BnI` | 0.004 | 440.596 | 446.883 | [success](https://app.buildbuddy.io/invocation/2bf4a7d0-65bc-41bb-a7bc-ebb941ae6e75) |
| Signed pairs and energy | `a335e0201218bc4dd0806bd55187a230102a5655` | [a335e0201218bc4dd0806bd55187a230102a5655](https://github.com/Cnoack3/RiemannResearch/commit/a335e0201218bc4dd0806bd55187a230102a5655) | `job_NCaytwejsRZQD27gmNG5wjztQJKRaLNq` | 0.005 | 415.6 | 420.253 | [success](https://app.buildbuddy.io/invocation/87e97767-d1cb-4f84-a2f4-8670a83c8570) |
| Simplicity | `ac20923a713f8661fc78b60f713e00e9e156cf75` | [ac20923a713f8661fc78b60f713e00e9e156cf75](https://github.com/Cnoack3/RiemannResearch/commit/ac20923a713f8661fc78b60f713e00e9e156cf75) | `job_2V8ri1xBxf6a7nrl3Iqb-hSjaW_moNWy` | 0.003 | 394.288 | 399.286 | [success](https://app.buildbuddy.io/invocation/7657568e-7379-4da4-8b0d-4ca437533527) |
| Ordinate laws and further estimates | `194df2b781cc9132a33546ece23ec5bddeb091bb` | [194df2b781cc9132a33546ece23ec5bddeb091bb](https://github.com/Cnoack3/RiemannResearch/commit/194df2b781cc9132a33546ece23ec5bddeb091bb) | `job_TzXCwcjKn8SU3-4KoIRwW3Ab0ns1CcOi` | 0.004 | 425.563 | 431.28 | [success](https://app.buildbuddy.io/invocation/019322d9-c02b-40c4-9a89-422a5b00f742) |

The first integration attempt for the fourth group stopped before publication because two files generated an identical name for a local measure instance. The corrected instances have explicit names. The successful fourth checkpoint includes that fix. All twenty Lean sources were compared with the corresponding GitHub files at the fourth SHA after publication.

All new research modules include guarded axiom checks on principal declarations. They allow only the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The hypotheses of a theorem still matter. The build does not certify the unformalized portions of the papers.
