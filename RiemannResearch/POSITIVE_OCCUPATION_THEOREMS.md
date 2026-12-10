# Positive occupations and exact Pareto-core passage

**Verification:** The 26 new modules passed targeted checks: the [operator/recovery package](https://app.buildbuddy.io/invocation/e0e8508b-22d8-4016-a352-29a59dcb3e67) the [kernel/coordinate check](https://app.buildbuddy.io/invocation/544a409f-802b-486b-b832-5dc351e3fc81), and the [weighted Fourier-band package check](https://app.buildbuddy.io/invocation/bc6c5074-d7a1-4497-bacf-46b0b87c5324). These receipts are module checks, not a full-project build or a published checkpoint. The scope below distinguishes finite identities, scalar estimates, actual operator statements, conditional probability limits, and the remaining analytic DPP construction. No unconditional RH, GUE, or new Brownian/Airy law theorem is asserted.


### Normalization and indexing

The physical mass is \(P(n)=1/[n(n+1)]\), \(n\ge1\). Mode \(e_j\) comes from conductor \(j+2\); a rank-\(N\) complete prefix contains conductors \(2,\ldots,N+1\). The Mellin reference measure is \(d\mu(t)=dt/(2\pi)\). With \(s_t=1/2+it\),
\[
\phi_j(t)=\frac{\zeta(s_t)}{s_t}q_j(t),\qquad
q_j^\theta(t)=\sqrt{\theta_j}\,q_j(t).
\]
The prime phase convention is \(e^{it\log p}\), and the native real cell is \(\sqrt2\cos(t\log p)\). Finite recovery needs \(\theta_j>0\); the upper bound \(\theta_j\le1\) is used for the positive-contraction/DPP interpretation.

### Module map

| Module | Main declarations | Exact conclusion and retained premise |
|---|---|---|
| [`RH/MellinPositiveOccupations.lean`](RH/MellinPositiveOccupations.lean) | `weightedMode_closedSpace`, `detectedEnergy_eq_zero_iff`, `constantEnergy_defect`, `prefixGeometricEnergy_tendsto`, `riemannHypothesis_of_prefixGeometric_energy` | Positive weights retain the actual legal mode span and detection nullspace. Weighted constant deficit equals the original residual plus occupation loss. The RH endpoint assumes energy saturation at one. |
| [`RH/MellinBudgetOccupations.lean`](RH/MellinBudgetOccupations.lean) | `budgetDiagonal_le_two`, `budgetLocalMass_tail_le`, `budgetLocalMass_tendsto_zero` | The explicit weights \(2^{-j}/[4\log(j+2)+256]\) retain every mode, have diagonal at most two, and give local mass tail at most \(2^{1-N}\mu(B)\). |
| [`RH/MellinPrefixBudget.lean`](RH/MellinPrefixBudget.lean) | `prefixBudgetOccupation_head`, `prefixBudgetOccupation_summable`, `prefixBudgetDiagonal_le`, `prefixBudgetLocalMass_tendsto_zero`, `prefixBudgetEnergy_tendsto` | Occupation one on \(j<N\), followed by a positive envelope-normalized geometric tail, gives finite global trace and diagonal \(\le4\log(N+1)+258\). Exact finite recovery and the full constant-energy target are retained. |
| [`Analysis/HarmonicPrefixBound.lean`](Analysis/HarmonicPrefixBound.lean) | `harmonicPrefix_eq`, `harmonicPrefix_mono_of_prefix`, `harmonic_tsum_le_of_log_prefix` | Finite Abel summation and a logarithmic-prefix majorant give a uniform harmonic bound. The finite terminal term is retained. |
| [`RH/MellinHarmonicOccupations.lean`](RH/MellinHarmonicOccupations.lean) | `harmonicOccupation_not_summable`, `harmonic_weightedMode_closedSpace`, `harmonicDiagonal_le`, `harmonicLocalMass_le`, `harmonicLocalMass_tendsto_zero` | Harmonic occupations have divergent global sum, preserve the full legal span, and satisfy the uniform diagonal/local-mass bound \(C=4\log2+260\). Shrinking-measure windows have vanishing mass. |
| [`RH/MellinPrefixHarmonicOccupations.lean`](RH/MellinPrefixHarmonicOccupations.lean) | `prefixHarmonicOccupation_not_summable`, `prefixHarmonicLocalMass_eq`, `prefixHarmonicLocalMass_le`, `prefixHarmonicEnergy_tendsto` | Occupation one on \(j<N\), followed by the harmonic tail, keeps infinite global occupation sum and local mass \(\le[4\log(N+1)+4\log2+516]\mu(B)\). |
| [`Analysis/PositiveOccupationOperator.lean`](Analysis/PositiveOccupationOperator.lean) | `operator_positive`, `operator_adjoint`, `operator_norm_le_one`, `operator_eigenvector`, `operator_eq_iff_occupations_eq`, `operator_eq_zero_iff_modes`, `operator_range_closure`, `compression_tail_traceNorm` | Occupations in \([0,1]\) define an actual bounded positive contraction without a global summability assumption. Strict positivity gives the original mode nullspace and range closure. Local square-column summability gives exact compressed nuclear-norm tails; global nuclearity separately requires summable occupations. Labeled eigenpairs do not classify the complete spectrum. |
| [`RH/MellinOccupationCompression.lean`](RH/MellinOccupationCompression.lean) | `operator_kernel_iff`, `operator_range_closure`, `weightedColumn_sq`, `compression_tail_traceNorm`, `harmonicCompression_traceNorm_tendsto_zero`, `prefixBudgetCompression_traceNorm_tendsto_zero` | Instantiates the bounded operator on the actual angular-frequency \(L^2\) modes. The window restriction has norm at most one, and its positive nuclear compression has exact omitted weighted-mass norm. Harmonic and growing-prefix local budgets apply to actual window operators. |
| [`RH/MellinOccupationSpectralObstruction.lean`](RH/MellinOccupationSpectralObstruction.lean) | `MellinOccupations.operator_cannot_cover_zeta_zeros` | For \(0\le\theta_j\le1\), the actual bounded occupation operator cannot have a nonzero eigenvector at \(-i(\rho-1/2)\) for every actual nontrivial zero \(\rho\). This directly specializes the existing bounded-operator obstruction, without RH. Bounded resolvent transforms of an independently constructed unbounded operator are not excluded. Targeted module check passed. |
| [`Analysis/PositiveOccupationGlobalTrace.lean`](Analysis/PositiveOccupationGlobalTrace.lean), supported by `Analysis/HilbertNuclearDiagonalBound.lean` | `operator_traceNorm_eq_top_of_prefix`, `operator_traceNorm_eq_top` | Finite orthonormal diagonal tests force the actual extended global nuclear norm to be infinite when the nonnegative occupations have divergent sum. No totalized real `tsum` is interpreted as infinity. |
| [`RH/MellinHarmonicGlobalTrace.lean`](RH/MellinHarmonicGlobalTrace.lean) | `harmonicOperator_traceNorm_top`, `prefixHarmonicOperator_traceNorm_top` | The actual harmonic and prefix-harmonic Mellin operators have extended global nuclear norm `⊤`, while the stated bounded-window compressions are nuclear. |
| [`RH/MellinHarmonicTail.lean`](RH/MellinHarmonicTail.lean), using `Analysis/HarmonicTailBound.lean` | `harmonicDiagonal_tail_le`, `harmonicLocalMass_tail_le`, `harmonicCompression_tail_bound` | The precise shifted tail is bounded by \([4\log(N+2)+260]/(N+1)\), with the factor \(\mu(B)\) for local mass and actual compressed nuclear norm. The exact shifted-tail declarations passed their targeted check. |
| [`RH/MellinOccupationKernel.lean`](RH/MellinOccupationKernel.lean) | `prefixHarmonic_pointwiseSummable`, `occupationKernel_hasSum`, `measurable_occupationKernel`, `occupationKernel_hermitian`, `compression_traceNorm_eq_diagonal_integral`, `compression_apply_eq_kernel_integral`, `occupationKernel_at_critical_zero` | Under the displayed pointwise and local square-summability hypotheses, the explicit legal weighted kernel represents the actual compression almost everywhere. Harmonic, budget, prefix-budget, and prefix-harmonic pointwise summability are supplied. The legal kernel still has a zero row at a critical zero; no infinite core-kernel convergence there is asserted. |
| [`RH/ParetoCorePrimeRecovery.lean`](RH/ParetoCorePrimeRecovery.lean) | `recoveredSymbol_eq`, `recoveredColumn_eq`, `recoveredReward_eq`, `recoveredReward_independent_of_occupation` | The complete finite labeled cores recover the raw residue symbol, positive-sign prime phase, and native cosine reward at every real ordinate. No division by the zeta envelope occurs. |
| [`RH/ParetoCoreCoordinates.lean`](RH/ParetoCoreCoordinates.lean) | `modeSymbol_stable`, `modeSymbol_eq_canonical`, `canonicalModeSymbol_factor`, `recoveredSymbol_eq_coordinate_sum`, `rawSymbol_expansion_in_prefix` | Each labeled finite core is independent of its enclosing rank. A single complete rank-\(N\) vector supplies all prime recoveries with \(p-1\le N\). This is a finite identity, with no infinite core-series convergence assertion. |
| [`Analysis/ParetoCorePassage.lean`](Analysis/ParetoCorePassage.lean) | `coreRows_eq`, `coreScore_eq`, `corePassage_eq`, `coreField_eq`, `coreScalar_eq`, `coreJointLaw_eq` | The same prime allocation, common ordinate, row order, clock, endpoints, centering, and occurrence law give the same native finite objects. |
| [`Analysis/ParetoCoreMarkedPassage.lean`](Analysis/ParetoCoreMarkedPassage.lean) | `coreMarkedObservation_eq`, `coreMarkedObservation_difference`, `coreThreeLaw_eq` | The orbit, reflected-cosh, and signed-exponential tracks retain the actual horizontal mark at the same complex zero label. Complete signed differences are unchanged. |
| [`Analysis/ParetoCoreReflectedOrigin.lean`](Analysis/ParetoCoreReflectedOrigin.lean) | `coreMarkedObservation_origin`, `coreReflectedOrigin_critical`, `coreReflectedOrigin_diverges`, `coreReflectedOrigin_weighted_excess_eq`, `coreCofinalReflectedOriginBound_iff_RH` | The recovered raw reflected origin has the same exact affine relation to the centered field, the \(\sqrt2\) cap on critical labels, and divergence for each fixed off-line label along the cubic clock. The same common cofinal upper-bound obligation is equivalent to RH; that upper bound is not proved. |
| [`Analysis/ParetoCoreAiryTransfer.lean`](Analysis/ParetoCoreAiryTransfer.lean) | `coreFieldLaw_tendsto_of_strong_rows`, `coreJointLaw_tendsto_product_of_schedule` | Transfers the existing compact field and Gaussian–sheet weak limits under their strong-row, Brownian, schedule, and joint-comparison hypotheses. Those hypotheses are not discharged by coordinate recovery. |
| [`RH/ParetoCoreRecoveryCost.lean`](RH/ParetoCoreRecoveryCost.lean) | `rawCoefficient_sum_sq`, `recoveryCost_eq`, `coordinateSum_error_sq_le`, `prime_reward_error_sq_le_of_unit_prefix` | Finite Parseval gives the inverse-occupation cost and exact signed coordinate-error formula. Any unit prefix covering prime \(p\) has squared reward-error bound \(2\log p\sum_j|\Delta q_j|^2\). The input is pointwise error in the explicit core readings. |
| [`RH/ParetoPrefixRecoveryCost.lean`](RH/ParetoPrefixRecoveryCost.lean) | `prefix_recoveryCost_eq`, `prefix_prime_recoveryCost_le` | If the unit-occupation prefix covers rank \(p-1\), the coefficient cost is \(\|r_p\|_P^2\le\log p/p\). All later modes may remain positively occupied without amplifying this finite recovery. |
| [`Analysis/ParetoCoreNativeBudget.lean`](Analysis/ParetoCoreNativeBudget.lean) | `nativePrime_lt_prefixRank`, `nativePrime_prefixBudget_unit`, `nativePrefixRank_log_bound`, `nativePrefixRank_log_div_log_tendsto`, `nativePrefixBudget_mass_budget_tendsto_zero` | The first omitted prime supplies a complete unit head for all native cells. Existing `ScheduleLimits` imply \(\log(N(T)+1)/\log T\to0\), so the cubic native schedule lies within the vanishing local-budget regime. |
| [`RH/MellinOccupationUnfolding.lean`](RH/MellinOccupationUnfolding.lean) | `affineWindow_measure`, `harmonicCompression_affine_traceNorm_tendsto_zero`, `nativePrefixBudgetCompression_affine_traceNorm_tendsto_zero`, `quarter_le_log_rank_of_unit_diagonal` | The physical interval \((c+2\pi a/\log T,c+2\pi b/\log T]\) has exact angular mass \((b-a)/\log T\). Harmonic and native-prefix actual compression nuclear norms vanish for arbitrary moving centers. A pointwise unit unfolded-diagonal limit requires \(\alpha\ge1/4\) when \(\log(N+1)/\log T\to\alpha\); this is necessary only. |
| [`RH/MellinOccupationFourierBand.lean`](RH/MellinOccupationFourierBand.lean) | `MontgomeryBand.occupation_positiveBandProbe_quadratic_le`, `occupation_positiveBandProbe_energy_le`, `occupationOperator_sineProbe` | **Targeted check passed.** For \(T>1\), \(0\le\theta_j\le1\), the actual unfolded occupation operator in the fixed chart \(t=T+2\pi x/\log T\) has both positive-band probe quadratic form and squared image norm at most \(8/\log T\), and annihilates the centered sine probe. No global occupation summability is needed. These are same-chart, same-gauge probe statements, not a gauge-invariant DPP-law obstruction or an arbitrary-center assertion. |

The actual bounded operator, its local nuclear compression, and a continuum determinantal probability law are three separate objects. The first two have the source statements above. Infinite-configuration existence/uniqueness and operator-Fredholm probability identities are not supplied by these modules.

### Consequences and open inputs

The finite core identity is
\[
\sum_{j<p-1}\frac{c_{p,j}}{\sqrt{\theta_j}}q_j^\theta(t)
=p^{-1}-p^{-1/2}e^{-it\log p}.
\]
It gives exact native rewards, including at critical zeros. A common finite prefix must satisfy \(N\ge p_{\max}-1\), not merely cover the number of prime slots.

The harmonic legal diagonal estimate does not establish summability of the infinite weighted core diagonal at a critical zero. The legal envelope vanishes there, and the legal weighted kernel still has a zero row. These identities evaluate only finitely many explicit core coordinates per prime. No sparse all-ordinate core-kernel theorem is extended to the harmonic all-mode family.

The checked harmonic density and affine-window theorems give
\[
\mu\!\left(c+\frac{2\pi}{\log T}I\right)=\frac{|I|}{\log T},
\qquad
\operatorname{Tr}A^{\mathrm{unf}}_{\theta,T,c,I}
\le\frac{(4\log2+260)|I|}{\log T}.
\]
The exact affine measure calculation and convergence of the actual compression nuclear norm are checked in `MellinOccupationUnfolding.lean`. The corresponding DPP has an empty microscopic limit once its continuum law is constructed. This differs from the exact recovered passage observable. Infinite DPP existence, its configuration law, and the operator Fredholm identification remain separate from scalar local-mass and operator-compression estimates.

The two unit-prefix constructions retain this conclusion even with a growing cutoff if \(\log(N(T)+1)/\log T\to0\). Their local constants are \(4\log(N+1)+258\) for the budget tail and \(4\log(N+1)+4\log2+516\) for the harmonic tail. The checked native schedule theorem takes \(N\) to be the first omitted prime and proves this logarithmic condition from the existing `ScheduleLimits`, simultaneously retaining exact finite recovery. Its actual affine-window compression limit is stated in the unfolding module. These statements passed the targeted package check.

The sharper harmonic truncation rate
\[
\sum_{j\ge N}\frac{m_j(B)}{j+1}
\le\mu(B)\frac{4\log(N+2)+260}{N+1}
\]
is now the exact source statement `harmonicLocalMass_tail_le`; `harmonicCompression_tail_bound` supplies the corresponding actual operator estimate. The exact tail and operator estimate passed the targeted package check. Uniform off-diagonal harmonic-kernel convergence and continuity follow on paper by Cauchy–Schwarz and the continuous finite features. No local trace tail implies pointwise sampled-core accuracy.

The pointwise necessary exponent bound \(\alpha\ge1/4\) has the checked theorem listed above. The corresponding integrated interval statement remains a paper limit argument from \(\operatorname{Tr}A^{\mathrm{unf}}\le |I|[4\log(N+1)+258]/\log T\). Neither version is a sufficiency or sharpness claim, and neither replaces the stronger existing obstruction for uniformly averaged physical centers. The original prefix band obstructions retain their stated chart and operator gauge; the weighted probe addition treats that same chart and gauge, without a gauge-invariant DPP-law claim.

The RH targets remain full constant-capacity saturation or the exact reflected-origin bound
\[
\exists B\in\mathbb R\;\forall H\in\mathbb R\;\exists T\ge H\;
\forall\rho\in\mathcal Z_{\le T},\quad R^\theta_T(\rho)\le B.
\]
The constant \(B\) is common to all cutoffs and all retained actual zero labels. The Hilbert–Pólya target remains an independently arithmetic self-adjoint domain and a normalized completed-zeta determinant, resolvent, moment, or exact-support identity. Labeled occupation eigenpairs supply none of these identifications. A weak Airy limit alone supplies neither this cofinal bound, actual-zero sine/Palm statistics, nor uniform integrability of marked first moments.

For the same labeled orthonormal family, `operator_eq_iff_occupations_eq` identifies equality of occupation operators with equality of their weights. Since every positive schedule gives the same exactly recovered prime fields, those fields and their transported Airy laws do not determine the occupation operator or its spectrum.


### Proof obligations after the coordinate change

The exact recovery theorems discharge the coordinate-transport step. The following providers retain separate status; none is silently supplied by positivity of occupations or by equality of finite fields.

| Target | Required provider | Status after this update |
|---|---|---|
| RH from the reflected field | One common finite upper bound at cofinally large cutoffs for every actual zero label in each cutoff, as stated by `CoreCofinalReflectedOriginBound`. | **Open arithmetic bound.** The checked equivalence preserves the existing RH criterion and the signal from every fixed off-line label. |
| RH from constant capacity | The prefix occupation energy tends to one, equivalently the original full legal Parseval deficit vanishes. | **Open arithmetic saturation.** The occupation-loss term tends to zero; the original residual is retained. |
| An actual Brownian/Airy limit | Instantiate the law families with genuine Brownian last-passage fields and the Airy sheet; construct `CubicStrongRows` and supply the compact field limit. The joint theorem also requires all three `JointComparisons`. | **Conditional research reduction.** Published Brownian/DOV results supply the intended external interface; these new Lean modules transport the conclusion under explicit inputs. |
| Infinite occupation DPP and Fredholm laws | Construct the continuum configuration law for the actual locally nuclear positive contraction and identify its window PGFs with operator Fredholm determinants. | **Open formal provider; standard analytic construction.** The actual kernel and exact compression-norm identities are checked here. |
| Actual-zero GUE/Palm statistics | Evaluate the required actual-ordinate comparison or indexed joint tests in the correct chart and sampling law. | **Open arithmetic comparison.** Exact finite prime recovery alone does not identify the DPP particles with zero occurrences. |
| Hilbert–Pólya identification | An independently arithmetic unbounded self-adjoint operator with its domain, together with a normalized completed-zeta determinant, resolvent, moment, or exact-support identity covering every nontrivial zero. | **Open spectral identification.** The bounded occupation operator itself cannot carry the unscaled zero spectrum. |
