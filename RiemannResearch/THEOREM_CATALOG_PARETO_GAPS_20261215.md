# Reflected Pareto rows and consecutive gaps

Source for the statements and the reference pairing algorithm is Christian
Noack's *What the reflected Landau rows recover about consecutive zeta gaps*,
15 December 2026. In the Pareto modules site index `n` denotes the integer
`n+1`. The entries below distinguish finite identities, unconditional limits
and analytic hypotheses.

## Established results

* [PrimeParetoPacking](Analysis/PrimeParetoPacking.lean) in
  `Analysis.PrimePareto` proves the sharp two-width identity
  `blend_one`, the overlapping span inequality `packing` with
  rank-dependent cutoffs, `window_lower`, `dilation_gain` and the rational
  certificates `capacity_table`, `packed_tail`, `packed_arithmetic`.
  These are finite inequalities, valid with zero gaps.
* [PrimeParetoInterior](Analysis/PrimeParetoInterior.lean) in
  `Analysis.PrimePareto.Interior` proves `exact_split` on the actual
  dyadic occurrences and `credit_nonneg` for any majorant.
  **Conditional research reduction.** `comparison_iff_gap` reduces the
  sine–Palm law to a one-sided estimate after supplying the full pair
  limit. **Open in Lean** is the Montgomery pair input for the strict
  bandwidth majorant. **Open analytically** is `Comparison` for those
  weights. [The calculation](PRIME_PARETO_PACKING.md) gives the pair
  input on paper under RH and improves the integrated shortfall bound
  from 0.266 to 0.220 on paper. The target is zero.

* [ParetoPrimeHaar](Analysis/ParetoPrimeHaar.lean) in
  `Analysis.ParetoPrimeHaar` builds finite prime words, proves the orbit
  identity `chi_orbit` and Haar orthonormality, and gives the series
  `encode_series`, norm identity `encode_norm` and coefficient inverse
  `decode` for every finite-energy complex sequence. Evaluation on the
  logarithmic orbit is only used for finite words. `closed_image` and
  `haar_edge` identify the closed image and preserve the spatial term
  in the adjacent distance.
* [ParetoReflectedGap](RH/ParetoReflectedGap.lean) in
  `RH.Pareto.ReflectedTransport` proves `normalized_product`, `square_split`,
  `summable_moment`, `spatial_summable`, `radial_summable`, `energy_eq`,
  `moment_floor`, `decoded_zero_iff`, `threshold_iff`, `decoded_bounds`,
  `two_sites_ratio` and `central_fourth`. The chord is the square root
  of the angular remainder divided by the second moment. It preserves
  ties exactly with sites 2 and 3. The sharp cubic error bound with factor
  1/24 needs only site 2 and includes the infinite sum.
* [DyadicParetoGap](Analysis/DyadicParetoGap.lean) in `Analysis.ParetoGap`
  uses the public `AriasRodgersHeight.rankCopy` and `rankCopy_height`
  to realize signed offsets at the global ranks through height 4T.
  `eventually_inside` justifies the finite prefix for every fixed offset.
  `mean_gap` gives limit one. `row_error` controls the scaled error by
  the cubed unfolded gap and the cubed scaled horizontal displacements of
  its two endpoints. `mean_mark_bound` uses `uniformSelbergDensity_one`.
  `clipped_limit` and `block_clipped_limit` need no gap moment hypothesis.
* [ParetoGapSurvival](Analysis/ParetoGapSurvival.lean) in `Analysis.ParetoGap`
  proves `angularTail_eq`, `projected_lower_iff`, `angular_palm_iff`,
  `block_laws_iff` and `path_laws_iff`. Arbitrary edge-dependent site
  sets containing physical site 2 suffice. Projection weights can be any
  nonnegative reals. `RightTest` only requires that strict lower test
  values persist at some larger rational width. `palm_right` discharges
  it for the existing reduced sine Fredholm determinant. Weak-limit
  equivalence is along every escaping sequence for any specified target
  probability on the two-sided gap space.
* [ParetoGapWasserstein](Analysis/ParetoGapWasserstein.lean) proves
  `integrated_tail` and `integrated_projection_of_lower`. The rational tests,
  the matching first moment and right continuity imply convergence to zero
  of the integral of the absolute difference of survival functions.
* [ParetoGapCube](Analysis/ParetoGapCube.lean) in `Analysis.GapCube`
  proves `monomials_dense` and `tendsto_of_laplace`. List entries may be
  repeated. Polynomials determine laws on the countable compact cube.
  Continuity of the inverse negative logarithm is used only at the images
  of finite, nonnegative paths.
* [ParetoGapJoint](Analysis/ParetoGapJoint.lean) proves the layer integrals
  `target_of_law` and `laplace_layer`, the comparison `laplace_dist`, and
  both directions `tests_iff_law` and `tests_iff_row_law` for any specified
  nonnegative target path law with unit coordinate means. `JointTests`
  uses only rational widths and finite lists of offsets with repetitions.
  `JointTests.all_projections` then gives integrated convergence for every
  nonnegative real weighted projection of the actual gaps. These are
  criteria for convergence as real height tends to infinity.
* [ParetoGapPairing](Analysis/ParetoGapPairing.lean) in
  `Analysis.ParetoComparison` formalizes the comparison list by pairing
  successive singletons within each run. `group_levels` uses reflection.
  `paired_ordered`, `same_length`, `same_amplitudes`, `same_costs` and
  `third_ties` track all occurrences, marks and internal ties.
  `fraction_le` allows an arbitrary final successor. `midpoint_smooth`
  and `mid_phase` give the sharp quadratic midpoint cost. `row_control`
  and `full_error` treat the entire Pareto norm.
* [ParetoGapObstruction](Analysis/ParetoGapObstruction.lean) builds the
  actual dyadic input with multiplicities. `palm_half` proves the strict
  lower bound 5/6 by keeping the nonnegative order-two term and bounding
  the remaining Fredholm tail by the exponential series.
  `modified_not_palm` proves that the artificial list fails the rational
  test at 1/2. This does not say that the zeta zeros fail it.
* [ParetoGapShortPairs](Analysis/ParetoGapShortPairs.lean) gives an
  unconditional variant. `edit_exists` replaces only selected disjoint
  pairs, charging at most twice the interval length divided by the cutoff
  for pairs skipped. `edit_sample` uses cutoff $8T/D_T$ so the sum of
  squared displacements charged before the midpoint factor is at most
  $8T^2/D_T$. The same list in `moment_free` keeps the original ordered
  marks, controls every fixed smooth test and the full Pareto row sum at
  the signed scale, and fails the Palm test. The proof uses the dyadic
  count asymptotic, with no gap power assumption. `Edit.landau_bound`
  includes the unsymmetrized Landau test on each moved singleton.

## Inverse Mellin coordinates after Palm conditioning

The equation numbers below refer to Christian Noack's note of 15 December
2026. Empirical averages retain every occurrence, including ties.

* [ParetoPalmModes](RH/ParetoPalmModes.lean) in
  `RH.Pareto.ResidueMellin` proves the phase in (1), `band_palm_phase`,
  and the mean removed energy formula `integrated_band_energy`.
  `mode_gram`, `mode_triangle` and `mode_parseval` give the shifted
  coefficients, the real form of (9) and unit total mass.
  `neg_mode`, `modeWeight_nonneg`, `modeWeight_one` and `modeWeight_tail`
  give the retained-mode law and its exact tails.
* [PalmDilation](Analysis/PalmDilation.lean) proves `triangle`, `sum_rule`
  (5), `balance` (7) and `Upper.converges` in `Analysis.PalmDilation`.
  [PalmDilationMultiplier](Analysis/PalmDilationMultiplier.lean) proves
  `multiplier_ne_zero` on the strip in (4).
  [PalmDilationInversion](Analysis/PalmDilationInversion.lean) uses
  `second_difference`, `difference_error` and `law_of_profile` to recover
  the law directly by cosine tests. The proof allows mass at zero.
* [DyadicDilationLaw](Analysis/DyadicDilationLaw.lean) proves
  `ParetoGap.dilationUpper_iff_law` (6) on the full two-sided path.
  The target is any `UnitGaps` law. The finite list of signed offsets
  may repeat, implementing all nonnegative integer weights.
* [PalmFejerInterpolation](Analysis/PalmFejerInterpolation.lean) proves
  `phase_interpolate` and `fejer_signed`, with signed errors between
  $-x^2/48$ and $5x^2/48$ in (12), including at resonance.
  [SinglePrimeDilation](Analysis/SinglePrimeDilation.lean) proves
  `positiveAverage_error` and `law_iff_positiveAverage` for any one
  fixed prime. The convergence proof uses first moments only.
* [PalmModeArray](Analysis/PalmModeArray.lean) proves `tensor`, `mixture`
  and `lower_iff_total_variation`. [FixedBandGapModes](Analysis/FixedBandGapModes.lean)
  proves `fixed_band_upgrade` and `retained_upgrade` for actual dyadic
  samples. These give convergence in the sum norm of the mode probability
  arrays from the one-sided comparisons of (10).
* [NegativeModeApproximation](Analysis/NegativeModeApproximation.lean)
  proves `Stable.damped` and `Stable.clipped` by polynomial approximation
  of the exponential integral. [NegativeModeTests](Analysis/NegativeModeTests.lean)
  proves `Negative.laplace` by taking products and removing a cutoff whose
  expected mass tends to one under the target. [FixedBandGapLaw](Analysis/FixedBandGapLaw.lean)
  gives `fixed_band_iff_law`, `negative_tests_iff_law` and `retained_iff_law`
  for any one fixed positive band with distinct offsets. The target law
  is nonnegative and avoids the resonance lattice coordinatewise.
  `avoidsLattice_of_atomless` verifies the latter from atomless marginals.
  The actual sample needs no gap moments for these implications.
* [PalmCoefficientError](Analysis/PalmCoefficientError.lean) proves
  `energy_bound` and `restored_energy`. [PrimeModeInterpolation](Analysis/PrimeModeInterpolation.lean)
  gives `adjacent_powers`, `interpolation_row` and `recovered_bound` (11),
  with the lost mass restored at zero.
* [PalmIntensityIntegral](Analysis/PalmIntensityIntegral.lean) proves
  `palm_intensity_integral`, the integral in (8).
  [DyadicSincTies](Analysis/DyadicSincTies.lean) proves `sincTotal_limit`,
  `density_of_fixed_sinc` and `density_iff_moving_sinc`, distinguishing
  an unbounded family of fixed scales from a scale chosen for each block.
* [GUEHermiteOrdinaryVoid](Analysis/GUEHermiteOrdinaryVoid.lean) gives
  the exact finite expansion `windowDet_eq_series`, the Hermite limit
  `windowDet_tendsto_sine`, and `sineFredholmVoid_bounds`, which proves
  $0 \le E(s) \le e^{-s}$ for $s \ge 0$. Thus `sineFredholmVoid_tendsto`
  holds without a stationary point-process construction.
* [GUEHermitePalmPositivity](Analysis/GUEHermitePalmPositivity.lean)
  proves `one_sub_windowGram_posSemidef` by projection off the anchor.
  Nested finite compressions imply `palmTwoGapVoid_nonneg` and
  `palm_survival_antitone` in the Hermite bulk limit.
* [SineFredholmSurvival](Analysis/SineFredholmSurvival.lean) uses
  [SineOccupationPalm](Analysis/SineOccupationPalm.lean)'s minimum-coordinate
  expansion. `sineFredholmVoid_zero`, `sineFredholmVoid_deriv` and
  `sineFredholmVoid_derivWithin_zero` give $E(0)=1$, $-E'(s)=P(s)$
  for $s>0$ and $E'_+(0)=-1$, where $P(s)$ is `palmTwoGapVoid 0 s`.
  `integral_palm_survival` gives $E(s)=\int_s^\infty P(t)\,dt$
  including the unit integral at zero. `sineFredholmVoid_sub` gives the
  exact integral between two widths and `palm_survival_exp_bound` gives
  $P(s)\le e^{1-s}$ for $s\ge 1$.
* [SinePalmMarginal](Analysis/SinePalmMarginal.lean) constructs the
  atomless probability `sineFirstGapLaw` with this survival function.
  `sineFirstGapLaw_mean` and `sineFirstGapLaw_mean_pos` both give one.
  `firstPalmLaw_eq_sineFirstGapLaw` identifies the first marginal of
  any forward law satisfying the block formulas.
* [DyadicVoidStopLoss](Analysis/DyadicVoidStopLoss.lean) proves
  `shifted_void_eq` (14), `void_error`, `call_eq` and `boundary_limit`.
  In [DyadicVoidComparison](Analysis/DyadicVoidComparison.lean),
  `model_eq_fredholm` and `model_eq` identify the ordinary determinant
  and the stop loss in (3). `comparison_iff_first_gap` and
  `fredholm_lower_iff_first_gap` give (13) for the canonical first gap
  without model hypotheses. `density_of_comparison`
  and `density_of_relative_spread` give sufficient conditions for
  density one of simple critical-line zeros.
* [RationalVoidDoubling](Analysis/RationalVoidDoubling.lean) proves
  `VoidDoubling.lower_iff` and `actualRationalHoleLimit_iff_doubled`.
  Under `OrderedPalm.SineProcessExists`, (15) is equivalent to convergence
  of the rational finite-union void probabilities.
* [SinePalmDilationModel](Analysis/SinePalmDilationModel.lean) proves
  `PalmMarginals.unitGaps`, `dilationUpper_iff_palm` and
  `fixed_band_iff_palm` for any path law with the canonical coordinate
  marginals. `dilationUpper_iff_fixed_band` equates (6) and (10) for that
  same law. For one spacing, `first_dilation_iff_gap` and
  `first_dilation_iff_two_width` identify the scalar dilation comparison
  with first-gap convergence and (13). `model_integral` expresses the
  stop loss as integrated reduced Fredholm survival.
  `nearest_profile_bound` uses the ordered positive points' first moment
  formula in (8). `spread_event` identifies the actual nested-count event.
  `spread_expansion` gives the terms in the model difference through
  $s^6$, with an explicit bound of order $s^7$ for $2\pi s\le 1$.

### Conditional research reductions

* **Open** for the zeta sample are the upper comparisons (6), the
  fixed-band lower comparisons (10), the two-width lower bounds (13),
  and the finite-union lower bounds (15).
* The first marginal alone does not determine the joint sine-Palm law
  for (6) and (10). Its construction is **open here**, as are the
  ordered-point formula `ReducedFirstMoment` for (8) and
  `SineProcessExists` for (15).
* These modules do not supply the inverse Fredholm operator identity in
  (2), the complex integral evaluation (4) or the
  transfer from rational void convergence to the full rooted process.
  The pointwise interpolation estimates do not assert Fujii's gap moment
  estimates or the corresponding averaged rates.

## Conditional research reductions and open inputs

* `shifted_cubic` reduces every signed-offset `CubicGapBound` to
  `FujiiThird`. Under the corresponding bounds, `mean_error_rate` and
  `test_rate` give the inverse-square logarithmic rate for the unbounded
  mean error and the block Lipschitz tests. **Open in Lean** is the
  classical global gap power estimate itself. The specialization
  [ParetoGapVertical](Analysis/ParetoGapVertical.lean) gives the same
  mean estimate in `projected_rate` with every amplitude one and uses
  only the gap moment input. See Ivić,
  [equations (1.1)–(1.3)](https://arxiv.org/abs/1610.01317).
* [ParetoGapFullPairs](Analysis/ParetoGapFullPairs.lean) in
  `Analysis.ParetoComparison` proves `sample_squares` and `square_prefix`
  unconditionally. They charge each positive internal gap to the prefix
  through height $2T$ and telescope the first power. `sample_second_of_third`
  and `uncut_bounds` use the same **open** input `FujiiThird` to discharge
  the second-moment hypothesis of `smooth_signed_bound` and `signed_bound`.
  Here the global prefix in `FujiiThird` ends with the residual interval
  from the last ordinate to the cutoff.
* `first_integrated` specializes the survival distance to the first-gap
  determinant under (6) and a specified path law with the given marginal.
  `PalmMarginals.unitGaps` provides the unit-mean condition.
  **Open here** is construction of the joint sine-Palm target
  with these properties. The first marginal alone cannot give the joint
  criterion.
* **Open** is the arithmetic lower bound (6) for actual neighbors, and
  its family of joint projection tests at the sine-Palm target. Neither
  the weak-limit comparison nor the auxiliary kernel establishes it.
  No identification of the auxiliary and actual processes is assumed.
