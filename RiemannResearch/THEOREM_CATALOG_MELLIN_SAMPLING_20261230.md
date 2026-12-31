# Mellin sampling at zeta ordinates

Source is the nine-page note *Mellin sampling at zeta ordinates*. All files are in
`RiemannResearch/Analysis`. The main declarations are under
`RiemannResearch.Analysis.UnitProbe.MellinSampling`.
The frequencies use `ThreePrimeFirstGap.ordinate` and `Zeta23.Ncount` with multiplicity.
The laws use `UnitProbe.heights` and `ordinarySine`.

## Established results

| Pages | Declaration | Scope |
| --- | --- | --- |
| 4 | `MellinSampleTranslation.boundary`, `shift_limit` | Exact dyadic boundary correction and vanishing averaged shift error for measurable tests of absolute value at most one. |
| 5 | `MellinSampleGaussian.shift_bounds`, `central_not_prime_pow`, `phase_gap`, `series_bound` | Rational enclosure, prime-power exclusion and summable prime majorant without RH. |
| 5, 8 | `MellinSampleGaussian.actual_mass_lower_log`, `MellinSamplePositive.weight_sum`, `mass_ratio`, `adjacent_masses` | For actual ordinates the weights are summable, the mass is eventually at least exp(−1/2) √R log(R)/32 and the mass divided by N(R) tends to zero. The adjacent masses sum to at most exp(R/16) times the central mass eventually. |
| 1, 6 | `empty_discrepancy`, `gap_nonzero`, `entire_extension`, `gap_ae`, `eq_of_tail` | Empty probes agree identically. Distinct probability laws disagree on some sample above any cutoff. |
| 7 | `unit_iff_cosine_tail` | Under RH, convergence of the real cosine discrepancies to zero on any positive ordinate tail is equivalent to `UnitLimit ordinarySine`. |
| 1, 7 | `criterion503_of_unit`, `criterion_of_503` | Under RH the unit limit implies the original 0.503 criterion. That implies the relaxed 0.50000019 criterion by inclusion. |
| 9 | `actual_window_decay` | (A) implies the positive-part upper bound for the actual ordinates. The height limit superior is taken after summing at fixed R. |

## Analytic results

### A. Deterministic and reference-law estimates, pages 2–4

- `MellinSampleOscillation.pole_lower`, `deterministic_flat`, and `deterministic_shift` use summability at the origin and the specified point and crowd conditions. Averaging logarithmic distances gives a circle of radius in [1/4, 1/2] centered at a nearby upper pole. Each enclosed label contributes −1 to the first contour moment, including coincident labels. Divided differences and regularized integration by parts give the estimate on the good event. The far case uses positive curvature.
- `height_shift_identity`, `height_shift_bound` and `height_label_sum` give the exact translated reading, dyadic boundary cost and summable expansion with multiplicity under RH. `height_labelled` connects them to the deterministic result.
- `SineVoidLaw.reorigin_preserving`, `sine_shift_identity`, `sine_label_sum` and `MellinSampleTails.sineHole_bound` establish reference translation, summability and the hole bound. `MellinSampleTails.ordinary_poisson_crowd` gives the crowd bound by domination of the local law and exponential moments of the unit cells. `sine_individual` proves the ordinary sine part of A.

### B. Signed Gaussian averages, page 5

Under RH, `MellinSampleGaussian.paired_formula_exact` retains the pole, prime and gamma terms of the actual explicit formula. The gamma estimate uses a finite contour in the right half-plane and bounds both tails separately. `actual_formula_bound`, `envelope_of_rh` and `actual_signed_of_rh` apply to the labelled positive ordinates. `uniform_signed_of_rh` gives B with constants uniform in both the centers and the height.

### C. One-sided criteria, pages 6–7

- `gap_log_integral` uses a disk map, Jensen's inequality and Fatou's lemma. `gap_levels` bounds level crossings uniformly near zero.
- `actual_small_boxes` derives the fixed-interval bound under RH from the completed zeta logarithmic derivative and approximation by Cauchy profiles. Finite interval coverings yield `positive_transfer` and `small_values`.
- `projection` removes the carrier on a half-period grid. `MellinSampleSharp.sharp_count` bounds the real zeros of the projected transform. `MellinSampleAlternation.alternate` and `MellinSampleRows.average_row` convert that count into an integral over the grid offset. Dominated convergence permits a different starting index for each offset. This proves `sign_length` without the angular area formula.
- Under RH, `different_laws_bound` gives upper density at most 0.5000001886 for distinct laws. `one_sided_iff` proves both the 0.50000019 relaxed criterion and the 0.503 zero-tolerance criterion equivalent to `UnitLimit ordinarySine`. The height limit superior precedes the sample-density limit. The earlier angular crossing inputs are unnecessary for this proof.

### D. Positive Gaussian averages, page 8

Under RH, `dichotomy_of_rh` gives the exact alternatives for each fixed finite set. Convergence makes every positive average vanish at every positive radius. Failure gives eventual positivity and logarithmic rate zero. `positive_of_rh` is the equivalence with exponential decay on a cofinal set for each finite probe. `sampling_limits` gives the unit, joint Laplace, rational hole and Palm limits under any one of the three sampling conditions.

## Conditional research reductions and open obligations

### A. Actual height statistics

`individual_of_tails` uses RH, the unshifted crowd estimate and the height hole bound. `individual_of_moment` and `positive_window_of_moment` reduce A and its positive-window consequence to two arithmetic estimates independent of the centers. The empty discrepancy vanishes identically. Alternatively, `individual_of_smooth` takes `UniformCrowd` and `SmoothMoment` directly. The normalization steps `rodgersTail_of_uniform` and `heightHole_of_smooth` handle the inclusive threshold, the closed height interval and the weighted whole-line average.

- Open — `RodgersTail` for the actual multiplicity-weighted Cauchy sum. The required upper tail has exponent −a K log K, for fixed K before taking the height limit. `rodgersTail_of_majorant` reduces this to `RodgersMajorant`, a pointwise upper bound by a short prime Dirichlet polynomial with bounded squared coefficient mass. The prime moment estimate is proved. The pointwise comparison remains open. [Rodgers, Theorem 1.1](https://arxiv.org/pdf/1502.05658) gives the Cauchy tail under RH, including multiplicities. Its proof has yet to be formalized here.
- Open — `CenteredMoment`, a uniform bound for the centered second moment of one family of smoothed zero statistics at sufficiently large fixed widths, or a direct proof of `HeightHole`. The transfer `heightHole_of_moment` uses the full zero multiplicities. The source is [Hughes and Rudnick, Theorem 1.1](https://arxiv.org/pdf/math/0208220) at moment order two and averaging length T. For the scaled test f(x/d) with smooth compactly supported Fourier transform, the support shrinks inside (−1,1) and the limiting variance is independent of d. A nonnegative weight bounded below on [0,1] transfers the bound to the dyadic interval. The passage from the smooth moment to the hole bound is proved. Construction of the test and the underlying moment asymptotic remain open in Lean.

### Actual convergence and the comparison example

- Open — Establish the one-sided density bound or the cofinal exponential positive-part bound on the actual height laws. B controls a signed sum. The decay rate in A is too weak to imply the exponential bound in D.
- Open — For the separate page 8 illustration, construct the shifted half-lattice comparison process and prove the claimed support properties. `MellinSampleSeparation.laws_ne` is conditional on its support inputs. This example is independent of A–D.

The analytic results use no GUE or GRH hypothesis. The equivalences leave the convergence of the actual ordinates open.
