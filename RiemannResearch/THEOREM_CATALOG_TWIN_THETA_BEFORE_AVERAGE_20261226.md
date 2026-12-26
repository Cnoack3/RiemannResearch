# Mixed theta terms at a common source

[Lean declarations](Analysis/TwinThetaBeforeAverage.lean) · [Proof and analytic estimates](Analysis/TwinThetaBeforeAverage.md) · [Earlier determinant](THEOREM_CATALOG_TWIN_THETA_GRAM_20261222.md)

## Established finite comparisons

In `RiemannResearch.Analysis.TwinThetaBeforeAverage`, all estimates retain
the two labels on the same source unit until after phase multiplication.

- `diagonal`, `split_mixed`, `enclosure`, `positive_iff` separate the
  selected twin count and bound the signed error in terms of the actual
  number of unequal partners.
- `strict_details` identifies the original signed inequality with a strict
  Gram deficit at any valid finest modulus.
- `partner_step`, `other_card`, `endpoint_log`, `wave_close` give the
  two endpoint intervals, their size, and the Lipschitz bound.
- `three_moments` expands the signed filter at frequencies $0,t,2t$.
  `corner_iff` proves its positivity criterion for any physical gap $t$
  satisfying the explicit cost condition on that window.

## Paper results

Under RH one can use an actual pair of ordinates. For the original
coarse resolution a different nonnegative weight on actual ordinates
up to polylogarithmic height gives a signed approximation. Under
Dirichlet GRH the unequal contribution in an average over auxiliary
moduli has an explicit negative main term. The analytic applications
and the existence of suitable real zero data have not been Lean checked here.

## Conditional research reduction

`twins_of_corner` proves the implication from an unbounded sequence
of positive mixed sums satisfying the elementary size conditions.

**Open.** Find an independent lower bound giving that positivity.
The estimate for the unequal pairs alone is consistent with the
absence of selected twins. Ordinary twin infinitude does not require
the added inert and progression restrictions of this sufficient test.

## Arbitrary-order extension

[TwinThetaPowers](Analysis/TwinThetaPowers.lean) · [Proof and window schedules](Analysis/TwinThetaPowers.md)

In `RiemannResearch.Analysis.TwinThetaPowers`, the finite results are

- `signed`, `bounds`, `detect`, `corner_iff_power`, `hit_of_positive` and
  `cost_of_scale` for even powers of the signed mixed source.
- `cos_power`, `power_moment`, `all_moments` and `five_moments` for the
  exact binomial expansion and its collected quartic specialization.
- `short_log`, `flat_close` and `flat_iff` for the smaller cutoff at a
  stationary cosine. The assumed phase equation is explicit.
- `triangle_moment` for the exact integral at every natural exponent.

**Paper results.** The note derives GRH loss constants, growing orders,
uniform sieve bounds, optimal continuous-interval filters, corrected
statistics and a twin-free model for the marginal estimates.

**Conditional research reduction.** `twins_of_powers` allows varying order
and frequency. **Open.** Prove the signed lower bound on unbounded
windows for the actual prime masks.

## Centered Chen correlation

[TwinThetaChen](Analysis/TwinThetaChen.lean) · [Arithmetic estimates](Analysis/TwinThetaChen.md)

The finite results in `RiemannResearch.Analysis.TwinThetaChen` are

- `prime_pairs`, `stationary_five`, `centered_exact` and `strict_iff_gap`
  for the parity contrast on the enlarged row and the original prime fibre.
- `split_reference`, `reference_bounds` and `count_eq` for the Chen comparison.
- `detail_identity`, `twin_of_detail`, `fourier_diagonal` and `fourier_exact`
  for the final binary detail and exact shift-two Fourier integral.

**Paper results.** Lewulis's progression theorem supplies a positive
reference. The log-seven centering cancels the continuous density.
Under RH and Dirichlet GRH the density-scale test can be restricted to
the final averaged binary detail or to the stated Farey band.

**Conditional research reduction.** `twins_of_fourier` uses a strict
comparison on unbounded windows. **Open.** Bound the signed correlation
of the actual prime and centered Chen rows on such windows.

## The centered Farey band

[Proof and assumptions](Analysis/TwinThetaFarey.md)

- `RiemannResearch.Analysis.TwinChenWeight.switched_lower` proves the
  two-threshold Chen inequality, including both triple corrections.
- In `RiemannResearch.Analysis.TwinThetaFarey`, `mediant_width`,
  `variation`, `farey_error` and `sampling_small` give local cell
  geometry, Fourier quadrature and decay of the sampling error.
- `sign_iff` identifies the limiting twin fraction among Chen starts
  under the low-integral estimate and two-sided reference bounds.
  `density_from_deficit` and `twins_of_deficit` also allow a strictly
  positive upper target below the eventual reference lower bound.

**Paper results.** The RH and Dirichlet GRH argument gives a lower
reference coefficient above one fifth of the restricted singular
series. It also gives a logarithmic saving over absolute summation
and a bound for the number of exceptional translations.

**Open.** The signed bound for translation two remains an assumption
of the implication to unbounded prime pairs. Almost-all cancellation
does not exclude that particular exception.
