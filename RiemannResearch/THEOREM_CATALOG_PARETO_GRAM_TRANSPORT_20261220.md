# Pareto Gram projection, transport and horizontal doubling

[ParetoGramTransport](RH/ParetoGramTransport.lean),
[ParetoGramDoubling](RH/ParetoGramDoubling.lean),
[ParetoGramWidth](RH/ParetoGramWidth.lean) and
[ParetoGramHeight](RH/ParetoGramHeight.lean) use the namespace
`RiemannResearch.RH.Pareto.GramTransport`. The starting point is the
multiplicity formula in Compact Orbit, *Compact Orbit Pareto Rows*, §02.

The [rational grids](THEOREM_CATALOG_XI_RATIONAL_FOCUS_20261221.md)
continue the 22.4961 certificate by conditional shell tests. The signed
reading bound on every new shell remains open. Full scans with these
paired kernels require at least fourth-power growth in the node count.

## Established identities

- `optimal_iff`, `swap_optimal` and `unique_iff_injective` characterize
  all labelled minimizers of the phase cost. A transposition of distinct
  labels on the same row is an explicit second minimizer.
- `gram_hasSum`, `gram_energy` and `gram_null_iff_sites` use the entire
  Pareto series. Site index n in Lean denotes the integer n + 1.
- `doubling_limit` gives the exact right-hand limit of the modulus ratio
  at a fixed height. If the critical point has order m, the limit is 2^m.
  This includes m = 0 at a nonzero value of zeta.
- `multiple_interval` shows that an order of at least two violates the
  factor-three test throughout the interval of radius h/2 about that height
  for all sufficiently small positive h. The local factorization of zeta
  suffices for this implication.

- `width_limit` computes the limit of |bad U h|/h, including a half cell
  at the upper endpoint. `cover_lower` and `cover_upper` sandwich the set
  for all sufficiently small h. These results hold without RH.
- `width_le_trace` bounds the limit by √2 times the centering trace
  N(U) − D(U), counting all distinct positive strip roots through U.
  `radius_two` gives the sharp constant for one interior double.
- `residual_endpoint` controls the complete interval of squared ordinates
  using a single endpoint and a reciprocal sum.

## Conditional research reduction under RH

- `word_test` and `gram_null_iff` identify the nullspace with coefficients
  summing to zero separately at each root. For D distinct roots it suffices
  to use the physical sites 2^a 3^b with a + b < D.
- `orthogonal_projection` proves that `project` is the Gram kernel
  projection. `gram_multiplicity` recovers m = 1/(1 − Πᵢᵢ), and
  `trace_eq` gives trace Π = N − D. The block identities hold directly
  for the explicit centering map. RH identifies its range with the kernel.
- `unique_on_distinct_roots` gives uniqueness for one unit per distinct
  root. `unique_iff`, `unique_iff_diagonal`, `unique_iff_trace` and
  `unique_iff_curvature` concern the original reflected transport on all
  occurrences. Each repeated root forces a diagonal of at least 1/2, a trace
  contribution of at least one and vanishing vertical curvature.
- `cofinal_unique_iff_simple` and `cofinal_trace_iff_simple` include both
  signs of the ordinate by the existing conjugation theorem.
- `unique_iff_doubling` allows any fixed factor strictly between two and
  four. `simple_iff_doubling` and `simple_iff_grid` use the factor three.
  For any arbitrarily high successful cutoff T, one needs arbitrarily small
  h > 0 at that fixed T. At each mesh size only finitely many values enter
  the midpoint test.

- `volume_floor` and `simple_iff_volume` permit a set of failures of
  length strictly below h in [0,T+1]. The extra unit covers endpoints.
  [The width calculation](RH/ParetoGramWidth.md) now documents
  the spectrum for all fixed factors greater than one.
- `simple_iff_joint` allows one pair T,h per scale with both T unbounded
  and h arbitrarily small at the same time. Any fixed positive upper
  constant strictly below √2 suffices.
- `residual_charge` retains the numerator on the critical line.
  `simple_through_224961` gives multiplicity one through 22.4961 on the
  positive side. `no_bad_through_224961` gives an empty exceptional set
  uniformly on [0,U] for U ≤ 22.4961 and sufficiently small positive h.
  `volume_lt_through_214961` uses the original U = T + 1 convention.

## Horizontal doubling spectrum and independent estimates

- [ParetoGramProfile](RH/ParetoGramProfile.lean) proves `uniform_profile_limit`
  and `local_bounds` for the rescaled ratio. `radiusAt_zero` includes equality.
- [ParetoGramWindow](RH/ParetoGramWindow.lean) proves `ratio_limit`
  on every real segment A < B for every c > 1 without RH. Each interior
  site contributes two radii. Each endpoint contributes one.
- [ParetoGramHistogram](RH/ParetoGramHistogram.lean) proves `endpoint_order`,
  `corrected_eq`, `spectrum_eq`, `stop_iff`, `recover_bin` and `invert_eq`
  in the Spectrum namespace. These recover the full critical-line histogram.
  A level between 1 and 2 detects the simple bin. Under RH,
  `simple_from_total` also allows N in its place, and `gram_from_readings`
  needs only higher levels.
- [ParetoGramDensity](RH/ParetoGramDensity.lean) proves `nonsimple_sq_le_width`
  and `density_one_iff_width` under RH. The second moment input comes from
  the checked Fejér inequality at gap zero.
- [ParetoGramEstimates](RH/ParetoGramEstimates.lean) proves
  `gram_nullity_from_readings` under RH. `width_le_distinct_bound` and
  `bad_measure_upper` use the unconditional Zeta23 distinct-count
  theorem. `width_of_asymptotic_pair_estimate` is a conditional transfer,
  with the numerical second moment left as a hypothesis.
  `aggregate_bounds_allow_doubles` exhibits a whole family of counterexamples
  to deductions from those two scalar estimates alone.

## Open obligations

- **Open.** Prove that the factor-three width divided by N tends to zero.
  The unconditional upper bound has a positive coefficient. This saving
  would give density-one simplicity under RH, leaving isolated exceptions.

- **Standing input.** RH is an explicit hypothesis of the transport and
  simplicity reductions.
- **Open.** Establish from RH, independently of simplicity, the inequality

  ‖ζ(1/2 + 2h + it)‖ ≤ 3 ‖ζ(1/2 + h + it)‖

  for every t = (k + 1/2)h ≤ T + h/2, k a nonnegative integer, at
  arbitrarily small h for cofinally many T. A single sequence with
  T → ∞ and h → 0 would suffice. The [Euler-transform test](RH/ParetoGramEuler.md)
  gives a finite arithmetic alternative on paper. Its lower bound is open.
- **Open.** Uniqueness on the labelled sample at every cutoff and
  simplicity of every nontrivial zero remain equivalent targets. Horizontal
  localization, zero optimal cost and a sublinear trace leave room for an
  isolated double zero.
