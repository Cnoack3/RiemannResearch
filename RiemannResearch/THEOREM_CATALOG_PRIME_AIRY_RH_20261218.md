# The Critical Line under RH · 18 December 2026

These modules formalize deductions from [The Critical Line](https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#pinning).
The arithmetic theorems take Mathlib's `RiemannHypothesis` as an explicit argument.
No simplicity, spacing law or RH proof is imported as a new axiom.

## Compact passage and finite evaluations

* `RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_channel_prefix_error`
  transfers supplied signed channel prefix bounds to ordered passage.
  The scalar coupling and Brownian interpolation are separate inputs.

* `RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_weighted_row_prefix`
  bounds ordered passage by the sum of supplied weighted row errors.
  Scalar strong approximation and Brownian interpolation are separate inputs.

* `RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_cell_rescaling`
  adds the passage error from supplied cellwise normalization corrections.
  The prime-cell occupancy bound is a separate input.

* `RiemannResearch.Analysis.PrimePhaseKMT.covariance_eigenDefect_le`
  bounds the cell's symmetric covariance eigenvalue defect by its sharp quadratic envelope.
  The Gaussian maximal inequality and process convergence are separate steps.

* `RiemannResearch.Analysis.PrimePhasePassage.passage_eq_of_increment_eq`
  in `Analysis/PrimePhaseDirectedPassage.lean` proves that ordered passage
  agrees for any two real-valued row families with equal increments on the
  endpoint window. This holds for zero rows and coincident endpoints.

Conditional research reductions in `RiemannResearch/Analysis/FourPrimeWeakAiry.lean`,
namespace `RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells`.
These are the two KA-01 transfers from the compact coupling argument.

* `compactDOVMoment_of_realization` pushes a common realization of the
  fields forward to couplings. It takes a.e. measurability, eventual prelimit
  marginals, the proposed limit law and the stretched-exponential moment.
* `finiteEval` and `finiteEval_lipschitz` give evaluation on an arbitrary
  finite tuple with constant one in the supremum metric.
* `CompactDOVMoment.finiteDimensional` gives weak convergence of the
  evaluation laws for every such tuple, including repeated points.

Open inputs for the intended application include the exact native passage
realization and the DOV compact moment for the specified Airy-sheet law.
The arithmetic coupling is a separate obligation. No RH or GRH input is
needed for these transfers.

## Compact transport and the cubic comparison

[Compact transport argument](Analysis/FourPrimeAiryTransport.md) gives the
rates, sharp constants and precise separation of inputs.

* `Analysis/PassageTransportCost.lean`, namespace
  `RiemannResearch.Analysis.PassageCouplingMoment`. Theorems
  `multiplier_spec` and `moment_budget` prove the factorial comparison,
  supremum linear bound and log Jensen bound for real orders. The
  infimum in `wasserstein` ranges over integrable plans and uses extended
  nonnegative values. `vanishingCosts.tendsto`, `vanishingCosts.observations`
  and `vanishingCosts.finiteAt` supply convergence, contraction and
  one-marginal transfer. `capped_cost` upgrades a bounded quadratic error.
* `Analysis/CubicMeshTransport.lean`, namespace
  `RiemannResearch.Analysis.PrimePhasePassage`. `torus_mesh_dist`,
  `mesh_cost` and `cubic_mesh_plan` give the actual-to-Haar estimate
  including integrability and the two marginals. `torus_mesh_cap` and
  `cubic_p_plan` extend this to all orders on the same plan. These
  require no RH.
* `Analysis/CubicPassageTails.lean`, namespace
  `RiemannResearch.Analysis.PrimePhasePassage`. `excessPower_transfer`
  transfers one integrable excess moment to the other marginal.
  `cubic_excess_comparison` gives the two inequalities at every threshold
  for the actual analytic copies and Haar phases. No RH is used here.
  [The accompanying note](Analysis/CubicPassageTails.md) proves the
  uniform integrability application, the more concentrated angular
  coupling and the stretched exponential estimate on paper.
* Conditional research reductions in `Analysis/FourPrimeAiryTransport.lean`,
  namespace `RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells`.
  `CompactDOVMoment.allCosts`, `transport`, `transport_finite` and
  `finiteTransport` use the compact DOV hypothesis. `marked_transport`
  requires joint input. `modified_haar_RH` bounds the modified triple on
  the same occurrence under RH, in orbit, Pareto, Ingham order.

Open for the intended formal application are the precise native DOV
realization, Brownian marginal moments, the KMT provider and higher
moment assembly, and the final joint arithmetic Wasserstein limit.
The analytic argument and the verified transfers are distinguished in
the linked note. No closure of KA-01 or KA-02 is asserted.

## Prime grid

The following declarations are in `RiemannResearch.RH.Burnol.PrimeAiryGrid`.

| Module | Result | Assumptions and scope |
| --- | --- | --- |
| PrimeAiryCorrections | `airy_deficit_eq_error`, `airy_tail_bound`, `airy_deficit_summable_bound` | The signed disk sum vanishes under RH. The omitted tail costs at most R/(s−2) independently of RH. |
| PrimeAiryHigherPowers | `airy_mangoldt_pole`, `airy_nonprime_weight_le`, `airy_higher_power_bound` | The summed higher-power weight is at most 14s before multiplication by R. |
| PrimeAiryXi | `airy_xi_re_nonneg`, `airy_xi_re_upper` | The RH half-plane estimate and the unconditional real-axis ceiling (log s)/2. |
| PrimeAiryArchimedean | `airy_arch_norm`, `airy_arch_iterated` | The origin pole cancels first. The scaled archimedean contribution is at most 2s². |
| PrimeAiryCauchy | `radius_buffer`, `xi_circle_variation`, `xi_cauchy`, `full_at_radius`, `full_cauchy` | Exact derivative identity and positive-order estimate via Borel–Carathéodory and Cauchy. |
| PrimeAiryMargin | `deficit_stride`, `signal_stride`, `signal_linear`, `signal_margin`, `strict_height` | Elementary comparison plus a polynomial budget. The next module supplies that budget. |
| PrimeAiryPinning | `absolute_deficit_RH`, `polynomial_budget_RH`, `uniform_prime_airy`, `unique_origin_RH`, `barrier_zero_RH` | All s ≥ 3 and j ≥ 1. The log signal is strictly below 4j^(2/3)/5, and the origin uniquely maximizes the height. |
| PrimeAiryPinning | `absolute_cell_RH`, `stride_exponential_RH`, `simultaneous_stride_RH`, `block_quiet_RH` | Two-sided control for j ≥ S⁴ on S ≤ s < 2S, exponential stride error for j ≥ 2, all multiples of a single stride and a threshold independent of block length. |
| PrimeAiryRectangles | `Rectangle.counts_RH`, `row_RH`, `reading_bound_RH`, `uniform_signed_RH`, `adaptive_signed_RH` | V = 0, U = 1, E = 0. Both readings are bounded by 2 log(1+256S⁴)/S³ even for a data-dependent cell and sign. |
| PrimeAiryStrideThreshold | `prime_square_lower`, `deficit_square_lower_RH`, `eventual_stride_iff_RH`, `least_eventual_stride_RH` | Perfect squares force late failure below the sharp threshold. Geometric decay gives the upper implication. Parity excludes equality. |
| PrimeAiryStrideThreshold | `squareStride_bounds`, `squareStride_rate` | For s ≥ 3 the least eventual stride is strictly above 2(s−1) log s and at most (2s−1) log s + 1. Its ratio to 2s log s tends to one. |
| PrimeAirySquareLimit | `prime_square_residual`, `deficit_square_limit_RH`, `stride_shortfall_limit_RH`, `stride_shortfall_asymptotic_RH` | At fixed s the normalized shortfall tends to 1/2. The remaining higher powers are bounded at radius s−2/5 before specializing to RH. |
| PrimeAirySquareRate | `deficit_square_rate_RH`, `stride_shortfall_rate_RH` | The absolute error after the leading square term is at most C(s)((s−1)/R)^j, where R = min(s−2/5, √((s−1/2)²+20)). This holds from j = 1. |

The route through the half-plane gives |d| ≤ 16s³ log s + 2s² + 14sR + R/(s−2) for orders j ≥ 2. This suffices for the stronger pinning constant. The finer paper estimate s(log s + 27) and its corresponding all-multiples leading constant remain open in this formalization.

## Conditional research reductions

* **PrimeAiryJointWiener**. In the `Brownian` namespace, `uniform_slice_pin` localizes every maximizing site. `uniform_slice_cdf` uses measurable evaluations, almost sure continuity and no atom at the level. `originTight_of_compact_containment` gives the one-sided increment condition. `joint_grid_probability` controls the union over all sufficiently fine meshes and all centers at each large rank. `joint_cdf` and `joint_finiteCDF` give the joint CDF limits with no relative rate assumption. **Open** for the specific Airy identification are compact containment or one-sided tightness for the actual Wiener top lines, scalar convergence to F₂ and continuity at the evaluation point.
* **PrimeAiryJointSurvival**. `joint_survival` and `joint_log_cost` allow arbitrary schedules of growing rank and mesh, including moving centers. The log cost converges before normalization and vanishes after division by any scale tending to positive infinity. **Open** are the same Wiener inputs and positivity of the limiting zero-level probability.
* **ArithmeticKPZFlat**. `MassBand.airy_flat`, `MassBand.kpz_flat`, `flat_scaled`, `MassBand.parabolic`, `spectrum_trace_RH`, `zero_band_RH`, `deficit_costs_RH`, `family_band`, `family_speeds`, `prime_parabolic_RH`, `prime_deficits_RH` and `physical_speeds_RH` cover bounded profiles and moving tilts. **Open** where used are the integrated prime explicit formula, actual kernel hypotheses and arithmetic family input bounds.
* **CriticalLinePassage**. The RH step and field identities imply `three_eq_diagonal_of_RH`, `meanSquareDiscrepancy_zero_of_RH`, `passageEdgeTail_zero_of_RH`, `edgePartition_and_mean_of_RH` and `edgeSecant_zero_of_RH` at finite cutoffs. In **NewmanTransition**, for `newman_transition_of_RH`, the Fourier identification at zero time, de Bruijn–Newman threshold theorem and Rodgers–Tao lower bound remain **Open** as local analytic providers.
* **NewmanStrictOrder**. `xi_strict_log_slope_RH` and `xi_slice_strict_RH` use RH. `newmanProfile_strict_RH` and `newman_common_kernel_strict_RH` additionally require the exact Fourier normalization and, for the latter, a nonzero kernel measure with integrable profiles. **Open** are the normalization and application-specific stochastic kernel inputs. In **TaperedRectangleRecovery** the local copy bounds, noisy slope estimate and two shrinking-window multiplicity limits count all copies, without assuming simplicity.
* **PrimeAiryBandWidth**. `mem_band` gives the common half-open band. `width_RH`, `finite_widths_RH`, `full_width_RH` and `lastPassAverage_limit_RH` deduce strict passage, a single starting scale for any finite menu, full width and the vanishing last-pass statistic. `normalize_margin`, `relative_tolerance_iff`, `strict_of_relative` and `forward_of_moment_bounds` reduce strict passage to a comparison with relative error below 1/(2j+1). **Open** is `ForwardR`, the forward analytic estimate from the December 16 three-moment paper.
