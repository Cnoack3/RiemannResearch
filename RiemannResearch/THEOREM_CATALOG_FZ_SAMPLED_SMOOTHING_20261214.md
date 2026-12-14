# Ford–Zaharescu smoothing and sampled zeta products

[Proof and normalization](RH/FZSampledSmoothing.md) · [Earlier weighted count](RH/FZLocalMass.md)

All 98 theorems are in `RiemannResearch.Analysis.FZInterval`. Write $L=\log T$.

## Main declarations in order of importance

| Declaration | Scope | Conclusion |
|---|---|---|
| [shifted_band_unconditional](Analysis/FZShiftedDistribution.lean) | Unconditional | For the Mellin product at $1/2+\lceil\log\log S\rceil/\log S$ on each block, the local square levels satisfy $\sum_j B_j^2\ll_\alpha T$ and $\#\{n\le\log B_j<n+1\}\ll_\alpha T e^{-2n}$ for every integer $n\ge0$ uniformly in the phase and depth. |
| [smoothMajorant_unconditional](Analysis/FZActualSmoothing.lean) | Unconditional | The original complex smoothing estimate holds at each fixed $\alpha,c>0$, including both endpoint errors. |
| [shifted_high_tubes](Analysis/FZThinWindow.lean), [localMass_iff_thin_core](Analysis/FZThinWindow.lean) | Unconditional | With $0\le c<1$, set $V=\log L/(1-c)$. In the smaller slope-one core $Ld\le V$, all shifted levels above $V/2+g$ together cost $O_\alpha(Te^{-2g})$ for $g\ge0$. |
| [localMass_of_shifted_comparison](Analysis/FZShiftedTransfer.lean) | Conditional | For $c\kappa<2$ the complex comparison may omit $O(Te^{-V})$ nodes. This allowance can cover all shifted levels at or above $V/2$. |
| [sample_tail_unconditional](Analysis/FZSampleDistribution.lean), [sample_band_unconditional](Analysis/FZSampleDistribution.lean) | Unconditional | The true flat mollified zeta product has local $4/3$ averages with $\#\{\log A_j\ge u\}\ll TL^3 e^{-4u/3}$ for $u\ge1$. The log-free $Te^{-bn}$ bin bound follows if $(4/3-b)n\ge 3\log L$. |
| [high_energy_tubes](Analysis/FZSampleWindow.lean) | Unconditional | In the Ingham core at $0\le c\le1/3$, the weighted mass above $U_c+g$ is $O(Te^{-4g/3})$ for $g\ge0$, where $U_c=\max(1,(3+9c/4)\log L)$. |
| [arc_eq_lattice](Analysis/FZExactWindow.lean), [localMass_iff_low_energy](Analysis/FZExactWindow.lean) | Exact identity and equivalence | The closed core arc and the lattice sum agree at large heights. For $0\le c\le1/3$, existence of a LocalMass constant is equivalent to the remaining low-energy bound. |
| [log_of_localMass and ac_of_localMass](Analysis/FZActualSmoothing.lean) | Conditional | At positive tilt, LocalMass implies logarithmic discrepancy. The signed limit for periodic absolutely continuous tests also uses the matching profile. |
| [localMass_of_transition and log_of_transition](Analysis/FZSampleCriterion.lean) | Conditional | Only low samples need the two complex product estimates. Among these, only positive bins below $U_c$ need a distribution estimate with $b>c\kappa$. |

The analytic comparison for the shifted levels, the weak bound for **all** positive bins on the critical line without the $L^3$ factor, the complex bounds in `FlatTest`, and `LowEnergyCount` are open. The averages are distinct from pointwise complex suprema. The new theorems do not establish the unconditional prescribed-scale discrepancy bound, Conjecture A or RH.

## Theorems by module

- [FZTiltedKernel](Analysis/FZTiltedKernel.lean) — `mode_zero`, `mode_add`, `mode_rev`, `mode_shift`, `mode_cont`, `mode_int`, `packet_cont`, `kernel_cont`, `kernel_block`, `block_zero`, `kernel_mass`, `mode_norm`, `mode_conj`, `packet_parseval`.
- [FZKernelLocalization](Analysis/FZKernelLocalization.lean) — `angle_lower`, `wave_angle`, `tilted_gap`, `mode_nat_pow`, `packet_simple`, `packet_edge`, `packet_localized`, `packet_flip`, `kernel_pointwise`, `packet_energy_le`.
- [FZSmoothedStep](Analysis/FZSmoothedStep.lean) — `offset_abs`, `crossing`, `full_smoothed`, `smooth_residual`, `opposite_arc`, `smoothed_error`.
- [FZLandauDecay](Analysis/FZLandauDecay.lean) — `landau_conj`, `nearest_decay`, `landau_error_linear`, `landau_exp_band`.
- [FZKernelSum](Analysis/FZKernelSum.lean) — `row_sum`, `block_finset`, `kernel_center`, `centered_decay`, `mode_tail_summable`, `kernel_sum_bound`, `actual_smooth_identity`.
- [FZActualSmoothing](Analysis/FZActualSmoothing.lean) — `smoothing_band`, `smoothMajorant_unconditional`, `log_of_localMass`, `ac_of_localMass`, `log_of_weak_product`.
- [FZFlatMollifier](Analysis/FZFlatMollifier.lean) — `taper_nonneg`, `taper_tail`, `taper_sum`, `flat_analytic`, `productPower_cont`, `product_error_average`, `power_average`, `flat_four_thirds`.
- [FZSampleEnergy](Analysis/FZSampleEnergy.lean) — `sampleWeight_node`, `sampleWeight_cont`, `sampleEnergy_nonneg`, `sampleWeight_sum`, `sampleEnergy_identity`, `sampleEnergy_sum`.
- [FZSampleDistribution](Analysis/FZSampleDistribution.lean) — `sampleLevel_ge_one`, `sampleLevel_identity`, `sampleLevel_tail`, `sample_tail_unconditional`, `sample_band_unconditional`.
- [FZSampleWindow](Analysis/FZSampleWindow.lean) — `core_mark_le`, `coreTube_uniform`, `high_energy_tubes`, `low_energy_suffices`.
- [FZSampleCriterion](Analysis/FZSampleCriterion.lean) — `nodes_card`, `low_bins`, `productControl_of_flat`, `low_of_transition`, `localMass_of_transition`, `log_of_transition`.
- [FZExactWindow](Analysis/FZExactWindow.lean) — `node_inverse`, `arc_eq_lattice`, `localMass_iff_low_energy`.
- [FZShiftedEnergy](Analysis/FZShiftedEnergy.lean) — `shifted_square_cont`, `shiftEnergy_nonneg`, `shiftEnergy_identity`, `shiftEnergy_bound`, `shiftEnergy_log_sum`.
- [FZShiftedDistribution](Analysis/FZShiftedDistribution.lean) — `block_sum`, `stack_nonneg`, `shiftedLevel_ge_one`, `shiftedLevel_identity`, `shiftedStack_sum`, `shiftedLevel_sum`, `shifted_band_unconditional`.
- [FZThinWindow](Analysis/FZThinWindow.lean) — `thinRadius_tendsto`, `localMass_iff_thin_core`, `thinTube_uniform`, `shifted_high_tubes`.
- [FZShiftedTransfer](Analysis/FZShiftedTransfer.lean) — `full_block_range`, `shifted_exception_count`, `localMass_of_shifted_comparison`, `log_of_shifted_comparison`.
