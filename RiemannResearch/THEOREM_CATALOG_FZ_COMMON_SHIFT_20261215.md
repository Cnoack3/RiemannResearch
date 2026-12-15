# Metric sharp intervals, moving scales and vertical moments

The declarations below are in `RiemannResearch.Analysis.FZInterval`.
See [proofs, analytic inputs and references](RH/FZCommonShift.md).

## Established in Lean

* `ae_interval_conjecture` proves Ford–Soundararajan–Zaharescu Conjecture 1
  for Lebesgue-almost every fixed real scale, with zero arithmetic profile.
  `ae_sharp_power` gives a common constant for the bounds
  $|Z|\le C T^{-1/32}\log T$ and $|D|\le C T^{-1/32}$.
  The onset can depend on the scale. All later real heights and both endpoints
  are simultaneous. This uses `spectrum_square`, Borel–Cantelli, the finite
  packet estimate and actual zero count increments. It uses no maximal moment
  assumption. It gives no conclusion at a particular prescribed scale.
* `uniform_grid` proves $|E|\le C(1+\log(T+4))(h+T/h+1)$ for
  $T\ge1$, $h>0$, $|\alpha|=1/h$, both signs and all arcs.
  `moving_interval_law` gives the signed limit with moving arithmetic
  profiles if the right side is $o(T)$. This requires a diverging period.
* `moving_probability` proves uniform sharp-arc Haar convergence for all
  real functions $\alpha(T)$ with $T|\alpha(T)|\to\infty$ and
  $\alpha(T)=o(\log T)$. The functions may change sign or oscillate.
  `harmonic_band` retains the quadratic frequency cost uniformly on
  $a\le |u|\le(\log T)/8$ for any $a>0$.
* `interval_iff_two_boxes` is an exact equivalence for any continuously
  differentiable primitive vanishing at 0 and 1. The two box widths are
  $c/\log T$ and $c(\sqrt5-1)/(2\log T)$ for any one fixed $c>0$.
* `square_maximum`, `disk_family`, `common_levels` and `edges_of_three`
  control separate point choices for each lattice index using simultaneous
  square sums on the boundary. Neither a separation hypothesis nor a
  level fixed by a shifted-line sample is required.

## Conditional research reductions

* `fujii_improvement_of_moment` gives $\sup_I |E|=O_\alpha(T)$ and
  $\sup_I |D|=O_\alpha(1/\log T)$ at a prescribed nonzero scale.
  **Open in Lean** is the provider of `VerticalMoment |α| κ P H`.
  This entails the lattice representation, analyticity, a critical-line
  common-shift square mean, polynomial growth and right-face power saving
  for the same family. The parameter inequalities are explicit.
  Sections 3 and 4 of the note give a paper argument from published
  results. No external theorem has been introduced as an axiom.
* For **every prescribed** nonzero scale with the correct primitive,
  both `BoxSmall` estimates in `interval_iff_two_boxes` remain **Open**.
  An upper bound of order $T$ for $E$ alone cannot give these limits.
  The metric theorem does not settle prime resonances.

## Module index

### [FZMetricHeights](Analysis/FZMetricHeights.lean)

`rootHeight`, `root_top`, `root_identity`, `grid_spacing`, `grid_interpolate`, `log_slope`, `ae_sharp_power`, `ae_flat_interval`, `ae_interval_conjecture`

### [FZMetricSpectrum](Analysis/FZMetricSpectrum.lean)

`CountSlope`, `global_slope`, `copies_le_eq`, `copy_bounds`, `slope_count`, `spectrum_cont`, `freqDiff`, `spectrum_integral`, `metric_row`, `spectrum_square`, `gridModes`, `gridPower`, `power_int`, `power_bound`, `ae_modes_on`, `ae_modes`

### [FZMetricPacket](Analysis/FZMetricPacket.lean)

`spectrum`, `pair_le_spectrum`, `packetIntegral`, `packet_pair`, `SmallModes`, `packet_compare`, `packet_integrable`, `packet_local`, `packet_prefix`

### [FZMovingHaar](Analysis/FZMovingHaar.lean)

`harmonic_band`, `sublog_mode`, `sublog_haar`, `probability_of_haar`, `moving_probability`

### [FZMovingInterval](Analysis/FZMovingInterval.lean)

`raw`, `star_steps`, `count_steps`, `raw_increment`, `period_identity`, `smooth_squeeze`, `period_bound`, `whole_periods`, `grid_bound`, `negative_grid`

### [FZSharpInterval](Analysis/FZSharpInterval.lean)

`reflect_step`, `raw_reflect`, `sharp_raw`, `uniform_grid`, `moving_sharp`, `ArithmeticProfile`, `profile_small`, `moving_interval_law`

### [FZTwoWidths](Analysis/FZTwoWidths.lean)

`BoxSmall`, `slide_split`, `smaller_box`, `boxes_sub`, `ramp_of_box`, `uniform_of_two_boxes`, `box_of_uniform`, `IntervalLaw`, `interval_iff_uniform`, `ratio`, `interval_iff_two_boxes`

### [FZDiskFamily](Analysis/FZDiskFamily.lean)

`simultaneous_average`, `simultaneous_disk`, `diskFactor`, `diskFactor_pos`, `disk_family`, `square_maximum`

### [FZCommonShift](Analysis/FZCommonShift.lean)

`growth`, `CommonShift`, `growth_shift`, `circleCost`, `common_levels`, `scaled`, `scaled_re`, `scaled_im`, `Represents`, `product_of_levels`, `SampledMean`, `product_of_sampledMean`, `mass_of_sampledMean`, `log_of_sampledMean`

### [FZStripTransfer](Analysis/FZStripTransfer.lean)

`damp`, `damp_re`, `Edge`, `damp_identity`, `Axis`, `edge_inside`, `rightHalf`, `leftHalf`, `mean_of_edges`, `VerticalSamples`, `sampledMean_of_vertical`, `sharp`, `sharp_count`, `sharp_of_vertical`

### [FZVerticalMoment](Analysis/FZVerticalMoment.lean)

`slab`, `slab_closed`, `slab_bounded`, `slab_edge`, `ThreeBounds`, `damp_top`, `edges_of_three`, `VerticalMoment`, `samples_of_moment`, `fujii_improvement_of_moment`
