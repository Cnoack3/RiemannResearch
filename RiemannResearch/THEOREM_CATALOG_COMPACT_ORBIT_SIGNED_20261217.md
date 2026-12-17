# Compact Orbit · Signed tests and variation


## Montgomery M40

[MontgomeryMiddlePeaks](Analysis/MontgomeryMiddlePeaks.lean) uses
`cubicReading_exact` and `cubicReading_envelope` to localize the single-middle
test to dyadic peaks. `PeakTest.rise` and `PeakTest.bound` use finite dyadic
chains at fixed rational widths. `peak_iff_single` has no analytic hypothesis.
`pcc_counts_of_peaks` requires both `PeakTest` and
`FujiiArgumentIncrementUpper`. Neither is proved by the reduction.

## Ford–Zaharescu bias

[FordZaharescuBiasVariation](Analysis/FordZaharescuBiasVariation.lean) proves
`diffuse_variation` for a finite point sample and a signed density.
`corrected_mass` and `corrected_variation` compute the norm.
`variation_excess` and `variation_at_floor` identify the exact finite tail
and when the uncorrected value persists. `integrable_variation_limit`
gives absolute o(1) error for a measurable integrable mean-zero bias.

[FZResonantSquare](Analysis/FZResonantSquare.lean) gives
`bias_square_term` and `bias_square_series` for the resonant logarithm.
The latter identifies the square integral with the dilogarithm series
without taking the square root. These Fourier results do not assume RH.

[FZResonantAbsolute](Analysis/FZResonantAbsolute.lean) proves
`bias_first_half`, `bias_stride_integral` and `bias_absolute_series`. Only odd
frequencies contribute to the first absolute moment.
