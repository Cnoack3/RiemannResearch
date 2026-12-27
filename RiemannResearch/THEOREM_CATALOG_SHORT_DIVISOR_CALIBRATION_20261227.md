# Short divisor calibration

Mixed TP-01, paper-441. The namespace `RiemannResearch.Analysis.ShortDivisorCalibration`
contains `cutoff_identity`, `sharp_split` and `shifted_weighted_split`.
They split the von Mangoldt weight into complementary signed divisor sums,
including the short endpoint and finite weighted rows at shift two.

## GRH calibration and the one-pair threshold

See [the paper proof](Analysis/ShortDivisorGRH.md) for the full argument.
In [ShortDivisorGRH](Analysis/ShortDivisorGRH.lean), `remove_powers`,
`theta_of_GRH`, `err_step`, `abel`, `weight_mono`, `abel_bound`,
`small_exchange` and `calibration_of_GRH` give the finite discrete
progression estimate from Dirichlet GRH. `model_exact`, `model_bound`,
`finite_error` and `sufficient` give a finite sufficient test with
the two actual coefficient moments. `balance`, `powers_bound`, `hit_iff`
and `cofinal` give the correction and exact TP-06 criterion for any cutoff.

In [ShortDivisorConvolution](Analysis/ShortDivisorConvolution.lean),
`cancel`, `factor`, `hyperbola`, `zeroth_convolution` and `weighted_bound`
transfer a Mertens estimate to the signed coefficients. `centered_step`,
`log_step`, `centered_tail`, `centered_bound` and `main_bound` give the
logarithmic error via an exact discrete recurrence.

**Conditional research reduction.** `short_estimate` combines the
two estimates. The following obligations are open in this formalization.

- Open — derive the Mertens power bound used here from RH.
- Open — bound the weighted absolute sum of the correction coefficients.
- Open — identify the centered limit as twice the twin-prime constant.

The note supplies these three analytic arguments on paper. The cofinal
strict arithmetic lower bound remains open even on paper. No
Hardy–Littlewood asymptotic is assumed or claimed.
