# Signed FMZ below the critical Sobolev index

All declarations below are in `RiemannResearch.Analysis.GeneralFrequencyFMZ`.
These are unconditional estimates for actual zero ordinates with multiplicity.
Every zero frequency is centered, including those coming from integer relations.
Source for the endpoint question and notation is the supplied note
*Critical Sobolev tests for the signed FMZ ordinate law*, §§4–5.

## Integer bases and the truncation estimate

In `Analysis/FMZFractionalSobolev.lean`, let
\(E_s(a)=\sum_k |a_k|^2(1+\|k\|_\infty)^{d+2s}\) and \(L=\log T\).

* `prime_fractional_limit` gives the signed FMZ limit for fixed positive
  integer bases and \(E_s(a)<\infty\) whenever \(s>5/6\).
* `prime_fractional_unit_ball` gives error at most
  \(C(1+(\log L)^2)L^{1-6q/5}\) simultaneously for all \(E_s(a)\le1\)
  with \(5/6<q<s\) and \(q\le1\). Here the constant can depend on the bases
  and exponents. `prime_fractional_estimate` retains the actual Fourier moment.
* `lowModes_energy`, `lowModes_rate` and `eventually_lowModes_error` split at
  \(1+\|k\|_\infty=L^{6/5}\). Multiplying the critical estimate by the
  head norm loss \(L^{6(1-q)/5}\) gives the same power as the zero-count
  estimate on the complementary tail. `summable_sobolev_moment` uses \(q<s\).

## Real vectors and signed cancellation

In `Analysis/FMZFractionalLocalization.lean`, the vector is arbitrary and fixed.

* `fractional_off_window` and `fractional_localization` allow moving tests
  dominated in modulus by one profile of finite \(E_s\), \(s>5/6\).
* `fractional_FMZ_iff_small_signed_sum` retains exactly the signed residual
  over \(0<|v_k|\le T^{-1/4}\). Its decay is necessary and sufficient for
  each such fixed test. This is an analytic localization, still involving
  the sampled ordinates.
* `fractional_FMZ_of_small_mass` provides a sufficient coefficient-only condition,
  \(X\sum_{0<|v_k|\le e^{-X}}|a_k|\to0\).

## Every test of finite weighted energy

In `Analysis/FMZWeightedWindowCriterion.lean`, `all_weighted_FMZ_iff` allows
nonradial weights \(w_k\ge (1+\|k\|_\infty)^{d+2s}\) for some \(s>5/6\).
Convergence for each fixed test with \(\sum_k w_k|a_k|^2<\infty\)
is equivalent to eventual boundedness of
\(X^2\sum_{0<|v_k|\le e^{-X}} w_k^{-1}\).
`weighted_window_necessary` only needs positive weights and summable reciprocals,
and works for arbitrary real frequency assignments.

The threshold \(s=5/6\) itself and optimality of this threshold are open here.
The unconditional proof uses the existing signed fifth-power saving, with no
extra hypothesis on the horizontal distribution of the zeros.
