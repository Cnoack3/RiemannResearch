# Signed FMZ below the critical Sobolev index

All declarations below are in `RiemannResearch.Analysis.GeneralFrequencyFMZ`.
These are unconditional estimates for actual zero ordinates with multiplicity.
Every zero frequency is centered, including those coming from integer relations.
Source for the endpoint question and notation is the supplied note
*Critical Sobolev tests for the signed FMZ ordinate law*, §§4–5.

## Earlier truncation estimate for integer bases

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
  dominated in modulus by one profile of finite \(E_s\), \(s>3/4\).
* `fractional_FMZ_iff_small_signed_sum` retains exactly the signed residual
  over \(0<|v_k|\le T^{-1/4}\). Its decay is necessary and sufficient for
  each such fixed test. This is an analytic localization, still involving
  the sampled ordinates.
* `fractional_FMZ_of_small_mass` provides a sufficient coefficient-only condition,
  \(X\sum_{0<|v_k|\le e^{-X}}|a_k|\to0\).

## Every test of finite weighted energy

In `Analysis/FMZWeightedWindowCriterion.lean`, `all_weighted_FMZ_iff` allows
nonradial weights \(w_k\ge (1+\|k\|_\infty)^{d+2s}\) for some \(s>3/4\).
Convergence for each fixed test with \(\sum_k w_k|a_k|^2<\infty\)
is equivalent to eventual boundedness of
\(X^2\sum_{0<|v_k|\le e^{-X}} w_k^{-1}\).
`weighted_window_necessary` only needs positive weights and summable reciprocals,
and works for arbitrary real frequency assignments.

## Translated lines and the unweighted endpoint

In `Analysis/FMZFractionalAmplification.lean`, take \(3/4<q<s\) with
\(q\le 1\), and write \(r_k=1+\|k\|_\infty\), \(D=d+2s\).
The cost of summability is the finite constant \(M=\sum_k r_k^{2q-D}\).

* `fractional_block_tail` averages the squared row before applying
  Cauchy–Schwarz. For a nonnegative row \(f\), suppose every translate
  of a nonempty block in the radius-\(h\) cube has average at most \(B\).
  For any finite subset of \(\|k\|_\infty>2h\) the sum of \(f(k)/r_k^D\)
  is at most \(2^D B M/h^{2q}\). Indeed, after a shift by \(j\) in the
  block, \(r_{k-j}\le 2r_k\) and \(r_{k-j}>h\). Sum over shifts and use
  the bound at every translated center.
* `fractional_axis_envelope` and `fractional_axis_fifth` apply this to
  \(f(k)=|\mathrm{signedMode}(T,v_k)|^2\). A line on one active axis
  gives \(B=42(Vh)^2\), with \(h=\lfloor(L^{1/5})^4\rfloor+1\) and
  \(V=O((1+\log^2 L)L^{-1/5})\). On the head the quadratic remainder
  obeys \(E r_k^2\le 9Vh^{1-q} r_k^q\) since \(Eh\le V\).
  Thus the two costs have the same scale \(Vh^{1-q}\sqrt{M E_s(a)}\).
* `prime_amplified_estimate`, `amplifiedRate_zero` and `prime_amplified_limit`
  give a uniform error
  \(O_{p,s,q}(\sqrt{E_s(a)}(1+\log^2 L)L^{-(4q-3)/5})\)
  and convergence for each test. No new estimate on zeros is required.
* `endpointWeight`, `endpoint_embedding`, `prime_log_endpoint_estimate`,
  `prime_log_endpoint_unit_ball` and `prime_log_endpoint_limit` use
  \(r_k^{d+5/3}\log^{2b}(2+r_k)\) exactly. One bound works for all
  \(b\ge 0\), including \(0\) and \(5/3\). Taking \(q=19/24\) gives
  exponent \(1/30\). The general estimate gives every exponent in
  \((0,1/15)\) at this order.
* `eventually_amplified_real_FMZ` keeps the clipped signed term and
  the punctured mass. At a fixed real vector the clipped contribution
  vanishes for moving tests dominated by a single profile. Exact
  relations stay centered. For all weighted tests the criterion above
  uses the actual reciprocal weight, including any anisotropy.

The endpoint \(s=3/4\) and optimality are open in this argument.

## Independent cutoff check (paper argument)

For the proposed logarithmic energy \(\mathcal E_b\), fix \(b\ge0\).
Let \(\ell=\log L\) and \(R=L^{6/5}/(1+\ell^2)\). Eventually \(R\ge L\)
and \(\log(2+R)\asymp\ell\). The critical head norm is at most
\(\sqrt{\mathcal E_b}\sup_{1\le r\le R}r^{1/6}/\log^b(2+r)\).
The ratio increases once \(\log(2+r)>6b\) by differentiation, and its
value at \(R\) tends to infinity. Hence the head error is
\(O_b(\sqrt{\mathcal E_b}(1+\ell^2)^{5/6}\ell^{-b})\).
On the \(j\)-th dyadic annulus \(2^jR<r\le 2^{j+1}R\), the number of
points is \(O_d((2^jR)^d)\). Summing inverse weights gives
\(O_d(R^{-5/3}\ell^{-2b})\) on the full tail. Cauchy–Schwarz and the
total-count bound give \(O_{p,d}(\sqrt{\mathcal E_b} L R^{-5/6}\ell^{-b})\),
the same scale. At \(b=5/3\) approximate by a finite truncation in
energy norm, use uniform boundedness on the remainder, then take the
height limit on the finite sum. The translated-line proof above also
gives uniform convergence there and removes the weight correction.
