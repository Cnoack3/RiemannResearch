# Signed FMZ below the critical Sobolev index

Unless qualified otherwise, the FMZ declarations are in `RiemannResearch.Analysis.GeneralFrequencyFMZ`.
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

## Earlier translated-line method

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

The reflected estimates below supersede the restriction at \(s=3/4\).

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

## The three-quarter endpoint and the stronger reflected bound

Source for the endpoint problem, weight and proposed balance is the
user's 17 December 2026 argument following
[the translated-line commit](https://github.com/Cnoack3/RiemannResearch/commit/b835edbd4df10e6f7b2f4855ad310d7fce3daeec).
The underlying statistic is the centered signed ordinate law, with
analytic multiplicities. No RH, simplicity, or unproved density input is
used. The estimates below use the proved log-loss Ingham tangent bound.

Write \(r_k=1+\|k\|_\infty\), \(L=\log T\), \(\ell=\log L\), and
\[
 w_{e,b}(k)=r_k^{d+e}\log^{2b}(2+r_k),\qquad
 E_{e,b}(a)=\sum_k w_{e,b}(k)|a_k|^2.
\]
The Lean parameter is \(e=2s\). In particular the question uses \(e=3/2\).
The line estimates apply to \(1\le e\le2,\ b\ge0\). Higher regularity
embeds by comparison of weights. All implicit constants are independent
of the Fourier coefficients, the finite subsum, and the height.

For \(v_k=\sum_j k_j\log p_j\) the error measured here is
\[
 \frac1T\sum_{0<\gamma\le T}\sum_{v_k\ne0} a_k e^{i\gamma v_k}
   -\sum_k a_k\,\mathrm{mainMode}(v_k).
\]
The arithmetic main term vanishes at zero. Centering every exact relation
ensures that a repeated base requires no change of normalization.

### Direct estimates

In `Analysis/FMZFractionalDyadic.lean`, consider a nonnegative row \(f\).
Theorems `dyadic_log_head` and `dyadic_log_tail` give the following bounds
for all sufficiently large real \(R\).

* If the mass in every radius \(u\) cube centered at zero is at most
  \(K u^{d+e+g}\) for \(1\le u\le R\), \(g\ge1\), the sum of
  \(f/w_{e,b}\) on \(r_k\le R\) is \(O(K R^g/\log^{2b}R)\).
* If that mass is at most \(K u^d\) for \(u\ge R\), the sum on \(r_k>R\)
  is \(O(K R^{-e}/\log^{2b}R)\).

Indeed, halving the head radius leaves a geometric ratio at most \(1/2\)
before the logarithm. Up to \(\sqrt R\) one can discard the logarithm
since \(\log^{2b}R\le\sqrt R\) eventually. Beyond that point
\(\log(2+r_k)\ge\frac12\log R\). Doubling in the tail gives ratio at
most \(1/2\), and its log factor is monotone. The polynomial cube count
is at most \((3u)^d\). Taking \(f=r^4\) or \(f=1\) gives
`quadratic_fmz_head` and `inverse_fmz_tail`. At \(e=3/2\) the two
powers are \(5/2\) and \(-3/2\). A bound uniform in finite subsums
bounds the infinite nonnegative sum by monotone convergence.

Suppose the quadratic error coefficient is \(E=K\ell^2/L\).
If a translated block of length comparable to \(R\) has squared mass
\(O(L^2)\), its average costs \(O(L^2/R)\). For a cube of radius
\(u\ge R\), sum over all the shifts of each target. Every center is in
the cube of radius \(2u\), and there are at least \(R\) shifts.
This gives \(O(u^d L^2/R)\) for the cube mass. This counting argument is
`translated_cube_sum`. In `Analysis/FMZFejerEndpoint.lean`,
`LineControl.quadratic_split` yields the squared dual bound
\[
 \ll \big(E^2 R^{5/2}+L^2 R^{-5/2}\big)\log^{-2b}R.
\]
For the proposed \(R=(L/\ell)^{4/5}\), `balanced_radius` gives
\(R^{5/2}=(L/\ell)^2\) and both costs are \(O(\ell^2)\) before
the weight. This is the minimizing scale up to constant factors by
the arithmetic-geometric mean inequality. Indeed the product of the
two terms is independent of \(R\). The real cutoff is allowed since only
the shift length is rounded. It lies below the longer line radius used
below for all sufficiently large \(T\). Thus one gets the proposed
\(O(\sqrt{E_{3/2,b}(a)}\,\ell^{1-b})\).
The apparent critical case of this calculation also has a power saving
by retaining the reflected term on the head.

### Why a longer line works

`Analysis/ReflectedFourierBessel.lean` factors the convergent even series
into `reflected_fourier_of_moments`. In `Analysis/FMZFejerReflection.lean`,
write \(P(u)=T^{-1}\sum_\rho e^{iu\gamma}\), \(\delta=\beta-1/2\), and
\[
 D(u)=T^{-1}\sum_\rho e^{iu\gamma}(\cosh(u\delta)-1).
\]
The exact reflected Landau sum divided by \(T\) is \(P(u)+D(u)\).
The centered signed mode is the centered Landau mode minus the
arithmetic main term minus \(D(u)\), including at exact relations.
Set \(a_0=L/(64(1+\ell))\). The fixed-tilt estimate already in the project gives
\(\sum_\rho \exp(L|\delta|/8)\ll TL^3\). For every integer \(n\ge0\),
the mark \((a_0\delta)^n/n!\) is bounded by one on \(a_0|\delta|\le1\).
On the complement its absolute value is at most
\(e^{a_0|\delta|}\le L^{-3}\exp(L|\delta|/8)\).
Hence the discarded part has total variation \(O(T)\), uniformly
in the Taylor order. This is `eventually_taylorMark_split`.

For an additive frequency map \(v\) and a finite set \(A\) write
\[
 S_A=\sum_{j,l\in A}|P(v(j-l))|^2.
\]
Inserting a common mark of modulus at most one and translating the
frequency center cannot increase this energy. After expansion the kernel
on a pair of zeros is \(T^{-2}|\sum_{j\in A}e^{iv(j)(\gamma-\gamma')}|^2\),
which is nonnegative. The discarded part of each Taylor mark contributes
at most a constant per entry. For \(|v(x+j-l)|\le q a_0,\ q\le1/2\),
the triangle inequality in the finite Euclidean space of ordered pairs
and \(\sum_{n\ge1}q^{2n}\le 2q^2\) give `reflected_difference_energy`,
\[
 \sum_{j,l\in A}|D(v(x+j-l))|^2
 \le 8q^4(S_A+C^2|A|^2).
\]
The same \(S_A\) occurs on the right. No radius increase is needed to
bound this term.

Choose any active coordinate \(i\) and take
\(A=[-2h,2h]e_i\), \(H=a_0/(32M)\), with \(M\ge1\) and
\(|v(k)|\le M\|k\|_\infty\). For \(1\le h\le H\),
\(\|x\|_\infty\le3h\), take \(q=h/(4H)\le1/4\).
At \(x=0\) the nonzero differences are separated from zero and
the real Landau band bounds their normalized Landau sums by a constant.
The diagonal costs \(O(|A|L^2)\). Thus
\[
 S_A\le O(|A|L^2+|A|^2)+16q^4 S_A,\qquad 16q^4\le1/16.
\]
Absorb and count at least \(2h+1\) representations per inner shift.
This gives `fejer_line_control` and `eventually_line_control`,
\[
 \sum_{|j|\le h}|P(v(x+je_i))|^2\ll L^2,\qquad
 \sum_{|j|\le h}|D(v(x+je_i))|^2\ll L^2(h/H)^4.
\]
The first bound holds at **every** center by positivity. The second uses
\(\|x\|_\infty\le3h\). These estimates respect multiplicities and
do not require the full map \(v\) to be injective.


### Weighted law, moving tests and localization

For a cube of radius \(u\le H\) use \(h=\lfloor u\rfloor\). Its shifted
centers have norm at most \(u+h\le3h\). The squared correction mass
is then \(O(u^{d+3} L^2/H^4)\). For \(u\ge H\) use
\(h=\lfloor H\rfloor\) and the first bound. The squared signed-mode
mass there is \(O(u^dL^2/H)\) since the main term is bounded.
The head and tail dyadic estimates now give `LineControl.weighted`
and `eventually_reflected_cost`. Both contributions are
\[
 O\left(\frac{L^2}{H^{e+1}\log^{2b}H}\right).
\]
For fixed positive integer bases \(p_i\), take \(M=1+\sum_i\log p_i\).
The rational contour bounds the remaining centered Landau error by
\(G/L\) on the whole head. The inverse weight is summable.
Cauchy–Schwarz and `signedError_eq_tsum` give `prime_fejer_estimate`,
\[
 \left|\mathrm{signedError}_T(a)\right|\ll
 \sqrt{E_{e,b}(a)}\left[L^{-1}
 +L^{(1-e)/2}\ell^{(1+e)/2-b}\right].
\]
The case of all bases equal to one is identically zero, also for the
empty list. The general result allows composite and repeated bases.

* `fejerRate_eq`, `fejerRate_zero` and `prime_fejer_unit_ball` give
  uniform convergence when \(e>1\) or \(b>1\) in the stated range.
  `prime_three_quarters_ball` works simultaneously for all \(b\ge0\).
  For each fixed \(b\) at \(s=3/4\) the rate is
  \(O(L^{-1}+L^{-1/4}\ell^{5/4-b})\).
* At \(e=b=1\), `fejerRate_bounded` still gives boundedness.
  `fmz_moving_of_bounded_cost` clips the mode norm at a fixed positive
  \(U\). The clipped sum tends to zero by summable domination.
  The energy of the dominating coefficient profile on modes above \(U\)
  tends to zero by pointwise convergence and dominated convergence.
  The bounded dual estimate controls the remaining sum.
  `prime_fejer_moving` and `prime_fejer_limit` therefore include
  this lower boundary. No phase or support limit is required for the
  moving error. The comparison main term moves with the coefficients.

### Real logarithmic exponents

For each \(e>1\), choose \(1<q<e\), \(q\le2\).
For any real \(b_0\), one has \(w_{q,0}\le C w_{e,b}\) simultaneously
for \(b\ge b_0\), since
\(\log^{\max(0,-2b_0)}(2+r)=O(r^{e-q})\).
`fmz_log_embedding` and `prime_fejer_log_floor_ball` give uniform
convergence even over this larger family. By the same comparison the
fixed and uniform criteria below apply after rescaling a weight by a
constant, which preserves each mass condition.

An additional rate calculation on paper retains the exact polynomial
power at \(e=3/2\) even for a fixed \(b<0\). Split a unit-ball vector
at \(r=H\). The head has \(E_{2,0}\ll H^{1/2}\log^{-2b}(2+H)\).
The tail has \(E_{1,0}\ll H^{-1/2}\log^{-2b}(2+H)\), since the function
\(r^{-1/2}\log^{-2b}(2+r)\) decreases eventually by differentiation.
Apply `prime_fejer_estimate` separately with \((2,0)\) and \((1,0)\).
The two reflected costs are each \(O(L H^{-5/4}\log^{-b}(2+H))\).
The other costs are \(O(H^{1/4}\log^{-b}(2+H)/L)\), which fits the
same bound since \(H\le L\). This gives the same rate
\(O(L^{-1/4}\ell^{5/4-b})\) for every fixed real \(b\).

### Localization and exact weight criteria

In `Analysis/FMZFejerLocalization.lean`, for a fixed real vector \(\alpha\)
set \(v_k=2\pi\alpha\cdot k\) and
\[
 m_w(X)=X^2\sum_{0<|v_k|\le e^{-X}}w(k)^{-1}.
\]
Exact zero frequencies are centered and the outer boundary is included.

* `fejer_off_window`, `fejer_localization` and
  `fejer_FMZ_iff_small_signed_sum` retain the signed error on just
  \(0<|v_k|\le T^{-1/4}\), including the case \(e=b=1\).
  The complement tends to zero for every family dominated by one
  finite-energy profile. The signed window itself may cancel.
* `fejer_all_weighted_iff` covers arbitrary \(w\ge w_{e,b}\) pointwise
  for \(e>1\) or \(b\ge1\). Convergence for every fixed test of
  finite \(w\)-energy is equivalent to eventual boundedness of \(m_w\).
  Necessity uses the existing uniform boundedness argument. Sufficiency
  uses Cauchy–Schwarz and the vanishing energy of the shrinking window.
* `fejer_weighted_row_iff` and `fejer_uniform_weighted_iff` use \(e>1\)
  or \(b>1\). Uniform convergence over the weighted unit ball is
  equivalent to \(m_w(X)\to0\). The upper bound uses the punctured window
  at \(X=L/4\) and the lower bound uses reciprocal height \(T=\exp X\).

For arbitrary positive integer bases the bare \(s=1/2\) case and
operator-norm convergence at \(s=1/2,b=1\) remain open in this argument.
There is no optimality claim.

### Independent logarithms, including distinct primes

In `Analysis/FMZFejerCube.lean`, assume \(d\ge2\) and
\(\prod p_i^{k_i}=1\Rightarrow k=0\). Use
\(A=[-2h,2h]^d\cap\mathbb Z^d\). The integer-base Landau band applies
on all differences for \(1\le h\le H\), and only the diagonal has
zero frequency. The diagonal and off-diagonal costs after dividing by
the number of representations of each inner shift are \(O(L^2+h^d)\).
Since \(2\le d\) and \(1\le h\le H\le L\), this is \(O(L^2h^{d-2})\).
The reflected correction on the centered cube costs an additional
factor \(O((h/H)^4)\). The centered Landau error there has squared mass
\(O(h^d/L^2)\), which also fits the bound. Writing \(F(k)\) for the
squared signed mode, `eventually_cube_control` proves
\[
 \sum_{\|k\|\le h}F(k)\ll L^2 h^{d+2}/H^4,\qquad
 \sup_x\sum_{\|k\|\le h}F(x+k)\ll L^2 h^{d-2}.
\]
Choose \(0<\eta\le1\) with \(\eta<2s\). Apply the dyadic power head
with growth exponent \(2-\eta\) and use the translated block tail
with \(q=\eta/2\) at \(h=\lfloor H/3\rfloor\). By `CubeControl.dual`
the total squared dual cost is \(O(L^2/H^{2+\eta})\). Therefore
`independent_fejer_rate` and `independent_fejer_unit_ball` give
\[
 \sup_{E_s(a)\le1}|\mathrm{signedError}_T(a)|
 \ll_{p,s,\eta} L^{-\eta/2}\ell^{1+\eta/2},\qquad s>0.
\]
Here \(E_s\) is the original unweighted energy. In particular
`distinct_prime_fejer_limit` applies to any list of at least
two distinct primes. Neither this proof nor the statement covers
\(s=0\). The line result remains available in dimension one and in
the presence of relations.
