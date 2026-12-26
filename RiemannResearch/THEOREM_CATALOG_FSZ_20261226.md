# Ford, Soundararajan and Zaharescu on the distribution of ordinates

This entry follows [arXiv:0805.2745v3](https://arxiv.org/pdf/0805.2745v3), January 2009.
It records the scope of the Lean statements. “Open” describes what this
development has yet to prove. The general Selberg-class discussion needs
care even if one grants RH for the Riemann zeta function.

## Established results

The zeta statements use the actual ordinates, counted with analytic multiplicity.
In the namespace `RiemannResearch.Analysis.FZInterval`, write
\(M_T(y)=(\#\{0<\gamma\le T:\{\alpha\gamma\}<y\}-yN(T))/T\).
Then `sharp α T x y` is \(M_T(y)-M_T(x)\). Interchanging endpoints changes
the sign. Taking an absolute value therefore includes complementary arcs.
The full discrepancy `arcD` uses every pair of endpoints, while `starD`
fixes the left endpoint at zero.

* [Full arcs](Analysis/FSZFullArc.lean). `profile_exists` gives the dichotomy
  in (1.3). `full_arc_lower` proves Theorem 1(i) by comparing two nonnegative
  continuous tests, with no RH premise. It allows any continuous periodic
  primitive with the prescribed nonconstant coefficients. For a prime
  resonance \(\alpha=a\log p/(2\pi q)\) in lowest terms,
  `prime_arc_lower` gives the lower limit
  \(\liminf (\log T)D_\alpha(T)\ge
  2\log p\,\arcsin(p^{-a/2})/(\pi q)\).
  `prime_arc_limit` and `flat_arc_limit` give Conjecture 2 from Conjecture 1.
  Off resonance, nonnegativity suffices for the lower bound.
* [Profile](Analysis/FSZProfile.lean). `FSZInterval.greatest_arc` evaluates
  the maximum in the unscaled conjecture as
  \(\log p\,\arcsin(p^{-a/2})/(\pi^2 q)\).
  The interval centered at zero of radius \(\arccos(p^{-a/2})/(2\pi q)\)
  attains it. `discrepancy_error` transfers any uniform additive error
  without increasing it.
* [Metric bounds](Analysis/FSZMetric.lean). The existing
  [FZMetricHeights](Analysis/FZMetricHeights.lean) proves the interval law
  for almost every fixed scale. `ae_arc_power` in the full-arc file gives
  \(D_\alpha(T)\ll T^{-1/32}\) there. `ae_lattice_power` gives
  \(T^{-1}|\sum_{0<\gamma\le T}e^{2\pi i k\alpha\gamma}|
  \ll T^{-1/64}\log T\) simultaneously for \(0<|k|\le T^{1/64}\).
  This covers every fixed power range in Conjecture 3 on that lattice.
  No prescribed prime resonance can be inferred from an almost-everywhere statement.
* [Fourth moments](Analysis/FSZPackets.lean) and
  [recovery](Analysis/FSZLocal.lean). The integral of the fourth power of
  the length-n Dirichlet packet is exactly \((2n^3+n)/3\).
  `fourth_upper` controls the signed integral by \(n^3\) times the
  absolute mass of the Fourier coefficients up to frequency \(2n\).
  The one-sided slope bound in `quartic_absorb` absorbs the tail when
  \(nd\ge3\), so no separate discrepancy bound is needed in recovery.
* [Short intervals](Analysis/FSZShort.lean). `FSZShort.four_iff_mesh`
  gives a finite set of widths at each basepoint and tolerance, ending
  at a clipped width. Monotonicity costs one mesh spacing. `block_mesh`
  grids both endpoints and costs two spacings. `uniform_short` gives the
  error of Conjecture 4 unconditionally for every width function
  \(H=o(\sqrt x/(\log x\log\log x))\). The proof bounds each prime
  power directly.
* [Pair identities](Analysis/FSZPair.lean). `FSZPair.F_second` proves
  \(F''(u)=4(F(u)-|\sum e^{iu\gamma}|^2)\), with \(u=\log x\).
  `curvature_iff` turns this into an equivalence on any filter where
  \(F/T^2\to0\). `two_forms` and `change_scale` are finite comparisons for
  arbitrary labels, amplitudes and phases. `exp_mul_F_monotone` follows
  from positivity of the complex Cauchy matrix by a finite elimination.

## A weaker hypothesis for Theorem 2

Set \(L=\log T\), \(u_k=2\pi k\alpha\) and \(S_T(u)=\sum_{0<\gamma\le T}e^{iu\gamma}\).
Fix just one \(\alpha>0\). The hypothesis of
[mean_theorem_two](Analysis/FSZTheoremTwo.lean) is RH together with

\[
  \sum_{\substack{|k|\le 2n\\ |u_k|\ge 2L-5\log L}}
     |S_T(u_k)|=o(TL)
  \qquad (0\le n\le BL,\ \text{every fixed }B>0).
\]

The summands are nonnegative, so testing the largest allowed integer \(n\)
suffices. This permits individual modes of size comparable to \(T\).
It gives the uniform interval law and the exact full discrepancy limit at
that scale. In particular, for a prime resonance it would suffice to
establish this mean estimate on the indicated powers of the single prime,
including fractional powers when \(q>1\).

1. [Modes](Analysis/FSZModes.lean) defines the continuum estimate
   `ConjectureThree`, its single-lattice version `UpperBand` and the displayed
   `MeanBand`. The implications are `ConjectureThree.upper` and `UpperBand.mean`.
   The negative frequencies correspond to complex conjugates.
2. In `small_primitive_mean` the low frequencies up to \(L/4\) use
   dominated convergence and exponential decay. The intermediate
   frequencies use `transition` under RH. On the upper band, taking the
   primitive gains a factor \(O_\alpha(1/L)\), which pays for the sum
   over frequencies. This is the reason the mean suffices.
3. The fourth moment and the one-sided slope estimate recover sharp
   intervals. `profile_exists` supplies the arithmetic profile required by
   `mean_theorem_two`. The original implication is `theorem_two`.
4. [Integration](Analysis/FSZIntegrals.lean) proves `prime_integral` and
   `prime_derivative`, so the interval term really is the integral of
   (1.3). `resonant_ac` gives the zeta resonance case of (3.2) for
   absolutely continuous periodic tests under RH alone. `signed_arc_tests`
   extends any interval law to finite signed superpositions with a common
   error times the sum of absolute weights. The number of arcs can grow
   with height.

## Which assertions need correction?

### Conjecture 9 and the main term in Theorem 8

In the printed formula on p. 17, subtracting \(d_F x\) uses the degree
of \(F\). The residue of \(-F'/F\) at one is the pole order \(m_F\).
The two agree for zeta. They differ already for the nonprincipal
character modulo four, for which \(d_F=1\) and \(m_F=0\).

[FSZDegree](Analysis/FSZDegree.lean) proves
`FSZSelberg.primitive_mod_four_counterexample` with Mathlib's primitive
character and the uniform real-variable quantifiers. More strongly,
`quartic_shortfall` gives arbitrarily large \(k\), \(x=k^4\), and a width
\(0<y\le (k+1)^4-k^4\), \(y^8\le x^7\), for which

\[
 \sum_{x<n\le x+y}\chi_4(n)\Lambda(n)-y < -x^{3/4}.
\]

If all sufficiently large quartic blocks satisfied the opposite one-sided
bound on every prefix, their cumulative sums would grow at least linearly.
Abel summation would force divergence at one. The two reduced residue
classes have equal singular terms, contradicting that divergence.
`no_converse_estimate` also rules out the proposed error scale
\(\sqrt{x}\log x\) with this centering. This rules out the estimate itself.
It does not establish the hypotheses of the converse in Theorem 8.
The corrected short-interval problem subtracts \(m_F y\) from the
weighted increment. Its long-width range remains unresolved here.
The Lean statement verifies the arithmetic specialization and primitivity
of the character. The identification with the degree-one Dirichlet
L-function uses the usual Euler product outside this development.

### Conjecture 11 and normalization

[FSZSmallFrequency](Analysis/FSZSmallFrequency.lean) groups ordinates
into bins of length two. [FSZZetaPair](Analysis/FSZZetaPair.lean) applies
this and monotonicity of \(e^{2u}F(e^u,T)\) to the actual zeta zeros.
For \(x\ge1\), `FSZSelberg.D_lower` gives

\[
 D_\zeta(x,T)\ge \frac{N(T)}{(T+2)x^2}.
\]

The Riemann–von Mangoldt lower bound gives divergence at every fixed
\(x\ge1\), unconditionally. `growing_divergence` makes this uniform
for \(1\le x\le X(T)\) whenever \(\log T/X(T)^2\to\infty\).
This contradicts the global bound on p. 18. It leaves the moving-power
regime in Conjecture 10 untouched. The second difference of three
bounded values has size at most four times their common bound by
`bounded_second_diff`. The printed \(o(T/\log T)\) condition would
therefore be automatic under the first clause.

A usable replacement in [FSZPair](Analysis/FSZPair.lean) is
`fixed_band_transfer`. For \(v_i=\gamma_i/2\), \(L=\log T\), and
\(\beta=bL\), it requires \(P\le CTL\) and
\(\beta^2(P-P_{\rm smooth})\le CTL\) for every fixed \(b\ge1\) with a
common \(C\). Here \(P\) uses the Cauchy weight and the smoothing inserts
a second Cauchy weight at scale \(\beta\). The conditions apply to
both amplitudes \(a_i\) and \(2v_i a_i/T\). They imply squared exponential
sum \(o(T^2)\). This gives a sufficient criterion, with its own explicit
hypotheses, for the step needed in Theorems 4 and 9.

### Conjecture 10 and prime coefficients

Use \(a(n)=|\Lambda_F(n)|\), \(X=T^{\theta d}\) and assume
\(a(n)\le d\Lambda(n)\). In particular this holds for a unitary degree \(d\)
Euler product. The diagonal in the Murty–Perelli formula is

\[
  \frac{1}{dX\log T}
  \left(\sum_{n\le X}a(n)^2\frac{n}{X}+
        \sum_{n>X}a(n)^2\left(\frac{X}{n}\right)^3\right).
\]

* [FSZDiagonal](Analysis/FSZDiagonal.lean) proves
  `slope_forces_divergence`. If the form factor differs from this diagonal
  by \(o(1)\) and tends to \(\theta>0\) at a single prescribed exponent,
  then \(\sum_p |a_F(p)|^2/p\) diverges. Here \(a_F(p)\) is the ordinary
  Dirichlet coefficient, so \(a(p)=|a_F(p)|\log p\).
  The proof samples \(X=\exp(k+1)\), sums with logarithmic weights and
  controls higher prime powers. The stronger input
  \(\sum_n a(n)^2/n<\infty\) makes the diagonal tend to zero for every
  positive choice of \(X(T)\) by `mpMain_zero`.
* [FSZSigns](Analysis/FSZSigns.lean) proves `allPair_error` and
  `allPair_limit`. For real coefficients, write \(R=\sum_{\gamma>0}
  (1+\gamma)^{-1}\) up to height \(T\), and let \(z\) be the central
  multiplicity. The two-sided pair sum differs from twice the positive
  sum by at most \(8(R+z)^2\), uniformly in the frequency. For a weight
  \(w\) the exact auxiliary estimates are \(2wN_F(T)\to1\) and
  \(|w|(R+z)^2\to0\). `positive_slope_obstruction` combines these
  statements into a single implication for the normalization of the PDF.

**Application using external inputs.** Take \(w=\pi/(dT\log T)\).
The standard Selberg-class count gives the first estimate and by partial
summation \(R=O(1+\log^2 T)\), giving the second. For fixed
\(0<\theta<1/d\), [Perelli, survey II, Proposition 7.1, pp. 110–111](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/04.pdf)
gives the diagonal approximation under the relevant critical-line
hypothesis. Its additional \(T^{-2\theta d}\log T\) term vanishes.
[Gu and Iskander, version 5, Theorem 11.1](https://hexagonmath.org/pdf/2612.02573v5)
report primitive real examples in every integer degree \(d\ge5\) with
unitary Euler parameters, critical-line zeros and finite prime mass.
Taking those inputs together contradicts the universal slope in Conjecture
10 for each such fixed exponent. The external construction, analytic
formula and the Selberg-class count have not been verified in this Lean
development. There is no such counterexample here for zeta.

## Coverage of the original statements

| Paper item | Scope of this development |
|---|---|
| Theorem 1 | Part (i) and the exact prime constant. The sharp \(\alpha/2\) error in part (ii) remains. |
| Theorem 2 | Proved for the zeta ordinates, including the weaker mean hypothesis above. |
| Theorem 3 | The finite mesh and short-width estimates address its prime side. The two implications still require explicit-formula estimates. |
| Lemma 1 and Theorem 4 | Finite pair identities and a weighted sufficient condition. The original single unweighted hypothesis has yet to be connected to that condition. |
| Lemma 2, Theorem 5 and Corollary 1 | The resonant zeta integral and absolutely continuous test result under RH. General Selberg-class explicit formulas and the unconditional Dirichlet result remain. |
| Theorems 6–7 | Zeta specialization of the lower bound and interval transfer. The general degree and coefficient estimates remain. |
| Theorem 8 | The arithmetic conclusion in the converse fails with degree centering. Both directions with pole-order centering require separate proof. |
| Theorem 9 | The uniform premise fails already for zeta. The replacement sufficient criterion above requires explicit variation bounds. |
| Conjectures 1–3 | Metric bounds and a conditional transfer. The all-scale interval law, in particular a prescribed prime resonance, and the continuum estimate remain. |
| Conjectures 4–5 | Short widths and a mesh reduction for 4. The full width range and the strong uniform pair estimate in 5 remain. |
| Conjectures 6–8 | No general resolution for primitive Selberg-class functions. |
| Conjectures 9–11 | Counterexamples to 9 and 11 as printed. Conditional obstruction to 10 as explained above. |

Two additional textual points concern the generalization. On p. 13 the
zero-density count in Hypothesis \(Z_F\) should count \(\beta\ge\sigma\),
since the displayed interval includes the entire critical line even at
\(\sigma=1\). On p. 15 the usual approximation cost \(N_F(T)/(J_0+1)\)
with the stated \(J_0\) has leading term
\(d_F\alpha(1/2+\theta_F)T\). Removing the degree from this calculation
would require a further argument. These are observations on the text,
outside the Lean results above.
