# Quantitative marked Airy prefactors and the secant RH criterion

**13 December 2026.** This development extends commits [053f3dc](https://github.com/Cnoack3/RiemannResearch/commit/053f3dc910cfd82e451114893eaa9a171cf17d55) and [13e404c](https://github.com/Cnoack3/RiemannResearch/commit/13e404c201468cd8c62401e86fb8941e24b5b2e4). Exact identities are retained before inequalities are applied.

The new Lean modules are [RelativeLogError](Analysis/RelativeLogError.lean), [RunEdgeQuantitative](Analysis/RunEdgeQuantitative.lean), [ActualZeroDensityFraction](Analysis/ActualZeroDensityFraction.lean), [RunEdgeDensityPrefactor](Analysis/RunEdgeDensityPrefactor.lean), and [RunEdgePrefactorSecant](Analysis/RunEdgePrefactorSecant.lean).

## 1. Sample, normalization, and exact prefactor

Let \(N_T=N(0,T)\) count actual zero occurrences with analytic multiplicity. The sample is cumulative \(0<\gamma\le T\). On the existing schedule,
\[
 n_T=\left\lfloor(\log\log T)^{1/5}\right\rfloor,\qquad m_T=n_T^3.
\]
“Cubic” refers to the mesh \(m_T=n_T^3\), not a row count of order \(T^{1/3}\).

Write \(G_T(s)\) for the ordinary occurrence CDF, \(M_T(s)\) for the empirical marked CDF before reweighting, \(C_T(\tau,s)\) for the tilted marked CDF, and
\[
 Z_T(\tau)=\sum_{i=1}^{N_T}e^{\tau d_i},\qquad A_T(\tau)=Z_T(\tau)/N_T .
\]
For \(N_T>0\), \(n_T>0\), and \(s\le\operatorname{cap}_{n_T}\), the existing exact identity is
\[
 A_T(\tau)C_T(\tau,s)=M_T(s)
 \quad\text{for every }\tau\in\mathbb R.
\]
The event numerator is independent of the tilt. Uniformity over tilts therefore costs no exponential factor and requires no sign or growth restriction on \(\tau\).

## 2. The quantitative CDF sandwich

Fix a horizontal cutoff \(\delta\), a field tolerance \(B\), and an exceptional fraction
\[
 E_T(\delta)=\frac{\operatorname{strictTail}(T,\delta)}{N_T}.
\]
Suppose the ordinary and marked scores differ by at most \(B\) whenever \(|\beta-\tfrac12|\le\delta\). Multiplicity-preserving event transport gives
\[
 G_T(s-B)-E_T(\delta)\le M_T(s)\le G_T(s+B)+E_T(\delta).
\]
The new public finite transport lemma in RunEdgeSurvivors allows any cutoff. No convergence hypothesis is needed for this inequality.

For a comparison function \(F\), define the endpoint modulus
\[
 \omega_F(s,B)=\max\{|F(s-B)-F(s)|,\ |F(s+B)-F(s)|\}.
\]
When \(F\) is a monotone CDF and \(B\ge0\), this controls the full interval \([s-B,s+B]\). Suppose
\[
 |G_T(s-B)-F(s-B)|\le\varepsilon,\qquad
 |G_T(s+B)-F(s+B)|\le\varepsilon .
\]
Only these two actual-ordinate readings are required. With any certified \(E\ge E_T(\delta)\), set
\[
 \eta=\varepsilon+E+\omega_F(s,B).
\]
Then
\[
 \boxed{|M_T(s)-F(s)|\le\eta},\qquad
 \boxed{|A_T(\tau)C_T(\tau,s)-F(s)|\le\eta\quad(\forall\tau\in\mathbb R)}.
\]
These are markedEdgeCDF_error and tiltedOriginCDF_prefactor_error. The bounds themselves hold for any comparison function; the Airy specialization takes \(F=\mathrm{airyFredholm}\). An actual-ordinate error estimate is an explicit premise.

## 3. The centered logarithmic error

Assume \(f=F(s)>0\) and \(\eta\le f/2\). Then \(M_T(s)\ge f/2>0\), so every tilted CDF is positive. The exact centered identity is
\[
 -\log C_T(\tau,s)-\log A_T(\tau)=-\log M_T(s).
\]
The elementary estimate
\[
 |\log p-\log f|\le\frac{2\eta}{f}
 \quad\text{if }|p-f|\le\eta\le f/2
\]
is proved in RelativeLogError by applying \(\log x\le x-1\) to both \(p/f\) and \(f/p\). In the second orientation \(p\ge f/2\) controls the denominator. Consequently
\[
 \boxed{\left|-\log C_T(\tau,s)-\log A_T(\tau)+\log F(s)\right|
 \le\frac{2\eta}{F(s)}\quad(\forall\tau\in\mathbb R)}.
\]
This is tiltedOriginCDF_centered_log_error. Neither positivity nor the logarithm is silently assumed at an empty event.

## 4. The refined Ingham profile and a curved cutoff

Put \(L=\log T\), \(X=\log L\). Chourasiya–Simonič, [arXiv:2507.15184v2](https://arxiv.org/html/2507.15184v2), Corollary 1, equation (3), has height exponent \(q=3(1-\sigma)/(2-\sigma)\) and logarithmic exponent \(2+q\). The repository's checked all-height theorem supplies this order for the actual inclusive count. At \(\sigma=1/2+\delta\), write
\[
 r(\delta)=\frac{2\delta}{3/2-\delta},\qquad q=1-r(\delta).
\]
The new exact normalization identity retains both exponents:
\[
 T^qL^{2+q}=TL\cdot L^2e^{-r(\delta)(L+X)}.
\]
Reflection and the checked count lower bound yield, with one constant and one height threshold for all \(0\le\delta\le1/2\),
\[
 E_T(\delta)\le C_I L^2e^{-r(\delta)(L+X)}.
\]
No density or Airy hypothesis is added to this Ingham deduction.

Solving the exponent for a prescribed budget gives
\[
 \boxed{\delta_g(T)=\frac{3X+\tfrac32g}{2L+4X+g}},\qquad
 \boxed{E_T(\delta_g(T))\le C_Ie^{-g}\quad(g\ge0)}.
\]
When \(\delta_g\le1/2\), the exact identity is
\(r(\delta_g)(L+X)=2X+g\). Above \(1/2\) the strict tail is empty. The eventual threshold is uniform in \(g\), so a moving margin \(g(T)\) is allowed.

The score comparison supplies the compatible budget
\[
 B_T(\delta)=3\sqrt2\,X\bigl(e^{\delta X}-1\bigr).
\]
RunEdgeDensityPrefactor inserts \(E=C_Ie^{-g}\) and \(B=B_T(\delta_g)\) directly into the prefactor and centered-log estimates, simultaneously in \(g,F,s,\varepsilon,\tau\).

For the simpler existing choice \(\delta=3X/L\), the checked bounds give
\[
 E_T(\delta)\le C_I/L^2,\qquad
 B\le9\sqrt2\,e\,X^3/L.
\]
The curved choice \(g=2X\) improves the cutoff to \(3X/(L+3X)\). A large \(g\) improves the exceptional fraction but can worsen the field budget; both terms must be retained.

## 5. Selberg improvement with its formal assumption visible

The alternative density premise is UniformSelbergDensity \(a\). Under this explicit premise,
\[
 E_T(\delta)\le C_a e^{-a\delta L}.
\]
The new joint theorem permits the smaller of this and the full Ingham bound at every height and cutoff:
\[
 E_T(\delta)\le
 \min\{C_a e^{-a\delta L},\ C_I L^2e^{-r(\delta)(L+X)}\}.
\]

Baluyot's [2017 thesis](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320), Theorem 1.2.1 and §3.6, proves the published Conrey range \(0<a<8/7\). The repository records the remaining formalization of its uniform near-line moment as an explicit obligation. The new deductions do not create a provider for it. No endpoint \(a=8/7\), one-log density exponent \(2\), or uniform constant as \(a\uparrow8/7\) is asserted.

At \(\delta=kX/L\), the Selberg exceptional term is \(C_aL^{-ak}\), and the checked fixed-width field estimate gives \(B\le3k\sqrt2 e\,X^3/L\). Thus \(k=2/a\) yields \(O_a(L^{-2})\); \(k=1/a\) yields \(O_a(L^{-1})\), sufficient to match the field term for a Lipschitz comparison CDF. These choices illustrate why one should retain the published Selberg input separately from Ingham.

Constants and eventual thresholds are existential in the new Lean statements. Numerical constants from the explicit paper are not imported as unverified certificates.

## 6. Admissible moving levels

Let \(s=s_T\), \(\varepsilon=\varepsilon_T\), and choose moving cutoffs and budgets. Require the actual ordinary errors at \(s_T\pm B_T\), and set
\[
 \eta_T=\varepsilon_T+E_T+\omega_F(s_T,B_T).
\]
The precise conditions for the logarithmic limit are
\[
 s_T\le\operatorname{cap}_{n_T},\qquad
 F(s_T)>0,\qquad
 \eta_T/F(s_T)\longrightarrow0.
\]
The half-CDF condition follows eventually. For every real tilt schedule,
\[
 \frac{A_T(\tau_T)C_T(\tau_T,s_T)}{F(s_T)}\longrightarrow1,
 \qquad
 -\log C_T(\tau_T,s_T)-\log A_T(\tau_T)+\log F(s_T)\longrightarrow0.
\]
These are the two moving-limit declarations in RunEdgeQuantitative.

A useful admissibility certificate is a positive lower envelope \(h_T\le F(s_T)\), with each of \(\varepsilon_T,E_T,\omega_F(s_T,B_T)\) little-o of \(h_T\). This allows \(s_T\to-\infty\) if the errors are small relative to the shrinking CDF. No particular Airy left-tail rate is required or asserted. Fixed-level pointwise convergence alone is not a quantitative moving-level error estimate.

For a positive CDF value \(F(s_T)\le1\), an explicit moving choice is
\[
 g_T=-\log F(s_T)+h_T,\qquad h_T\ge0.
\]
Then \(g_T\ge0\) and the exact normalized error decomposition is
\[
 \frac{\eta_T}{F(s_T)}
 =\frac{\varepsilon_T}{F(s_T)}+C_I e^{-h_T}
  +\frac{\omega_F(s_T,B_T(\delta_{g_T}))}{F(s_T)}.
\]
RunEdgeDensityPrefactor proves this in edgeErrorBudget_log_margin_ratio.
Thus \(h_T\to\infty\) explicitly controls the relative exceptional term;
the ordinary error and modulus still require their stated relative bounds.

## 7. Exact connection to the secant RH criterion

The weaker eventual conditions \(F(s_T)>0\) and \(\eta_T\le F(s_T)/2\) already supply survivors. Hence the floor in RunEdgeSecant is inactive for every tilt. At a common admissible level,
\[
 S_T(a,b;s)=\frac{\log C_T(a,s)-\log C_T(b,s)}{b-a}
 =\frac{\log Z_T(b)-\log Z_T(a)}{b-a}.
\]
The same marked count cancels exactly. There is no \(\eta/(b-a)\) term for these exact readings, even for arbitrarily fast shrinking positive spacings.

For \(a_T=u_T\log N_T\), \(u_T\to\infty\), and any eventually \(b_T>a_T\), the existing secant limit transfers:
\[
 S_T(a_T,b_T;s_T)\to
 D=\mathrm{primeTailExponent}=\sup_{\rho\text{ nontrivial zero}}|\Re\rho-\tfrac12|.
\]
Consequently, under the explicit admissibility assumptions,
\[
 S_T(a_T,b_T;s_T)\to0\quad\Longleftrightarrow\quad\mathrm{RH},
\]
and the unit-spaced raw ratio tends to \(e^D\), with limit one equivalent to RH. The declaration rawEdgeSecant_zero_iff_RH_of_ordinary_error assembles this directly from the ordinary neighboring CDF errors, field comparison, exceptional fraction, and half-CDF budget.

The checked Ingham zero-secant window also transfers:
\(0\le b_T\le(4/3)\log T+r\sqrt{\log T}\) for fixed \(r\).
It does not reach the superlogarithmic regime of the RH criterion.

If the two logarithmic readings are independently perturbed by errors \(\varepsilon_a,\varepsilon_b\), then their computed secant differs by at most
\((\varepsilon_a+\varepsilon_b)/(b-a)\). This sensitivity is separate from the exact common-count cancellation.

## Status and remaining obligation

The finite transport, logarithm bounds, refined Ingham rates, and implications from their stated premises are formal results. Actual-ordinate Airy convergence with the required neighboring or uniform error bounds remains an explicit input. The Conrey–Baluyot analytic provider remains a separate formalization obligation.

Ordinary Airy convergence controls \(M_T\). The additional RH obligation is control of \(Z_T\) at superlogarithmic tilt, equivalently the vanishing marked secant or unit-spaced ratio limit one. None of the new prefactor estimates discharges that obligation.
