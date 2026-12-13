# Quantitative marked Airy prefactors and the secant RH criterion

**13 December 2026.** This development builds on commits [053f3dc](https://github.com/Cnoack3/RiemannResearch/commit/053f3dc910cfd82e451114893eaa9a171cf17d55) and [13e404c](https://github.com/Cnoack3/RiemannResearch/commit/13e404c201468cd8c62401e86fb8941e24b5b2e4). Sections 8–12 extend [the December 13 bounds](https://github.com/Cnoack3/RiemannResearch/commit/80262a6e3c56399f00795dd187bc31fc942a1aa6) with a quadratic mark estimate, a compact convergence theorem, a conditional cubic rate for the actual sample and two cofinal RH criteria.

Sections 1–7 use [RelativeLogError](Analysis/RelativeLogError.lean), [RunEdgeQuantitative](Analysis/RunEdgeQuantitative.lean), [ActualZeroDensityFraction](Analysis/ActualZeroDensityFraction.lean), [RunEdgeDensityPrefactor](Analysis/RunEdgeDensityPrefactor.lean), and [RunEdgePrefactorSecant](Analysis/RunEdgePrefactorSecant.lean).

## 1. Sample, normalization, and exact prefactor

Let $N_T=N(0,T)$ count actual zero occurrences with analytic multiplicity. The sample is cumulative $0<\gamma\le T$. On the existing schedule,

$$
 n_T=\left\lfloor(\log\log T)^{1/5}\right\rfloor,\qquad m_T=n_T^3.
$$

Here “cubic” refers to the mesh $m_T=n_T^3$.

To specify both scores, put $n=n_T$, $m=n^3$ and number the primes from $p_0=2$. Row $j$ uses the $3m$ consecutive primes starting at index $3mj$. A cell of width $1/m$ on $[-1,2]$ has ordinary increment $\sqrt{2/m}\cos(\gamma_i\log p)$ and reflected increment equal to this value times $\cosh((\beta_i-1/2)\log p)$. Interpolate linearly. On $[0,1]$ maximize the sum of row increments over nondecreasing switch times from 0 to 1, traversing rows $n-1,\ldots,0$. Write $P_i^0,P_i$ for the two maxima. The CDF scores are $n^{1/6}(P_i^0-2\sqrt n)$ and $Y_i=n^{1/6}(P_i-2\sqrt n)$, respectively. The first omitted prime sets the displacement scale.

$$
d_i=\frac{\log\max\{1,P_i/\sqrt{2m}\}}{\log p_{3mn}},
\qquad
\operatorname{cap}_n=n^{1/6}(\sqrt{2m}-2\sqrt n).
$$

For $Y_i\le s\le\operatorname{cap}_n$ one has $d_i=0$. Hence the numerator in $C_T(\tau,s)=Z_T(\tau)^{-1}\sum_{Y_i\le s}e^{\tau d_i}$ is exactly the event count. We also use the [fixed-copy passage theorem](Analysis/ReflectedPassageMellinDetector.lean), which proves $0\le d_i\le|\beta_i-1/2|$ and convergence to that upper bound at each fixed positive ordinate. The logarithm of the last included prime used in Section 8 is distinct from this first omitted logarithm.

Write $G_T(s)$ for the ordinary occurrence CDF, $M_T(s)$ for the empirical marked CDF before reweighting, $C_T(\tau,s)$ for the tilted marked CDF, and

$$
 Z_T(\tau)=\sum_{i=1}^{N_T}e^{\tau d_i},\qquad A_T(\tau)=Z_T(\tau)/N_T .
$$

For $N_T>0$, $n_T>0$, and $s\le\operatorname{cap}_{n_T}$, the existing exact identity is

$$
 A_T(\tau)C_T(\tau,s)=M_T(s)
 \quad\text{for every }\tau\in\mathbb R.
$$

Uniformity over tilts therefore costs no exponential factor and requires no sign or growth restriction on $\tau$.

## 2. The quantitative CDF sandwich

Fix a horizontal cutoff $\delta$, a field tolerance $B$, and an exceptional fraction

$$
 E_T(\delta)=\frac{\operatorname{strictTail}(T,\delta)}{N_T}.
$$

Suppose the ordinary and marked scores differ by at most $B$ whenever $|\beta-\tfrac12|\le\delta$. Multiplicity-preserving event transport gives

$$
 G_T(s-B)-E_T(\delta)\le M_T(s)\le G_T(s+B)+E_T(\delta).
$$

The finite transport lemma in `RunEdgeSurvivors` allows any cutoff. No convergence hypothesis is needed for this inequality.

For a comparison function $F$, define the endpoint modulus

$$
 \omega_F(s,B)=\max\{|F(s-B)-F(s)|,\ |F(s+B)-F(s)|\}.
$$

When $F$ is a monotone CDF and $B\ge0$, this controls the full interval $[s-B,s+B]$. Suppose

$$
 |G_T(s-B)-F(s-B)|\le\varepsilon,\qquad
 |G_T(s+B)-F(s+B)|\le\varepsilon .
$$

Only these two actual-ordinate readings are required. With any certified $E\ge E_T(\delta)$, set

$$
 \eta=\varepsilon+E+\omega_F(s,B).
$$

Then

$$
 \boxed{|M_T(s)-F(s)|\le\eta},\qquad
 \boxed{|A_T(\tau)C_T(\tau,s)-F(s)|\le\eta\quad(\forall\tau\in\mathbb R)}.
$$

These are `markedEdgeCDF_error` and `tiltedOriginCDF_prefactor_error`. The Airy specialization takes $F=\mathrm{airyFredholm}$. An actual-ordinate error estimate is an explicit premise.

## 3. The centered logarithmic error

Assume $f=F(s)>0$ and $\eta\le f/2$. Then $M_T(s)\ge f/2>0$, so every tilted CDF is positive. The exact centered identity is

$$
 -\log C_T(\tau,s)-\log A_T(\tau)=-\log M_T(s).
$$

The elementary estimate

$$
 |\log p-\log f|\le\frac{2\eta}{f}
 \quad\text{if }|p-f|\le\eta\le f/2
$$

is proved in RelativeLogError by applying $\log x\le x-1$ to both $p/f$ and $f/p$. In the second orientation $p\ge f/2$ controls the denominator. Consequently

$$
 \boxed{\left|-\log C_T(\tau,s)-\log A_T(\tau)+\log F(s)\right|
 \le\frac{2\eta}{F(s)}\quad(\forall\tau\in\mathbb R)}.
$$

This is `tiltedOriginCDF_centered_log_error`. Neither positivity nor the logarithm is silently assumed at an empty event.

## 4. The refined Ingham profile and a curved cutoff

Put $L=\log T$, $X=\log L$. Chourasiya–Simonič, [arXiv:2507.15184v2](https://arxiv.org/html/2507.15184v2), Corollary 1, equation (3), has height exponent $q=3(1-\sigma)/(2-\sigma)$ and logarithmic exponent $2+q$. The repository's checked all-height theorem supplies this order for the actual inclusive count. At $\sigma=1/2+\delta$, write

$$
 r(\delta)=\frac{2\delta}{3/2-\delta},\qquad q=1-r(\delta).
$$

Retaining both exponents gives

$$
 T^qL^{2+q}=TL\cdot L^2e^{-r(\delta)(L+X)}.
$$

Reflection and the checked count lower bound yield, with one constant and one height threshold for all $0\le\delta\le1/2$,

$$
 E_T(\delta)\le C_I L^2e^{-r(\delta)(L+X)}.
$$

No density or Airy hypothesis is added to this Ingham deduction.

Solving the exponent for a prescribed budget gives

$$
 \boxed{\delta_g(T)=\frac{3X+\tfrac32g}{2L+4X+g}},\qquad
 \boxed{E_T(\delta_g(T))\le C_Ie^{-g}\quad(g\ge0)}.
$$

When $\delta_g\le1/2$, the exact identity is
$r(\delta_g)(L+X)=2X+g$. Above $1/2$ the strict tail is empty. The eventual threshold is uniform in $g$, so a moving margin $g(T)$ is allowed.

The general three-view comparison supplies the following budget, sharpened for the reflected pair in Section 8.

$$
 B_T(\delta)=3\sqrt2\,X\bigl(e^{\delta X}-1\bigr).
$$

RunEdgeDensityPrefactor inserts $E=C_Ie^{-g}$ and $B=B_T(\delta_g)$ directly into the prefactor and centered-log estimates, simultaneously in $g,F,s,\varepsilon,\tau$.

For the simpler existing choice $\delta=3X/L$, the checked bounds give

$$
 E_T(\delta)\le C_I/L^2,\qquad
 B\le9\sqrt2\,e\,X^3/L.
$$

The curved choice $g=2X$ improves the cutoff to $3X/(L+3X)$. Increasing $g$ improves the exceptional fraction and can increase the field budget.

## 5. Selberg improvement with its formal assumption visible

The alternative density premise is `UniformSelbergDensity a`. Under this explicit premise,

$$
 E_T(\delta)\le C_a e^{-a\delta L}.
$$

Combining the two estimates gives the following bound uniformly in the cutoff.

$$
 E_T(\delta)\le
 \min\{C_a e^{-a\delta L},\ C_I L^2e^{-r(\delta)(L+X)}\}.
$$

Baluyot's [2017 thesis](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320), Theorem 1.2.1 and §3.6, proves the published Conrey range $0<a<8/7$. The repository records the remaining formalization of its uniform near-line moment as an explicit obligation. The deductions here keep this hypothesis explicit. No endpoint $a=8/7$, one-log density exponent $2$, or uniform constant as $a\uparrow8/7$ is asserted.

At $\delta=kX/L$, the Selberg exceptional term is $C_aL^{-ak}$, and the checked fixed-width field estimate gives $B\le3k\sqrt2 e\,X^3/L$. Thus $k=2/a$ yields $O_a(L^{-2})$. Taking $k=1/a$ yields $O_a(L^{-1})$, sufficient to match the field term for a Lipschitz comparison CDF in this coarser estimate. These choices illustrate why one should retain the published Selberg input separately from Ingham.

Constants and eventual thresholds are existential in the new Lean statements. Numerical constants from the explicit paper are not imported as unverified certificates.

## 6. Admissible moving levels

Let $s=s_T$, $\varepsilon=\varepsilon_T$, and choose moving cutoffs and budgets. Require the actual ordinary errors at $s_T\pm B_T$, and set

$$
 \eta_T=\varepsilon_T+E_T+\omega_F(s_T,B_T).
$$

Sufficient conditions for the logarithmic limit are

$$
 s_T\le\operatorname{cap}_{n_T},\qquad
 F(s_T)>0,\qquad
 \eta_T/F(s_T)\longrightarrow0.
$$

The half-CDF condition follows eventually. For every real tilt schedule,

$$
 \frac{A_T(\tau_T)C_T(\tau_T,s_T)}{F(s_T)}\longrightarrow1,
 \qquad
 -\log C_T(\tau_T,s_T)-\log A_T(\tau_T)+\log F(s_T)\longrightarrow0.
$$

These are the two moving-limit declarations in RunEdgeQuantitative.

A useful admissibility certificate is a positive lower envelope $h_T\le F(s_T)$, with each of $\varepsilon_T,E_T,\omega_F(s_T,B_T)$ little-o of $h_T$. This allows $s_T\to-\infty$ if the errors are small relative to the shrinking CDF. No particular Airy left-tail rate is required or asserted. Fixed-level pointwise convergence alone is not a quantitative moving-level error estimate.

For a positive CDF value $F(s_T)\le1$, an explicit moving choice is

$$
 g_T=-\log F(s_T)+h_T,\qquad h_T\ge0.
$$

Then $g_T\ge0$ and the exact normalized error decomposition is

$$
 \frac{\eta_T}{F(s_T)}
 =\frac{\varepsilon_T}{F(s_T)}+C_I e^{-h_T}
  +\frac{\omega_F(s_T,B_T(\delta_{g_T}))}{F(s_T)}.
$$

RunEdgeDensityPrefactor proves this in `edgeErrorBudget_log_margin_ratio`.
Thus $h_T\to\infty$ explicitly controls the relative exceptional term. The ordinary error and modulus still require their stated relative bounds.

## 7. Exact connection to the secant RH criterion

The weaker eventual conditions $F(s_T)>0$ and $\eta_T\le F(s_T)/2$ already supply survivors. Hence the floor in RunEdgeSecant is inactive for every tilt. At a common admissible level with $a<b$,

$$
 S_T(a,b;s)=\frac{\log C_T(a,s)-\log C_T(b,s)}{b-a}
 =\frac{\log Z_T(b)-\log Z_T(a)}{b-a}.
$$

The same marked count cancels exactly. There is no $\eta/(b-a)$ term for these exact readings, even for arbitrarily fast shrinking positive spacings.

For $a_T=u_T\log N_T$, $u_T\to\infty$, and any eventually $b_T>a_T$, the raw secant satisfies

$$
 S_T(a_T,b_T;s_T)\to
 D=\mathrm{primeTailExponent}=\sup_{\rho\text{ nontrivial zero}}|\Re\rho-\tfrac12|.
$$

Consequently, under the explicit admissibility assumptions,

$$
 S_T(a_T,b_T;s_T)\to0\quad\Longleftrightarrow\quad\mathrm{RH},
$$

and the unit-spaced raw ratio tends to $e^D$, with limit one equivalent to RH. The declaration `rawEdgeSecant_zero_iff_RH_of_ordinary_error` assembles this directly from the ordinary neighboring CDF errors, field comparison, exceptional fraction, and half-CDF budget.

The raw secant also converges to zero throughout the checked Ingham window
$0\le b_T\le(4/3)\log T+r\sqrt{\log T}$ for fixed $r$.
This window ends before the superlogarithmic regime of the RH criterion.

If the two logarithmic readings are independently perturbed by errors $\varepsilon_a,\varepsilon_b$, then their computed secant differs by at most
$(\varepsilon_a+\varepsilon_b)/(b-a)$. This sensitivity is separate from the exact common-count cancellation.

## 8. Quadratic cost of the reflected mark

Let $n=n_T>0$, $m=n^3$, and let $H_n$ be the logarithm of the last included prime, at zero-based index $3n^4-1$. Write

$$
B_n^*(\delta)=\sqrt{2}\,n^{1/6}\sqrt m\,(\cosh(\delta H_n)-1).
$$

**Proposition 1.** In the sandwich of Section 2 one may take $B=B_n^*(\delta)$ for every $\delta\ge0$. This is a finite assertion. In particular

$$
B_n^*(\delta)\le \frac{n^{5/3}}{\sqrt 2}
                  (\delta H_n)^2 e^{\delta H_n}.
$$

**Proof.** Let $d=\beta-1/2$. At a prime $p$ the signed increment difference before mesh normalization is exactly

$$
(\cosh(d\log p)-1)\sqrt2\cos(\gamma\log p).
$$

Evenness and monotonicity on the positive half-line bound its absolute value by $D_0=\sqrt2(\cosh(\delta H_n)-1)$ on the good strip. On a row segment $[u,v]$, the nonnegative fractional cell overlaps sum to at most $m(v-u)$. After division by $\sqrt m$ the error is at most $\sqrt m D_0(v-u)$. The durations of a path sum to one. Apply the pathwise estimate to the maximizer of each of the two scores in turn. The centering cancels and the factor $n^{1/6}$ remains. Finally

$$
\cosh x-1=\frac{(e^x-1)^2}{2e^x},\qquad 0\le e^x-1\le xe^x\quad(x\ge0).
$$

This proves the claim. The cancellation uses reflection. A single exponential amplitude has a linear term. $\square$

[RunEdgeCoshBudget](Analysis/RunEdgeCoshBudget.lean) proves the signed identity, the path comparison, the finite bound and its quadratic estimate.

### Choosing the strip

For a Lipschitz constant $\Lambda$ of $F$, at every eligible $\delta$ the extra error over the ordinary uniform bound is at most

$$
\Lambda B_n^*(\delta)+\min\!\left\{
 C_a e^{-a\delta L},\ C_I L^2e^{-2\delta(L+X)/(3/2-\delta)}\right\}.
$$

Here $L=\log T$, $X=\log L$. The first term inside the minimum requires the Selberg premise of Section 5. With only the checked Ingham input use the second term. The density constant and threshold are independent of the chosen width. Thus one may select the width after seeing $T$ and the level. For local error certificates one must recompute the neighboring ordinary errors at that width.

With $g=2X$, the curved Ingham width is $3X/(L+3X)$ and the exceptional cost is at most $C_I/L^2$. The alternative Selberg width $2X/(aL)$ gives $C_a/L^2$. Both widths eventually belong to $[0,1/2]$. For either choice, the nth-prime asymptotic gives $H_n\sim 4\log n$, while $n^{5/3}\sim X^{1/3}$ and $\delta H_n\to0$. Consequently the additional error for fixed $\Lambda$ is

$$
O\!\left(\frac{X^{7/3}(\log X)^2}{L^2}\right).
$$

For the two displayed widths the ratio of the Selberg to Ingham horizontal budgets tends to $(2/(3a))^2$. This comparison concerns the field term alone. The constants in the exceptional bounds can differ. The asymptotic simplifications here are paper deductions from Proposition 1 and the [prime asymptotic](Analysis/ReflectedPassagePrimeRows.lean). The Lean estimates retain the exact last prime.

The same calculation works for relative errors. Write $f_T=F(s_T)\in(0,1]$ and use $g_T=-\log f_T+h_T$ as in Section 6. It suffices that

$$
\varepsilon_T=o(f_T),\qquad h_T\to\infty,\qquad
\omega_F(s_T,B_n^*(\delta_{g_T}))=o(f_T).
$$

In particular a local log-slope bound $|(\log F)'|\le J_T$ between the two endpoints, with $F>0$ there, gives $\omega_F/f_T\le \exp(J_T B_n^*)-1$. This uses the mean value theorem and permits a nonuniform slope. No left-tail asymptotic is assumed.

## 9. Uniformity on compact sets and on moving sets

**Proposition 2.** At a height with $n_T,N_T>0$ let $K$ be any set of levels at or below the cap. Suppose $F\ge c>0$ on $K$, the ordinary error is at most $\varepsilon$ on $(K-B)\cup(K+B)$, the exceptional fraction is at most $E$, and the endpoint oscillation is at most $\omega$ throughout $K$. Then for $\eta=\varepsilon+E+\omega\le c/2$,

$$
\sup_{s\in K,\ \tau\in\mathbb R}|A_T(\tau)C_T(\tau,s)-F(s)|\le\eta,
\qquad
\sup_{s\in K,\ \tau\in\mathbb R}
|-\log C_T(\tau,s)-\log A_T(\tau)+\log F(s)|\le 2\eta/c.
$$

Every tilted reading is positive. For the absolute estimate alone the floor and smallness assumptions can be dropped. The proof applies Sections 2 and 3 pointwise with a common bound and the same exceptional set. This works unchanged with $K=K_T$ and $c=c_T$. In particular the relative and logarithmic errors vanish uniformly if $\eta_T=o(c_T)$.

**Proposition 3.** Suppose $F$ is continuous and the ordinary occurrence CDF converges to $F$ at every point of a dense set $D_0\subset\mathbb R$. Then $M_T\to F$ uniformly on every compact set $K$. The prefactor convergence is uniform there over all tilts. If $F$ is positive on $K$, the centered log error tends uniformly to zero there as well.

**Proof.** Given $\epsilon>0$ and a point $x$, choose a neighborhood on which $|F(y)-F(x)|<\epsilon/4$ and two points $\ell<x<r$ of $D_0$ in that neighborhood, taking it to be an interval. For $y$ between the midpoints $(\ell+x)/2$ and $(x+r)/2$, the original vanishing field budget eventually fits both gaps. The transport bounds give

$$
G_T(\ell)-E_T\le M_T(y)\le G_T(r)+E_T.
$$

For large $T$ the outer readings are bounded below by $F(\ell)-\epsilon/4$ and above by $F(r)+\epsilon/4$, respectively. The error on this entire open interval is at most $3\epsilon/4$. A finite subcover of $K$ gives one height threshold. The cap tends to infinity and on a nonempty compact set where $F$ is positive we have $c=\min_K F>0$. Apply the finite prefactor identity and the logarithm estimate with this common floor. $\square$

Thus even a countable dense set of fixed tests suffices for compact convergence. It supplies no quantitative rate by itself. See [RunEdgeUniformTransfer](Analysis/RunEdgeUniformTransfer.lean), especially `edgeReadings_uniform` and `edgeReadings_compact_of_dense`.

## 10. Where the actual ordinates enter

Let $Q_n$ denote the CDF of the independent cosine grid at the origin, with the same path order and cubic mesh. Define the relation

$$
P\preceq_{d,e}Q\quad\Longleftrightarrow\quad
Q(s-d)-e\le P(s)\le Q(s+d)+e\quad\text{for every }s.
$$

Successive applications add the two horizontal displacements and the two vertical errors. The arithmetic input already in [PrimePassageUniformRate](Analysis/PrimePassageUniformRate.lean) gives $G_T\preceq_{1/n,e_T}Q_n$ with

$$
e_T=12\sqrt2\,n\,\mathrm{fejerError}(n,m)
       +C\,\mathrm{modeError}(n,m,T).
$$

This result uses the actual orbit-to-Haar comparison, smoothed indicator tests and the equality of the Haar field law with the reward grid law. No independence of the ordinates is assumed. Composing with Proposition 1 gives the unconditional comparison

$$
\boxed{M_T\preceq_{B_n^*(\delta)+1/n,\ E_T(\delta)+e_T}Q_n.}
$$

It holds for all sufficiently large heights, simultaneously for every cutoff. The two-sided displacement must be retained when $Q_n$ is used without a modulus or a smooth reference CDF.

**Theorem 4 (conditional marked Tracy–Widom rate).** Let $F_2$ be the Airy Fredholm series in [PrimePassageTracyWidom](Analysis/PrimePassageTracyWidom.lean) and $r_n=n^{-1/3}\log(2n)$. Use the following three premises of the repository's actual-occurrence rate theorem.

1. `KMTTheoremOneAt μ rewardLaw` supplies the scalar strong coupling on the specified probability space for independent cosine rewards.
2. `WienerOriginGUE K hK` identifies the product Wiener passage law at the origin with the finite GUE largest-eigenvalue law, for all sufficiently large ranks and **all** thresholds at each such rank. The endpoint set $K$ contains the origin and has the topological and measurable structure in that theorem.
3. `MovingHermiteEdge F` gives the convergent Airy series with sum $F$, nonnegativity, monotonicity, a global Lipschitz constant $\Lambda$, and an $O(n^{-2/3})$ Hermite comparison above a moving cutoff $c_n$ with $F(c_n)\le 1/n$. Thus $F=F_2$.

Then for some $A>0$ and all sufficiently large $T$,

$$
\sup_s |M_T(s)-F_2(s)|\le A r_n .
$$

For every $s\le\operatorname{cap}_n$ and every real tilt the absolute prefactor error has the same bound. On the part of this range with $F_2(s)\ge 2A r_n>0$ the centered logarithmic error is at most $2A r_n/F_2(s)$.

**Proof.** The hypotheses are exactly those used in `occurrenceCDF_uniform_rate` to obtain $|G_T-F_2|\le A_0r_n$ uniformly. Its arithmetic comparison was specified above. The finite grid-to-Wiener band uses the scalar coupling and bridge interpolation. The Wiener identity then transfers it to GUE. For $s<c_n$, monotonicity bounds the GUE CDF by its value at $c_n$, at most $1/n+O(n^{-2/3})$. Both CDFs are nonnegative. Thus the Hermite comparison extends to the entire line, and the Lipschitz bound absorbs the horizontal displacements. The uniform quantifier in the Wiener identity is essential.

For the marked sample one can use, for any certified $E\ge E_T(\delta)$,

$$
\eta_T=A_0 r_n+E+\Lambda B_n^*(\delta).
$$

In particular Sections 4 and 5 give the curved Ingham choice and, under the additional Selberg input, the minimum at each cutoff. For the pure rate, even the coarser Ingham choice of Section 4 suffices. The additional cost is bounded by $C_I/L^2+9\Lambda\sqrt2\,e X^3/L$. Multiplication by $n\le X$ gives a quantity tending to zero, so the cost is eventually at most $1/n\le r_n$. Take $A=A_0+1$. Apply Sections 1 and 3. $\square$

**Moving levels.** If $s_T$ is eventually below the cap, $F_2(s_T)>0$ eventually and $r_n/F_2(s_T)\to0$, both normalized limits of Section 6 hold for every tilt schedule. For example, $F_2(s_T)\ge n^{-\alpha}$ eventually with fixed $0\le\alpha<1/3$ is sufficient. At $F_2(s_T)$ of order $r_n$, the absolute theorem alone gives no relative limit. A sharper local argument can instead supply the two ordinary endpoint errors of Section 2.

[RunEdgeAiryRate](Analysis/RunEdgeAiryRate.lean) proves `marked_grid_cdf_band`, `marked_airy_curved_rate`, `marked_airy_selberg_ingham_rate`, `marked_airy_cubic_rate` and `marked_airy_moving`. The first is unconditional. In the last theorem the auxiliary secant schedules can always be chosen independently of the arbitrary tilt in the first two limits.

## 11. The entropy cost uses only the upper tilt

Assume $n,N_T>0$. Use $d_i$ for the nonnegative passage displacement, $Z_t=\sum_i e^{td_i}$, $p_t(i)=e^{td_i}/Z_t$, $U(i)=1/N_T$ and $\mu_t=\sum_i p_t(i)d_i$. The logarithms below are natural. The sample and $n$ are fixed within a calculation. A floored reading replaces the event count by the larger of that count and one before division by $Z_t$.

**Theorem 5.** For $0\le a<b$ and $s$ below or at the cap, let $S$ be the floored secant, or the raw secant when $M_T(s)>0$. Then

$$
\begin{aligned}
 bS&=\log(Z_b/N_T)+D_{\rm KL}(p_a\Vert U)+a(S-\mu_a),\\
 (b-a)(S-\mu_a)&=D_{\rm KL}(p_a\Vert p_b),\\
 (b-a)(\mu_b-S)&=D_{\rm KL}(p_b\Vert p_a).
\end{aligned}
$$

In particular

$$
0\le\mu_b-S\le \frac{\log N_T}{b},\qquad
d_i\le S+\frac{\log N_T}{b}\quad\text{for every occurrence }i.
$$

**Proof.** The common numerator gives $(b-a)S=\log Z_b-\log Z_a$. The second and third identities follow by averaging the corresponding log likelihood ratios. Since $D_{\rm KL}(p_a\Vert U)=a\mu_a-\log(Z_a/N_T)$, substitution gives the first identity. Both remainders in the first line are nonnegative. Also $b\mu_b\le\log Z_b$, by averaging $b d_i\le\log Z_b$ under $p_b$. Together these prove both estimates. $\square$

For $b_T=u_T\log N_T$ with $u_T\to\infty$, the checked tilted-mean limit is $\mu_{b_T}\to D$. The error is at most $1/u_T$ uniformly in **every** $0\le a_T<b_T$. This includes $a_T=0$ and arbitrarily small positive spacings. Recovering the raw secant only requires a survivor on the common event. One sufficient test is

$$
G_T(s_T-B_n^*(\delta_T))>E_T(\delta_T)
$$

This follows from the lower sandwich and uses a single ordinary reading. Theorem 4 gives a different sufficient test, $F_2(s_T)>A r_n$. In either case the raw secant tends to $D$ and tends to zero exactly under RH. The upper-tilt estimate does not improve the sensitivity to independent measurement errors described in Section 7.

### A cofinal, one-sided criterion

For $\kappa,c\ge0$, write $\mathcal S_T(\kappa,c)$ if there exist $a,b,s$ at height $T$ with

$$
0\le a<b,\quad \log N_T\le \kappa b,\quad s\le\operatorname{cap}_n,
\quad M_T(s)>0,\quad S_{\rm raw}(a,b;s)\le c.
$$

**Corollary 6.** If $\mathcal S_T(\kappa,c)$ holds at arbitrarily large heights, then $D\le\kappa+c$. In particular

$$
\boxed{\mathrm{RH}\ \Longleftrightarrow\
 \forall\epsilon>0,\ \mathcal S_T(\epsilon,\epsilon)
 \text{ holds at arbitrarily large }T.}
$$

**Proof.** Fix a positive-height zero $\rho$ first. Beyond its height its copy is present. On the selected heights Theorem 5 bounds its passage displacement by $\kappa+c$. Pointwise visibility of this fixed copy as $n_T\to\infty$ gives $|\Re\rho-1/2|\le\kappa+c$. Take the supremum. No uniformity over zeros is needed. The cofinal condition for every $\epsilon$ therefore forces $D=0$. Conversely, under RH use the cap and take $a=0$, $b=1+\log N_T/\epsilon$. Every occurrence survives and both tilted CDFs equal one. $\square$

See [RunEdgeCofinalSecant](Analysis/RunEdgeCofinalSecant.lean) for `edgeSecant_pressure_identity`, `edgeSecant_upper_error`, `rawEdgeSecant_upper_prime_limit`, `primeTailExponent_le_of_cofinal_secants` and `cofinal_raw_secants_iff_RH`.

## 12. An arithmetic test on the exceptional copies alone

The strict tail used in the CDF argument has a second role. For $\rho_i=\beta_i+\mathrm{i}\gamma_i$ write $\Delta_i=|\beta_i-1/2|$, reserving $d_i$ for the array displacement. Put

$$
W_T(\delta,b)=\sum_{\Delta_i>\delta}e^{b d_i},\qquad
Z_T(b)= W_T(\delta,b)+\sum_{\Delta_i\le\delta}e^{b d_i}.
$$

At $b=0$ we have $W_T(\delta,0)=N_T E_T(\delta)$ exactly. For $b\ge0$ the second sum is bounded by $N_T e^{b\delta}$ because $0\le d_i\le\Delta_i$. Thus at fixed $\epsilon>0$, $b=(\log N_T)/\epsilon$ and $\delta_T\to0$, the good sum is at most $N_T^{1+o(1)}$.

**Theorem 7.** Fix $c\ge0$ and $\epsilon>0$. If $\delta_T\to0$ and at arbitrarily large heights

$$
W_T\!\left(\delta_T,\frac{\log N_T}{\epsilon}\right)
\le N_T^2\exp\!\left(\frac{c\log N_T}{\epsilon}\right),
$$

then $D\le c+2\epsilon$. In particular the following criterion uses exactly the strict tail of the checked Ingham estimate.

$$
\boxed{\mathrm{RH}\ \Longleftrightarrow\
\forall\epsilon>0,\ \text{at arbitrarily large }T,\quad
W_T\!\left(\frac{3\log\log T}{\log T},\frac{\log N_T}{\epsilon}\right)
\le N_T^2.}
$$

**Proof.** Fix any zero of positive height with $\Delta>c+2\epsilon$. Eventually it lies in the sample and in the strict tail. Its single summand gives $e^{bd_i}\le W_T(\delta_T,b)$ at every such height. Taking logarithms and using $N_T>1$ bounds $d_i$ by $c+2\epsilon$ along the selected heights. This contradicts $d_i\to\Delta$ for that fixed copy. For the equivalence, use $c=0$ and let $\epsilon$ decrease to zero. Under RH the exceptional sum is eventually empty. $\square$

The [Lean proof](Analysis/RunEdgeExceptionalPartition.lean) retains the exact split, the bound for the good sum, the zero-tilt identity and the fixed-copy lower bound. The equivalence needs no ordinary CDF limit, survival condition, or probabilistic model. The allowed exceptional budget is quadratic in the full population, even though the unweighted exceptional fraction is $O((\log T)^{-2})$. The [weighted exceptional sum supplement](MARKED_EXCEPTIONAL_WEIGHT.md) proves the inequality for every $\epsilon\ge1/4$ and a moving interval beyond this range. At larger fixed slopes it localizes the remaining arithmetic estimate to an explicit outer strip.

## What remains open

* **Ordinary occurrence law.** A direct proof can supply the two local ordinary CDF bounds, or dense-set convergence for a qualitative compact limit. The repository also gives a different route. Its actual-to-grid comparison is already proved. To obtain the global rate by Theorem 4, the three model inputs must be furnished in their stated normalizations. A rate for randomized phases alone omits the arithmetic comparison. Outside the relative range of Theorem 4, sharper ordinary tail bounds may be needed.
* **Selberg improvement.** The one-log provider `UniformSelbergDensity a` is a separate formalization obligation for the full $0<a<8/7$ range. The curved Ingham route is available without it.
* **RH.** Even a perfect ordinary CDF law still leaves the partition growth estimate. At a common surviving level the needed upper bound is exactly

$$
\log Z_b-\log Z_a\le\epsilon(b-a).
$$

For a concrete sufficient target one can fix $a=0$ and $b=(\log N_T)/\epsilon$ at arbitrarily large heights for each fixed $\epsilon>0$. Since $Z_0=N_T$, the target is $Z_b\le N_T^2$. Indeed $e^{bd_i}\le Z_b$ would imply $d_i\le2\epsilon$ for every copy. Pointwise visibility and then $\epsilon\downarrow0$ give RH. Conversely RH gives $Z_b=N_T$. Section 12 shows that the same quadratic allowance on the exceptional part alone suffices. The bound for arbitrarily small positive $\epsilon$ remains open.

The proved zero-secant range $b\le(4/3)\log T+r\sqrt{\log T}$ has bounded $b/\log N_T$. It cannot supply arbitrarily small $\log N_T/b$. The obstruction is visible already in a finite array. One copy with fixed displacement $d>0$ and the rest at zero has exceptional fraction $1/N$ and $Z_b=N-1+e^{bd}$. At $b=u\log N$ with $u\to\infty$ its normalized pressure $\log(Z_b/N)/b$ tends to $d$. This example explains the information lost by discarding the exceptional set. It makes no assertion that such a zero exists.
