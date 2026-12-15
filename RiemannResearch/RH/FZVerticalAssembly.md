# Vertical moments and sliding averages of the zero primitive

This continues [FZCommonShift.md](FZCommonShift.md). For notation and the bias formula see [Ford–Zaharescu](https://arxiv.org/abs/math/0405459). Write \(L=\log T\) and count all occurrences \(0<\gamma\le T\) with analytic multiplicity. With \(M_{\alpha,T}(x)=E_\alpha(T,[0,x))/T\), write \(F=M_{\alpha,T}-G_\alpha\). At a prescribed resonance \(\alpha=a\log p/(2\pi q)>0\), \(p\) prime and \((a,q)=1\), the primitive in the code is
\[
 G_\alpha(x)=\frac{\log p}{2\pi^2q}
  \Im\log(1-p^{-a/2}e^{2\pi i qx}).
\]
It vanishes at both ends. A uniform estimate on differences of \(F\) handles oriented half-open arcs across the cut. We use [Ford–Soundararajan–Zaharescu, Conjecture 1](https://arxiv.org/pdf/0805.2745#page=2) for the target and [their discussion on p. 3](https://arxiv.org/pdf/0805.2745#page=3) for the comparison with [Fujii's bound](https://doi.org/10.1090/S0002-9947-1976-0418410-6).

## What the Lean results establish

* **Unconditional.** For the actual zero primitive the nonconstant residual coefficients have vanishing absolute sum through \(K=o(L^{2/3})\) at each prescribed resonance. This gives simultaneous uniform bounds for all translates and all positive widths of that projection. The part computed with the real-part weights can be removed through \(L/(8\pi\alpha)\). The remaining high frequencies are isolated below.
* **Unconditional equivalence.** Two widths with any positive irrational ratio suffice. Each test allows its own unknown constant depending on height. The tests on the remaining terms are still open.
* **Conditional research reduction.** The construction of the analytic product family in `VerticalMoment` follows from two explicit scalar period estimates. Sections 1–2 specify precisely what is proved and which inputs are justified only in the paper argument. No step invokes RH, GUE, simplicity or pair correlation.

## 1. Two scalar inputs for the vertical moment

Use \(\alpha>0\) here. For \(R=(4/3)^n\), put \(S=5R/6\) and \(K_\sigma=\lfloor S^\sigma\rfloor\). The ordinary taper
\[
 M_K(s)=\sum_{m=1}^{K}\mu(m)(1-\log m/\log K)m^{-s}
\]
is exactly the weighted sum of sharp Möbius polynomials in `ordinary_taper_exact`. For \(1<X<Y\), let \(E_{X,Y}=\zeta M_{X,Y}-1\), where \(M_{X,Y}\) is the logarithmic average over cutoffs \(X\le k<Y\) with mass \(\log((k+1)/k)/\log(Y/X)\). The signed identity is
\[
 \log(Y/X) E_{X,Y}=\log Y\,(\zeta M_Y-1)-\log X\,(\zeta M_X-1).
\]
With \(X=K_p,Y=K_q\), \(0<\theta<p<q<1/2\), the code proves \(Y\le R,\ R^\theta\le2X\) and \(\log Y/\log(Y/X)\ll_{p,q}1\) eventually. Here \(p,q\) denote real taper exponents independently of the prime-resonance notation.

Write \(Z_n(x)=|(\zeta M_{K_\sigma})(1/2+ix/\alpha)|^2\), and for a weight \(W_n\) form
\[
 I_n=R^{-1}\int_{\mathbb R} W_n(x)Z_n(x)\,dx,\qquad
 J_n(v)=R^{-1}\sum_{0\le j\le\lfloor2R\rfloor} W_n(j+v)Z_n(j+v),\qquad
 f_n=J_n-I_n.
\]
For a fixed \(U\), `PeriodInputs` requires a nonnegative weight at least one on \([R-\alpha U,4R/3+\alpha U]\) eventually, bounded \(I_n\) from above, and the following statements for some \(r_n\to\infty\), measurable \(P_n\), and \(m<1\).

1. For each *fixed* \(v\in[0,1]\), eventually \(|f_n(v)|\le r_n^{-2}\). Its starting index may depend on \(v\).
2. Eventually \(\sup_{[0,1]}|f_n-P_n|\le r_n^{-2}\).
3. Eventually \(\sup_{[0,1]} |P_n|\le r_n\sup_E |P_n|\) for every measurable subset \(E\) of length greater than \(m\).

The checked measure argument [fixed_to_uniform](../Analysis/FZShiftUniformity.lean) gives \(\sup |f_n|\le3/r_n\) eventually. Indeed the sets where the bound \(2r_j^{-2}\) for \(P_j\) holds at every \(j\ge n\) increase to the full interval. For every \(|u|\le U\), shift the integer index by \(\lfloor\alpha u\rfloor\) and take \(v=\{\alpha u\}\). Positivity and the plateau give
\[
 \sum_{R\le j<4R/3}|(\zeta M_{K_\sigma})(1/2+i(j/\alpha+u))|^2\le R J_n(v).
\]
The integer reindexing, boundary checks and error after subtracting one are included. Combining both tapers therefore bounds the shell sum of \(|E_{X,Y}|^2\) by \(O(R)\) on the critical line.

### External analytic argument for the inputs

These supplies of the hypotheses remain outside Lean. They specialize [§3 of the earlier proof](FZCommonShift.md) to the exact integer tapers. For either \(\sigma\) choose \(V=K_\sigma^{1/\sigma}\sim S\), so \(V^\sigma=K_\sigma\) and the denominator in the ordinary taper agrees exactly with the published one. Take \(W_n(x)=\phi(x/V)\) with a nonnegative smooth cutoff supported in \((1,2)\) and at least one on \([1.1,1.9]\). The required plateau follows from \(R/V\to1.2\) and \(4R/(3V)\to1.6\). The finite sum contains every nonzero term throughout \(0\le v\le1\).

* The continuous mean is bounded by the classical mollified moment of [Balasubramanian–Conrey–Heath-Brown](https://doi.org/10.1515/crll.1985.357.161), as applied in [Li–Radziwiłł, §4](https://arxiv.org/pdf/1208.2684#page=12). Use step \(1/\alpha\) and fixed shift \(v/\alpha\) in [Li–Radziwiłł, Theorem 3](https://arxiv.org/pdf/1208.2684#page=2). Their cutoff at \(j/V\) can be replaced by \((j+v)/V\) at normalized cost \(O_v(V^{-1})\) by the mean value theorem and the same estimates with a larger smooth cutoff. This gives \(f_n(v)=O_v((\log V)^{-3/4})\) for each fixed shift.
* The additional approximation is the Fourier truncation argument in [§3](FZCommonShift.md), using [Li–Radziwiłł, Lemma 3](https://arxiv.org/pdf/1208.2684#page=16). In that argument take the height to be \(V\), then multiply the approximant by \(V/R\). The truncation of the smooth approximate functional equation and the separation estimate for reduced fractions there give a real trigonometric polynomial of degree \(O_\alpha(\log\log V)\) with uniform error \(O((\log V)^{-2})\). This is an additional calculation. The fixed-shift theorem on its own leaves uniformity unresolved.
* Take \(r_n=(\log V)^{1/4}\) for large \(n\). The degree bound and [Tikhonov–Yuditskii, Theorem 1.1](https://arxiv.org/pdf/1809.09726#page=2) give the restriction inequality by taking the fixed exceptional length \(1-m\) sufficiently small. The Chebyshev factor is at most \(\exp(2\deg(P_n)\operatorname{arcosh}(\sec(\pi(1-m)/2)))\).

Independent review should focus on the uniform Fourier approximation. A theorem with `PeriodInputs` in its type does not certify this analytic argument.

## 2. From scalar samples to all three faces

Choose \(\kappa>12,\ \theta=6/\kappa<p<q<1/2\), and \(U=H+1/\alpha\). At \(t_j=(j+z)/\alpha\), the constructed row is \(E_{X,Y}(1/2+i t_j+w/L)\). All large shells start above \(\alpha(H+2)\), so the chart misses the pole throughout \(|\Re w|\le L,\ |\Im w|\le HL\). On the imaginary axis the common shift is \(z/\alpha+\Im w/L\). For the finitely many initial rows use the entire multiplier zero and the constant row \(-1\).

On the right edge the exact Möbius tail identity precedes the bound
\[
 |E_{X,Y}(3/2+it)|^2\le 36/X.
\]
A shell costs at most \(288R^{1-\theta}\) there. The axis costs \(O(R)\). Summing both geometric progressions through the first shell radius larger than \(\alpha T+1\) gives \(O_\alpha(T^{1-\theta})\) and \(O_\alpha(T)\) respectively. Initial rows cost \(O_{\alpha,H}(1)\). This improves the earlier \(1/\kappa<1/18\) range to \(1/\kappa<1/12\). Throughout the slab the functional equation and polynomial bounds give \(|E_{X,Y}|\ll_\alpha T^4\), so \(P=8\) suffices in [ThreeBounds](../Analysis/FZVerticalMoment.lean).

For a prescribed \(\alpha\ne0\), the theorem `fujii_two_tapers` chooses \(\kappa=H=24+1/|\alpha|\), \(p=1/3\), \(q=2/5\). Its two scalar hypotheses are precisely at \(|\alpha|\) and \(U=H+1/|\alpha|\). They imply \(\sup_I|E_\alpha(T,I)|\ll_\alpha T\) and \(\sup_I|D_\alpha(T,I)|\ll_\alpha1/L\). For the annular application, `annular_of_flat` uses \(c\kappa<1\), \(2\alpha\kappa\ge1\), \(H\ge1\) and \(14\le2H^2/\kappa\). The exponent in that application may be any \(0\le c<\min(1/12,2\alpha)\) given the corresponding pair of moments.

## 3. Unconditional control of a growing band

Let \(P=2\pi\alpha\), \(e_k(i)=\exp(iPk\gamma_i)\), \(S_k=\sum_i e_k(i)\), \(\delta_i=|\beta_i-1/2|\). Reflection gives the exact weighted Landau sum
\[
 A_k=\sum_i e_k(i)\cosh(Pk\delta_i).
\]
Take Fourier coefficients by integration against \(e^{2\pi ikx}\). For \(k\ne0\) and \(r_k=2\pi i k\) the primitive identity reads
\[
 \widehat{F}(k)=
 \underbrace{-A_k/(Tr_k)-\widehat{G_\alpha}(k)}_{W_k}
 +\underbrace{(A_k-S_k)/(Tr_k)}_{H_k}.
\]
The code uses the centered residual on nonzero modes. This leaves their coefficients unchanged. The estimates below do not use the scalar hypotheses from §1.

**Weighted contribution.** The real-frequency Landau bound [FZLandauDecay](../Analysis/FZLandauDecay.lean) gives \(|A_k|\le C_\alpha T e^{-P|k|/4}\) for \(P|k|\le L/4\). The fixed-mode limit identifies the main term even at a prime power. Taking this limit in the exponential bound controls the profile as well. Dominated convergence gives \(\sum_{0<P|k|\le L/4}|W_k|\to0\), retaining every resonance. The relevant background is [Ford–Meng–Zaharescu, Lemmas 1 and 2](https://arxiv.org/abs/1511.06814). The code applies existing proved real-frequency estimates.

**Horizontal contribution.** The individual estimate \(|H_k|\ll_\alpha |k|/L\) would give \(K^2/L\) for the sum through \(K\). For a stronger bound let \(J=\{k:0<|k|\le K\}\), \(U=K+1\), with \(U^3\le L^2\) and \(PU\le L/32\). The unweighted Gram matrix is exactly \(S_{k-l}\). The normalized estimate
\[
 |S_h|/N(T)\ll_\alpha 1/L+(Ph/L)^2,\qquad 0<|h|\le2K
\]
shows that the sum of absolute values in any row is \(O_\alpha(TL)\), including the diagonal. Indeed \(U/L+4P^2U^3/L^2\ll_\alpha1\). For any common real marks \(b_i\), align the phases of the marked sums, expand the squared norm of this dual sum, and use Cauchy–Schwarz. The result is
\[
 \left(\sum_{k\in J}\left|\sum_i b_i e_k(i)\right|\right)^2
 \le \left(\sum_i b_i^2\right)|J|\max_{k\in J}\sum_{l\in J}|S_{k-l}|.
\]

To obtain common marks, use for \(0\le j<K\)
\[
 b_j(\delta)=\frac{\cosh((j+1)P\delta)-\cosh(jP\delta)}{j+1}.
\]
There is no independent randomization of the marks. The exact signed formula is
\[
 A_k-S_k=\sum_{0\le j<|k|}(j+1)\sum_i e_k(i)b_j(\delta_i).
\]
For \(a,y\ge0\), supporting lines to the exponential give
\(\cosh(a+y)-\cosh a\le y(a+y)e^{a+y}\). Thus
\[
 |b_j(\delta)|\le P^2\delta^2e^{L\delta/32}
 \le 4096P^2 L^{-2}e^{L\delta/16}.
\]
The checked quarter-slope Selberg estimate yields \(\sum_i e^{L\delta_i/8}\ll TL\), including all on-line occurrences. Each common vector has squared norm \(O_\alpha(T/L^3)\). Since \((j+1)/|k|\le1\) in the exact formula, the Gram estimate and summation over \(j\) give
\[
 \boxed{\left(\sum_{0<|k|\le K}|H_k|\right)^2
          \ll_\alpha \frac{(K+1)^3}{L^2}.}
\]
This is `horizontal_joint_bound`. The two band conditions hold eventually for every integer-valued \(K(T)\) with \((K+1)^3/L^2\to0\). Adding the weighted term gives `joint_band_zero`. In particular the actual nonconstant residual projection and its average over **any** positive width tend to zero uniformly in location. The proof reaches every prescribed prime resonance without an exceptional set.

### An actual mean at prime powers

For any fixed \(\alpha>0\) take \(K\to\infty\) and \(K^3=o(L^2)\). The proof of `lattice_mean_bound` yields
\[
 \frac{\sum_{0<|k|\le K}|S_k|}{T(K+1)}
 \le \frac{C_\alpha}{K+1}+2\pi\sum_{0<|k|\le K}|H_k|
 \longrightarrow 0.
\]
Here the Landau sums contribute \(O_\alpha(T)\) in total by geometric decay. For \(\alpha=\log p/(2\pi)\), conjugation pairs \(k\) and \(-k\). Therefore
\[
 \frac1K\sum_{k=1}^K\left|\frac1T\sum_{0<\gamma\le T} p^{ik\gamma}\right|\to0.
\]
The checked statement `prime_power_mean` uses the symmetric sum and denominator \(T(K+1)\). This result is compatible with nonzero fixed-\(k\) limits. [FSZ, remarks after Theorem 2](https://arxiv.org/pdf/0805.2745#page=4) discuss pointwise cancellation for \(x\to\infty\), \(\log x=o(\sqrt L)\). The result here concerns a lattice average in the larger two-thirds range. It leaves individual large powers unresolved.

## 4. What the two remaining tests ask for

For \(d>0\) write \(B_d f(x)=d^{-1}\int_x^{x+d} f(t)\,dt\). At real height \(T\) put \(J_T=\lfloor L/(8\pi\alpha)\rfloor\). Subtract only the finite contributions already controlled,
\[
 R_d(T,x)= B_dF(x)-
 B_d\left(\Re\sum_{0<|k|\le J_T}W_ke^{-2\pi ikt}\right)(x)-
 B_d\left(\Re\sum_{0<|k|\le K}H_ke^{-2\pi ikt}\right)(x).
\]
The finite subtraction is exact. It requires no convergence of the Fourier series of a step function at a jump. For a positive \(c\), the remaining condition is
\[
 \inf_{m\in\mathbb R}\ \sup_{0\le x\le1-c/L}
  |R_{c/L}(T,x)-m|\ \longrightarrow\ 0 .
\]
The constant may change with the width and height. By §3 this is equivalent to the same condition on \(B_{c/L}F\).

For any \(u,v>0\) with \(u/v\) irrational, the conjunction of these two conditions is **equivalent** to the full uniform interval law. This includes \(u=c,\ v=c(\sqrt5-1)/2\). The proof first observes that positive admissible widths are closed under positive subtraction. For lengths \(d+e,e\) with respective centers \(a,b\), subtract adjacent integrals to obtain the center \(((d+e)a-eb)/d\) for length \(d\). At the right edge do the subtraction on the other side. The loss \((d+2e)/d\) is fixed for each chosen pair.

If all positive admissible widths had a positive lower bound, one could choose one within less than that bound of the infimum. Subtraction forces this width to be the minimum. Repeated subtraction shows every admissible width is its integer multiple, contradicting irrationality. Arbitrarily small widths therefore work. Within a single width, comparing all locations to the two endpoint windows cancels the unknown center. The one-sided CDF slope and the zero endpoints yield the sharp estimate via [uniform_of_ramps](../Analysis/FZEndpointBudget.lean). The reverse implication follows by averaging a uniformly small residual and using §3.

**Open at a prescribed resonance.** The two conditions above have not been shown for the actual remainders. Frequencies comparable with \(\log T\) still contribute to a window of width \(c/\log T\). The bound for the horizontal correction through \(o((\log T)^{2/3})\) leaves those frequencies uncontrolled. A logarithmic discrepancy bound from §2 would give boundedness at the signed scale, which alone cannot imply vanishing. The one-width example in [FZCommonShift.md, §5](FZCommonShift.md) illustrates the distinction.

### Why a separate tail argument is necessary

Fix two positive widths \(u,v\). Choose \(C>1/(8\pi\alpha)\) with \(Cu,Cv\notin\mathbb Z\), and let \(m_T=\lceil CL\rceil\). Consider the comparison model with density
\[
 N(T)+Tg_\alpha(t)+2\pi m_T T A\cos(2\pi m_Tt)
\]
on a circle of length one. Here \(A>0\) is fixed with \(2\pi CA<1/(2\pi)\). This density is positive eventually by the counting asymptotic and boundedness of \(g_\alpha\). The total mass is \(N(T)\). Its signed residual is exactly \(A\sin(2\pi m_T t)\), which gives probability discrepancy \(O(1/L)\). All its nonconstant residual modes through \(L/(8\pi\alpha)\) vanish exactly. Yet for each \(c=u,v\) the amplitude of its sliding average tends to
\[
 A\,\frac{|\sin(\pi Cc)|}{\pi Cc}>0.
\]
Both extrema lie in the allowed range of starting locations for all large \(T\), so a location-independent offset cannot remove the oscillation. Quantizing at the half-integer counting levels changes each normalized primitive by at most \(1/T\). This comparison concerns what low Fourier modes and a discrepancy bound can imply for circle counts alone. It makes no claim that such counts arise from zeta zeros.

## Lean source map

| Result | Module |
| --- | --- |
| Sharp Möbius tail and growth through the strip | [FZFlatBoundary](../Analysis/FZFlatBoundary.lean) |
| Analytic row and common shift | [FZVerticalBlock](../Analysis/FZVerticalBlock.lean) |
| All height shells, discrepancy and annuli | [FZVerticalAssembly](../Analysis/FZVerticalAssembly.lean) |
| Signed taper identity and shift certificates | [FZTaperSamples](../Analysis/FZTaperSamples.lean) |
| Ordinary coefficients and integer reindexing | [FZShiftPeriodization](../Analysis/FZShiftPeriodization.lean) |
| Integer power cutoffs and three-face estimate | [FZTaperPowers](../Analysis/FZTaperPowers.lean) |
| Fixed exponents and both signs | [FZTwoTaperFujii](../Analysis/FZTwoTaperFujii.lean) |
| Weighted and horizontal Fourier terms | [FZPrimeBoxSpectrum](../Analysis/FZPrimeBoxSpectrum.lean) |
| Projection bounds for arbitrary widths | [FZBoxProjection](../Analysis/FZBoxProjection.lean) |
| Finite Gram estimate and unmarked rows | [FZPhaseGram](../Analysis/FZPhaseGram.lean) |
| Exponential marks and successive differences | [FZCoshSteps](../Analysis/FZCoshSteps.lean) |
| Exact increment expansion and joint cost | [FZHorizontalSieve](../Analysis/FZHorizontalSieve.lean) |
| Mean absolute cancellation over the exponent lattice | [FZLatticeMean](../Analysis/FZLatticeMean.lean) |
| Independent offsets and arbitrary irrational ratios | [FZCenteredWidths](../Analysis/FZCenteredWidths.lean) |
| Prescribed prime scales and remaining high frequencies | [FZPrimeBoxTail](../Analysis/FZPrimeBoxTail.lean) |

The [theorem catalog](../THEOREM_CATALOG_FZ_VERTICAL_ASSEMBLY_20261215.md) lists all declarations and open analytic inputs.
