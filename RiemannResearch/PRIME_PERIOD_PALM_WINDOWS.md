# Local trace of the legal prime-period feature

Let \(p=N+1\) be prime and write \(L=\log p\). In the chart \(t=c+2\pi x/L\), let \(U_{p,c}(x)\) denote the real diagonal of the reduced auxiliary residue-class kernel. Let \(\phi_p(c,x)\) denote the normalized legal full-divisor feature. The subtraction in the trace theorem is \(U_{p,c}-|\phi_p(c,\cdot)|^2\). The second term is the ordinary one-feature density, before any Palm subtraction.

## Fixed windows

For every fixed real center and every bounded Lebesgue-measurable window \(W\),
\[
  \int_W U_{p,c}(x)\,dx-\int_W |\phi_p(c,x)|^2\,dx
  \longrightarrow \int_W [1-\operatorname{sinc}^2(\pi x)]\,dx,
  \qquad \operatorname{sinc}(z)=\sin(z)/z.
\]
The constant at zero is defined by continuity. The interval from zero to three gives exactly the target `sineGapMass 3`, which strictly exceeds \(5/2\). Indeed, the integral of the squared sinc on the positive half-line is \(1/2\) and its integral from 3 to 4 is positive.

Below the modulus the norm summand is \(p^{-2}n/(n+1)\ge 1/(2p^2)\). There are \(p-1\ge p/2\) such terms, so the finite sum gives \(\|g_p\|^2\ge 1/(4p)\), even for nonprime periods of length at least two. At \(s=1/2+it\), the exact prime-period density is
\[
 |\phi_p(c,x)|^2=
 \frac{|p^{-1}-p^{-s}|^2}{\|g_p\|^2}
 \frac{|\zeta(s)/s|^2}{L}
 \le \frac{16}{L}|\zeta(s)/s|^2.
\]
The project half-plane estimate gives \(|\zeta(s)/s|\le7\). Thus \(\int_W|\phi_p(c,x)|^2 dx\le784|W|/L\), uniformly in the center, on any measurable set of finite Lebesgue measure. The whole-line mass is exactly one for every prime and every center.

A finite sum of continuous normalized progression features represents the unfolded auxiliary kernel. The progression tails converge uniformly after division by the critical Mellin coordinate, by the summable bound \((k+1)^{-3/2}\). The Schur diagonal is between zero and the unreduced diagonal by Cauchy–Schwarz. At a zero origin denominator all origin features vanish. Lean defines division by zero to be zero, giving back the unreduced diagonal. A probabilistic reduced Palm law at a point of zero intensity is not inferred.

## Moving centers

The legal mass bound holds for all center schedules. The auxiliary chart has two different rigorous regimes. If \((1+|c|)/L\to0\), the repository microscopic Gram estimate gives the unit-intensity auxiliary Palm diagonal and the full eventual lower threshold on every fixed interval. If \(N\le c\le2N\) eventually, the cutoff-band estimate with cutoff \(N\) bounds the auxiliary diagonal on a bounded offset window by \([2(1+\mathrm{criticalTailMass})^2+43]/L\). Both interval traces tend to zero. In particular the fixed-center deficit does not persist for \(c=p\).

The Lean modules are [the legal feature](RH/ParetoPrimeFeatureEscape.lean), [the fixed-window trace](RH/ParetoPrimePalmWindow.lean), and [the moving-center estimates](RH/ParetoPrimePalmMovingCenter.lean).

## What actual zeros would require

The legal full-divisor stage along prime periods has rank one. In this normalization it cannot approximate the auxiliary sine Palm trace on a fixed interval of positive length. Its two-point determinants also vanish identically. This rules out direct reconstruction along those stages and leaves growing-rank dictionaries and other arithmetic comparisons open.

At order two, [`positiveGapPCC_iff_rationalPalmDiagonalDeficit`](RH/ParetoResiduePalmSineLimit.lean) requires the multiplicity-weighted signed observable for actual zero occurrences to satisfy
\[
 \operatorname{sampledArgumentIncrement}(T,q)\to
 \operatorname{sineGapMass}(q)-q
 =-\int_0^q \operatorname{sinc}^2(\pi x)\,dx
 \quad (q\in\mathbb Q_{>0}).
\]
This is the signed arithmetic comparison equivalent to the repository's positive-gap pair-correlation conjecture. The equivalent prime-side test [`positiveGapPCC_iff_primeProbeTrace`](Analysis/MontgomeryPrimeProbeEnergy.lean) asks for \(\operatorname{sampledArgumentIncrement}(T,q)+\operatorname{primeProbeEnergy}(T,q)\to0\). The finite deterministic auxiliary kernel supplies the target. Full ordinate GUE would require, for example, the actual joint indexed spacing laws for every finite block in [Arias de Reyna and Rodgers](https://arxiv.org/abs/2311.13441). These statements by themselves do not establish that each real part is one half.

## A further calculation for intermediate center scales

The following calculation gives the band retained at intermediate heights. Its general asymptotic is a paper derivation and is outside the Lean declarations above.

Write \(T=c\) and \(t_x=T+2\pi x/L\). Fix \(0\le B<\infty\) and \(|x|,|y|\le B\). Write \(t=t_x, u=t_y, v=t-u\), \(s_t=1/2+it\), and \(H=\max(1,|T|)\). All subsequent error constants can depend on \(B\), uniformly in \(p\ge 2\) and \(T\). The quantity \(|s_t|\) is bounded above and below by positive constants times \(H\). For the lower bound use \(|t|\ge |T|/2\) once \(|T|\ge 4\pi B/\log 2\), and use \(|s_t|\ge1/2\) otherwise.

The [frequency-kernel identity](https://github.com/Cnoack3/RiemannResearch/blob/455eab1a6d13f843634cdf2bb176b6d3e3895d1a/RiemannResearch/RH/ParetoResidueFrequencyKernel.lean) gives \(L K_p(T;x,y)=\mathrm{classCrossSum}(t,u,N)/(s_t\overline{s_u})\). By [`classCrossSum_firstPeriod_bound`](https://github.com/Cnoack3/RiemannResearch/blob/455eab1a6d13f843634cdf2bb176b6d3e3895d1a/RiemannResearch/RH/ParetoResidueCriticalGram.lean), this differs by at most \(2(1+\mathrm{criticalTailMass})^2\) from \(\sum_{m=1}^{p-1}D_m\), where
\[
 D_m=\frac{m(m+1)}{s_t\overline{s_u}}
 [m^{-s_t}-(m+1)^{-s_t}]
 \overline{[m^{-s_u}-(m+1)^{-s_u}]}.
\]

For \(m\le H\), the absolute value of each bracket is at most \(2/\sqrt m\). Thus \(|D_m|\le4(m+1)/(|s_t||s_u|)\), and the sum of these terms is \(O_B(1)\). For \(m>H\), the first-cell identity in the proof of [`classCrossSum_sub_phaseSum_le`](https://github.com/Cnoack3/RiemannResearch/blob/455eab1a6d13f843634cdf2bb176b6d3e3895d1a/RiemannResearch/RH/ParetoResidueCriticalGramRate.lean) and `crossSlope_sub_le` in the same file give
\[
 |D_m-m^{-1-iv}|\le(1+|s_t+1|+|s_u+1|)m^{-2}.
\]
The total error on \(m>H\) is \(O_B(1)\), since \(\sum_{m>H}m^{-2}\ll H^{-1}\).

Set \(h=\min(p,H)\). The remaining sum differs from \(\int_h^p z^{-1-iv}\,dz\) by \(O_B(1)\). Indeed, on a unit cell starting at \(m\ge 1\) the derivative is bounded by \((1+|v|)m^{-2}\), with \(|v|\le4\pi B/\log 2\). Adjusting the lower endpoint to the first integer strictly above \(H\) costs at most one, and both expressions vanish when \(H\ge p\). Substituting \(w=\log z/L\) now gives the uniform estimate
\[
 K_p(T;x,y)=\int_{a_p}^1 e^{-2\pi i(x-y)w}\,dw+O_B(1/L),
 \qquad a_p=\min(1,\log H/L).
\]

If \(p\to\infty\) and \(a_p\to a<1\), put \(b=1-a\). The diagonal at the origin tends to \(b>0\), so the reduced Palm subtraction is continuous for all sufficiently large periods. Uniformly on compact intervals its diagonal tends to
\[
 b\bigl[1-\operatorname{sinc}^2(\pi b x)\bigr],
 \qquad \operatorname{sinc}(z)=\sin(z)/z.
\]
This follows by integrating the exponential on \([a,1]\) and dividing the squared modulus of its off-diagonal entry by \(b\). For \(a=1\), the unreduced diagonal tends uniformly to zero. Positivity and Cauchy–Schwarz put the reduced diagonal between zero and the unreduced diagonal, including the totalized zero-denominator case. Thus the reduced trace also vanishes.

When \(\log(1+|c|)=o(\log p)\), the calculation gives unit limiting intensity. If \(c=T\to\infty\) and \(\log p/\log T\to A>0\), it gives intensity \(\max(0,1-1/A)\) in the existing chart. All these limits describe the auxiliary residue-class kernel.
