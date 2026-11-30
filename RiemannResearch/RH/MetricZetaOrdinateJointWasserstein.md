# Metric joint Wasserstein laws for zeta ordinates

Fix a positive dimension \(d\) and write \(z_{\boldsymbol\alpha}(\gamma)=(\{\alpha_j\gamma\})_{j=1}^d\). Give \(\mathbb T^d\) the sum of unit-period geodesic distances, and let \(m_d\) be Haar probability. For \(t>0\), denote the cumulative angular probability measure on \(0<\gamma\le t\) by \(\nu_{\boldsymbol\alpha,t}\), counting every nontrivial zero occurrence. Define the dyadic law using \(t<\gamma\le2t\) and its own count \(N(2t)-N(t)\). Both use the actual ordinates.

With \(L_t=\log t\), set
\[
 R_{d,\varepsilon}(t)=
 \begin{cases}
 t^{-1/2} L_t^{1/2}(\log L_t)^{1/2+\varepsilon},&d=1,2,\\
 t^{-1/d}(\log L_t)^{(1+\varepsilon)/d},&d\ge3 .
 \end{cases}
\]
**Angular theorem.** For almost every \(\boldsymbol\alpha\in\mathbb R^d\), simultaneously for every \(\varepsilon>0\) and all large real \(t\), the Wasserstein-one distances of the cumulative and dyadic angular probabilities to \(m_d\) are \(O_{\boldsymbol\alpha,d,\varepsilon}(R_{d,\varepsilon}(t))\).

**Full dyadic theorem.** Sample a zero occurrence \(\rho=\beta+i\gamma\) uniformly on \(U<\gamma\le2U\). Write \(s=(\gamma-U)/U\), \(m_U=\mathbb E|\beta-1/2|\), and \(\mu_{\boldsymbol\alpha,U}=\mathcal L(\beta,s,z_{\boldsymbol\alpha}(\gamma))\). Use the sum metric in these coordinates, uniform probability \(ds\) on \([0,1]\), and the target \(\Lambda=\delta_{1/2}\otimes ds\otimes m_d\). For almost every scale vector,
\[
 W_1(\mu_{\boldsymbol\alpha,U},\Lambda)
 = m_U+\frac{3/4-\log2}{\log U-\log(2\pi)+2\log2-1}
   + O_{\boldsymbol\alpha,d,\varepsilon}\!\left(\sqrt{R_{d,\varepsilon}(U)}\right).
 \tag{1}
\]
The remainder in (1) decays faster than every fixed inverse power of \(\log U\). In particular \((\log U)(W_1-m_U)\to3/4-\log2\). Selberg's zero-density bound gives \(m_U\ll1/\log U\). Thus the full joint distance has order exactly \(1/\log U\) for almost every vector. The angular theorem and (1) quantify an almost-everywhere set of vectors. A specified vector of prime logarithms requires its own arithmetic estimates. The earlier investigation computes additional lower-bound terms for those angular marginals. [Established coordinate conventions and exact horizontal-cost identity](../WASSERSTEIN_DYADIC_FIRST_MOMENTS_20261125.md)

## Fourier estimates for vectors

Let \(K\subset\mathbb R^d\) be a fixed bounded box, \(T\) large, and \(L=\log T\). For \(h\in\mathbb Z^d\setminus\{0\}\), write \(k=\|h\|_\infty\) and
\[
 A_h(t,\boldsymbol\alpha)=\sum_{0<\gamma\le t}e\!\left(\gamma\langle h,\boldsymbol\alpha\rangle\right),
 \qquad e(x)=\exp(2\pi i x).
\]
Slice the box along a coordinate \(j\) with \(|h_j|=k\), holding the other coordinates fixed. Their contribution is a coefficient of modulus one on each ordinate. The weighted maximal estimate (5) from the [interval discrepancy argument](MetricZetaOrdinateIntervalDiscrepancy.md) gives
\[
 \int_K\sup_{0\le t\le2T}|A_h(t,\boldsymbol\alpha)|^2\,d\boldsymbol\alpha
   \ll_K TL(1+L/k). \tag{2}
\]
For \(h_j<0\), reflect the \(j\)-th interval. Fubini gives the same constant uniformly in all the other coordinates. Estimate (2) uses Fujii's unconditional microscopic zero-count moment and the real-line Carleson maximal theorem.

## From Fourier sums to transport

For \(H\ge2\) an integer, use the unit-period Fejér kernel \(F_H(x)=H^{-1}|\sum_{j=0}^{H-1}e(jx)|^2\). The positive Jackson kernel \(J_H=F_H^2/\int F_H^2\) has total mass one and degree at most \(2(H-1)\). The Fourier coefficients of \(F_H\) yield \(\int F_H^2\asymp H\) by Parseval. With \(\|x\|\) the circle distance to zero, \(F_H\ll\min(H,1/(H\|x\|^2))\), and integration on either side of \(1/H\) gives \(\int\|x\|J_H(x)\,dx\ll1/H\). Convolving a 1-Lipschitz \(f\) with \(J_H^{\otimes d}\) changes \(f\) in supremum norm by \(O_d(1/H)\) and multiplies each Fourier coefficient by a scalar of modulus at most one.

Parseval on coordinate difference quotients and Fatou give
\(\sum_h |h_j|^2|\widehat f(h)|^2\le (2\pi)^{-2}\) for each coordinate. Indeed the \(L^2\) norm of \([f(x+\tau e_j)-f(x)]/\tau\) is at most one. Summing over \(j\) bounds the Fourier energy weighted by \(\|h\|_\infty^2\). The Lipschitz duality for transport on compact metric spaces, followed by Cauchy–Schwarz, now gives, for every probability measure \(\nu\),
\[
 W_1(\nu,m_d)\le C_d/H+
 C_d\left(\sum_{0<\|h\|_\infty\le2H}\frac{|\widehat\nu(h)|^2}{\|h\|_\infty^2}\right)^{1/2}. \tag{3}
\]
The first term follows from the first absolute moment of the positive kernel.

For \(T\le t\le2T\), \(N(t)\asymp TL\). By (2) the \(L^2(K)\) second moment of the supremum of the second term of (3) with \(\nu=\nu_{\boldsymbol\alpha,t}\) is bounded by
\[
 \frac{C_{K,d}}{TL}
    \sum_{1\le k\le2H} k^{d-3}(1+L/k). \tag{4}
\]
Here \(\#\{h:\|h\|_\infty=k\}\ll_d k^{d-1}\). For \(d=1\) the sum is \(O(1+L)\). For \(d=2\) it is \(O(\log(2H)+L)\). For \(d=3\) it is \(O(H+L\log(2H))\), and for \(d\ge4\) it is \(O_d(H^{d-2}+LH^{d-3})\).

For \(d=1,2\) take \(H=\lfloor T\rfloor\), so (4) is \(O_{K,d}(1/T)\). At \(T=2^j\) the measure of scales that exceed a sufficiently large constant times \(R_{d,\varepsilon}(T)\) anywhere in the dyadic height window is \(O_{K,d,\varepsilon}(1/[j(\log j)^{1+2\varepsilon}])\).

For \(d\ge3\), put \(R=R_{d,\varepsilon}(T)\) and choose \(H=\lceil 2C_d/R\rceil+2\), so the deterministic summand in (3) is at most \(R/2\). Then \(H\) grows faster than any fixed power of \(L\), and the sum in (4) is \(O_d(H^{d-2})\), including when \(d=3\). Chebyshev makes the exceptional measure \(O_{K,d}(1/[TL R^d])=O_{K,d}(1/[L(\log L)^{1+\varepsilon}])\). Borel–Cantelli on dyadic heights proves the all-height cumulative theorem. Taking a countable exhaustion in \(K\) and countably many positive \(\varepsilon\) decreasing to zero produces a single full-measure set. Subtract the cumulative Lipschitz-test discrepancies at \(t\) and \(2t\) and use \(N(2t)-N(t)\asymp t\log t\) to obtain the dyadic angular theorem.

For \(d\ge2\) the exponent \(1/d\) of the number of observations is best possible up to subpowers. Indeed, for any probability on at most \(M\) points, the union of \(M\) geodesic balls of radius \(c_d M^{-1/d}\) has Haar measure at most \(1/2\) for sufficiently small \(c_d>0\). At least half of the Haar mass must travel that radius. Taking \(M\asymp t\log t\) yields the stated obstruction.

## Height, angular dependence and horizontal displacement

Let \(\eta_U=\mathcal L(s,z_{\boldsymbol\alpha})\) and \(\eta_U^s=\mathcal L(s)\). For a 1-Lipschitz test on \([0,1]\times\mathbb T^d\), freeze \(s\) at the left endpoint in each of \(B\) equal height bins. The approximation for either \(\eta_U\) or \(\eta_U^s\otimes m_d\) costs at most \(1/B\). In every bin, the difference between the raw angular sum of the frozen test and its count times Haar average is the difference of two cumulative centered sums. The endpoints are in \([U,2U]\), so the angular theorem bounds the absolute error by \(O_{\boldsymbol\alpha,d,\varepsilon}(N(2U)\,R_{d,\varepsilon}(U))\), uniformly in the bin and the frozen test. On summing bins and dividing by \(N(2U)-N(U)\), this proves
\[
 W_1(\eta_U,\eta_U^s\otimes m_d)\ll_{\boldsymbol\alpha,d,\varepsilon}
        B^{-1}+B R_{d,\varepsilon}(U).
\]
Choose \(B\asymp R_{d,\varepsilon}(U)^{-1/2}\). The product transport distance from \(\eta_U^s\otimes m_d\) to \(ds\otimes m_d\) is exactly \(W_1(\eta_U^s,ds)\), by taking identical angles in the coupling and by the reverse inequality from height projection.

Write \(L_0=\log(U/2\pi)\), \(M_0=2\log2-1=\int_0^1\log(1+x)\,dx\). On \([0,1]\), normalize the increasing smooth density \(p_U(s)=(L_0+\log(1+s))/(L_0+M_0)\). The Riemann–von Mangoldt formula gives a uniform \(O(1/U)\) difference between the CDF of the empirical relative-height measure and that of \(p_U(s)\,ds\). In fact the numerator count on \((U,U(1+s)]\) in the smooth approximation is \(U(2\pi)^{-1}(sL_0+\int_0^s\log(1+x)\,dx)\), with \(O(\log U)\) error. The same error holds at \(s=1\). The denominator there is \(\asymp U\log U\). The one-dimensional CDF formula gives \(W_1(\eta_U^s,p_U(s)\,ds)=O(1/U)\). Since \(p_U\) is increasing, its CDF is at most the uniform CDF; the distance to uniform is the difference of their means, namely
\[
 W_1(p_U(s)\,ds,ds)
     =\frac{\int_0^1(s-1/2)\log(1+s)\,ds}{L_0+M_0}
     =\frac{3/4-\log2}{L_0+M_0}. \tag{5}
\]

Every coupling of the full law with \(\delta_{1/2}\otimes ds\otimes m_d\) pays precisely \(m_U\) in its first coordinate, and any coupling of \(\eta_U\) lifts by using the conditional law of \(\beta\) given the finite observed pair \((s,z)\). Thus \(W_1(\mu_{\boldsymbol\alpha,U},\Lambda)=m_U+W_1(\eta_U,ds\otimes m_d)\). Equations (4)–(5) and the bin approximation prove (1). Finally Selberg's uniform estimate on \(\frac12\le\sigma\le1\) gives
\(N(\frac12+v,2U)\ll U(\log U)e^{-v\log(2U)/4}\).
Integrating \(0\le v\le1/2\) bounds the total positive horizontal displacement by \(O(U)\). Reflection \(\rho\mapsto1-\bar\rho\) at the same height gives the same bound on the negative side. The dyadic count is \(\asymp U\log U\), establishing \(m_U\ll1/\log U\). [Selberg's estimate as stated by Simonič](https://arxiv.org/abs/1910.08274)

These are analytical consequences of the sources and estimates in the two metric notes. Their generic-vector quantifier is essential to both the angular rates and the equality in (1).
