# Hausdorff bounds for exceptional circle scales of the actual zeta ordinates

Use every nontrivial zeta-zero occurrence, with its analytic multiplicity. For an arbitrary half-open circle arc \(I\), set
\[
 E(t,\alpha,I)=\#\{0<\gamma\le t:\{\alpha\gamma\}\in I\}-N(t)|I|,\qquad
 D_{\rm raw}(t,\alpha)=\sup_I|E(t,\alpha,I)|.
\]
For \(1/2<\theta\le1\), let \(B_\theta\) consist of the positive scales where \(D_{\rm raw}(t,\alpha)/t^\theta\) fails to tend to zero through all real heights \(t\). Then
\[
 \dim_{\rm H}B_\theta\le \frac{3(1-\theta)}{2-\theta}.
 \tag{1}
\]
In particular, outside one set of Hausdorff dimension zero, every positive scale admits some \(\delta(\alpha)>0\) with \(D_{\rm raw}(t,\alpha)=o_\alpha(t^{1-\delta(\alpha)})\). Dividing by \(N(t)\asymp t\log t\) gives the same power saving for normalized discrepancy with an extra factor \(1/\log t\).

The Ford–Zaharescu density \(g_\alpha\) vanishes outside the countable set \(\alpha=a\log p/(2\pi q)\) with \(p\) prime and \(a,q\) positive integers. Adjoining those scales to the dimension-zero exceptional set, the uniform signed interval prediction
\[
 \sup_I \left|E(t,\alpha,I)/t-\int_Ig_\alpha(x)\,dx\right|\longrightarrow0
\]
follows for each remaining scale. The theorem gives neither the predicted nonzero bias at a prescribed prime resonance nor a guarantee for an arbitrarily specified nonresonant scale. [Ford, Soundararajan and Zaharescu, Conjecture 1 and Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/fsz.pdf)

## From maximal modes to a cover

Fix a bounded closed interval \(K\) of scales and write \(K^+\) for its enlargement by one at each end. Put \(U=2^j\), \(L=\log U\), \(e(v)=e^{2\pi i v}\), and
\[
 A_h(u,\alpha)=\sum_{0<\gamma\le u} e(h\alpha\gamma),\qquad
 G_H(\alpha)=\sum_{h=1}^{H}h^{-1}\max_{0\le u\le2U}|A_h(u,\alpha)|.
\]
All maxima are over a finite collection of actual cutoff sums. The analytic maximal-moment estimate
\[
 \int_{K^+}\max_{0\le u\le2U}|A_h(u,\alpha)|^2\,d\alpha
 \ll_{K^+} UL(1+L/h)
\]
holds uniformly over integers \(h\ge1\). It uses the real-line Carleson–Hunt inequality and unconditional microscopic zero clustering. Minkowski and the sums of \(h^{-1}\) and \(h^{-3/2}\) give
\[
 \int_{K^+}G_H^2\ll_K UL\bigl(\log(2H)+\sqrt L\bigr)^2 .
 \tag{2}
\]
[Proof and primary inputs for the maximal-moment estimate](MetricZetaOrdinateIntervalDiscrepancy.md)

Fix \(\varepsilon>0\). In the dyadic height window choose \(H=\lceil C_\varepsilon U^{1-\theta}L\rceil\), where \(C_\varepsilon\) makes the Erdős–Turán truncation term at most \(\varepsilon U^\theta/2\) throughout \([U,2U]\). This is possible since \(N(2U)\ll UL\). If \(D_{\rm raw}(u,\alpha)>\varepsilon U^\theta\) for any height in this window, the unnormalized Erdős–Turán inequality for all arcs yields \(G_H(\alpha)>c\varepsilon U^\theta\) with an absolute \(c>0\). Denote the latter set inside \(K\) by \(S_U\).

Set \(R=2HU\). Take a fixed Schwartz function \(\psi\) whose Fourier transform in the \(e(v)\) convention equals one on \([-1,1]\). Write \(K_R(v)=R\psi(Rv)\). For each \(h\le H\) and each \(u\le2U\), every frequency \(h\gamma\) in \(A_h(u,\cdot)\) belongs to \([0,R]\). Consequently convolution with \(K_R\) reproduces that entire cutoff sum, as follows by integrating each individual exponential. Taking absolute values, the finite maximum in \(u\), and the sum in \(h\), and then applying weighted Cauchy–Schwarz, gives pointwise
\[
 G_H(\alpha)\le (|K_R|*G_H)(\alpha),\qquad
 G_H(\alpha)^2\le\|\psi\|_1 (|K_R|*G_H^2)(\alpha).
 \tag{3}
\]
This use of the positive absolute kernel permits the height maximizing a cutoff sum to depend on the point and the mode.

Choose a maximal \(1/R\)-separated collection \(\alpha_1,\dots,\alpha_m\) in \(S_U\); if \(S_U\) is empty take \(m=0\). Balls of radius \(1/R\) about those points cover \(S_U\), and \(m\ll_K R\). For every \(v\),
\(\sum_i|K_R(\alpha_i-v)|\ll R\): partition the real line into cells of length \(1/R\) and sum the Schwartz decay, using at most a bounded number of centers per cell. Hence the part of (3) integrated over \(v\in K^+\) costs \(O(R\int_{K^+}G_H^2)\) after summing in \(i\). On the complement, \(|\alpha_i-v|\ge1\), so the integral of \(|K_R(\alpha_i-\cdot)|\) is \(O_A(R^{1-A})\) for any fixed \(A>1\). The global elementary bound \(G_H(v)\ll UL\log(2H)\) makes the total far contribution \(O_K(R^{2-A}U^2L^2\log^2(2H))=o(1)\), for example with \(A=7\). We obtain
\[
 m(c\varepsilon U^\theta)^2
 \le \sum_i G_H(\alpha_i)^2
 \ll_K RUL\bigl(\log(2H)+\sqrt L\bigr)^2+o(1).
 \tag{4}
\]

For fixed \(\theta,\varepsilon\), \(R\asymp_\varepsilon U^{2-\theta}L\), so (4) covers every bad dyadic window by \(O_{K,\theta,\varepsilon}(U^{3(1-\theta)}L^4)\) balls of radius \(O_\varepsilon(U^{-(2-\theta)}/L)\). For \(s>3(1-\theta)/(2-\theta)\), the sum of the \(s\)-powers of their diameters over dyadic \(U\) converges and its tail tends to zero. Thus the corresponding limsup has zero \(s\)-dimensional Hausdorff measure. If the normalized raw error fails to tend to zero at some scale, there is a rational positive \(\varepsilon\) and arbitrarily large heights with \(D_{\rm raw}(t,\alpha)>\varepsilon t^\theta\). These produce infinitely many of the covered windows. Countable unions over rational \(\varepsilon>0\) and bounded \(K\) prove (1). The power-saving conclusion follows by taking the intersection of \(B_{1-1/n}\), \(n=3,4,\ldots\); its dimension is bounded by the infimum of (1), namely zero.

At \(\theta=1\), \(H\asymp_\varepsilon L\) and (2) gives \(O_K(UL^2)\). Equation (4) sharpens the covering cardinality to \(O_{K,\varepsilon}(L^3)\) and the radius to \(O_\varepsilon(1/(UL))\). For each \(s>4\), the gauge \(r\mapsto(\log(1/r))^{-s}\) has summable covering cost on dyadic heights, bounded by a constant times \(\sum_j j^{3-s}\). Thus \(B_1\) also has zero Hausdorff measure for every such logarithmic gauge. The power-saving intersection above has dimension zero; the logarithmic-gauge assertion here applies to \(B_1\).

This is an analytic deduction. The separate Lean development checks the almost-everywhere Borel–Cantelli transfer for a supplied maximal second moment. The bandlimited sampling and Hausdorff cover in this note are analytic proofs.
