# Metric interval discrepancy of zeta ordinates

Let \(\gamma\) range over positive imaginary parts of all nontrivial zeros of the Riemann zeta function, with multiplicity. Let \(N(t)=\#\{0<\gamma\le t\}\), and let \(\mathbb T=\mathbb R/\mathbb Z\) carry probability Haar measure. For a scale \(\alpha\) and an interval \(I\subset\mathbb T\), write
\[
 C_\alpha(t,I)=\sum_{0<\gamma\le t}\mathbf 1_I(\{\alpha\gamma\})-|I|N(t),
 \qquad D_\alpha(t)=N(t)^{-1}\sup_I |C_\alpha(t,I)|.
\]
The supremum over all intervals also bounds the star discrepancy. Write \(L=\log T\) for \(T\) sufficiently large.

**Theorem.** For every compact interval \(K\subset\mathbb R\),
\[
 \int_K \sup_{\substack{T\le t\le 2T\\I\subset\mathbb T}}
                  |C_\alpha(t,I)|^2\,d\alpha\ \ll_K T L^3. \tag{1}
\]
For Lebesgue-almost every fixed \(\alpha>0\), simultaneously for every \(\varepsilon>0\) and all sufficiently large real \(t\),
\[
 D_\alpha(t)\ll_{\alpha,\varepsilon}
       \frac{\log t}{\sqrt t}\,(\log\log t)^{1/2+\varepsilon}. \tag{2}
\]
In particular, \(\sup_I |C_\alpha(t,I)|/t\to0\) at these scales. The Ford–Zaharescu bias density \(g_\alpha\) is zero outside the countable set of positive rational multiples of \(\log p/(2\pi)\). After omitting that set, (2) proves the signed interval formula in Ford–Soundararajan–Zaharescu Conjecture 1 simultaneously for all intervals at almost every scale. The metric argument leaves the prescribed-scale and resonant cases open. [Ford, Soundararajan and Zaharescu, §1](https://arxiv.org/abs/0805.2745)

## Microscopic pair counts with multiplicity

Let \(\delta=1/L\). Fujii's unconditional increment estimate gives \(\int_0^{2T+2}|S(v+2\delta)-S(v)|^2\,dv\ll T\), since the length times the local logarithm stays bounded. Here \(S(v)\) denotes the argument term in the Riemann–von Mangoldt formula, and endpoint averaging at zero heights has no effect on an integral in \(v\). The increment of the smooth main term on an interval of length \(2\delta\) above height 2 is \(O(1)\). The bounded initial height range contributes \(O(1)\). Thus
\[
 \int_0^{2T+2} [N(v+2\delta)-N(v)]^2\,dv\ll T.
 \tag{3}
\]
This input holds for the complete zero count. [Goldston, Lee, Schettler and Suriajaya, Proposition 2, equation (5.6)](https://arxiv.org/pdf/2503.15449#page=4)

Put \(n_j=\#\{\gamma\in(j\delta,(j+1)\delta]:0<\gamma\le2T\}\) for all integers \(j\). For \((j-1)\delta\le v<j\delta\), the interval \((v,v+2\delta]\) contains the \(j\)-th bin. The first bin has zero mass for large \(T\) since the positive ordinates have a positive minimum. Consequently \(\delta\sum_j n_j^2\ll T\) by (3). For each integral shift \(k\), Cauchy–Schwarz gives \(\sum_j n_j n_{j+k}\le\sum_j n_j^2\). It follows that for every \(b\ge0\) the ordered pair count satisfies
\[
 \sum_{\substack{0<\gamma,\gamma'\le2T\\|\gamma-\gamma'|\le b}}1
       \ll T L(1+bL). \tag{4}
\]
Indeed, the two bin indices differ by at most \(1+b/\delta\). This covers the diagonal and all repeated ordinates.

## Maximal Fourier sums on a compact set of scales

Write \(e(x)=\exp(2\pi i x)\). For each integer \(h\ge1\), let
\(A_h(t,\alpha)=\sum_{0<\gamma\le t}e(h\alpha\gamma)\).
The following bound is uniform in \(h\):
\[
 \left\|\sup_{0\le t\le2T}|A_h(t,\alpha)|\right\|_{L^2(K)}
       \ll_K \sqrt{TL(1+L/h)}. \tag{5}
\]
Choose a nonnegative bump \(\psi\in C_c^\infty([-r,r])\) of integral one. By choosing its support sufficiently small depending on \(K\), its inverse transform \(\check\psi(\alpha)=\int\psi(\xi)e(\alpha\xi)\,d\xi\) has modulus at least \(1/2\) on \(K\). Put
\[
 G_h(\xi)=\sum_{0<\gamma\le2T}\psi(\xi-h\gamma).
\]
Two summands overlap only when \(|\gamma-\gamma'|\le2r/h\). Their \(L^2\) inner product has modulus at most \(\|\psi\|_2^2\). Therefore \(\|G_h\|_2^2\ll_K TL(1+L/h)\) by (4).

The real-line Carleson maximal Fourier integral theorem gives
\[
 \left\|\sup_a\left|\int_{-\infty}^{a}G_h(\xi)e(\alpha\xi)\,d\xi\right|
 \right\|_{L^2(\mathbb R)}\ll\|G_h\|_2 .
\]
This is also a consequence of the variation estimate with \(p=2,r_{\rm var}=3\). [Oberlin, Seeger, Tao, Thiele and Wright, Theorem 1.2](https://doi.org/10.4171/JEMS/307)

For \(a=ht\) this truncated integral differs from \(\check\psi(\alpha)A_h(t,\alpha)\) by at most the number of ordinates in \([t-r/h,t+r/h]\). Each partially cut bump contributes at most one to the absolute error. The Riemann–von Mangoldt count gives \(N(v+1)-N(v)\ll\log(2+v)\), hence the error is \(O_K(L)\) uniformly in \(t\le2T\), including at an ordinate. Since \(L^2\ll TL\), division by \(\check\psi\) proves (5). If the summands are multiplied by arbitrary fixed coefficients of modulus at most one, the same proof gives (5), including its uniform constant.

## Intervals and all heights

At each \(t\), Erdős–Turán bounds \(\sup_I|C_\alpha(t,I)|\) by a constant times
\[
 N(t)/(H+1)+\sum_{h=1}^H |A_h(t,\alpha)|/h.
\]
This concerns half-open intervals. Other endpoint conventions follow by one-sided approximation for the finite counting measure and the continuous Haar measure. The height supremum is measurable since only finitely many different prefixes occur, and the interval supremum can be taken over rational endpoints by approximation. [Erdős–Turán inequality, Kuipers and Niederreiter, *Uniform Distribution of Sequences*, Ch. 2, Thm. 2.5](https://mathworld.wolfram.com/Erdos-TuranDiscrepancyBound.html)

Take \(H=\lfloor T\rfloor\). Apply Minkowski's inequality after taking the supremum in \(T\le t\le2T\). In (5) the weighted sum of the factors \(\sqrt{1+L/h}\) is \(O(\log H+\sqrt L\sum_{h\ge1}h^{-3/2})=O(L)\). Also \(N(2T)/H\ll L\). The resulting \(L^2(K)\) bound is \(O_K(\sqrt{TL}\,L)\), proving (1).

For \(T=2^j\), (1) and Chebyshev imply that the set where the supremum exceeds \(\sqrt T L^2(\log L)^{1/2+\varepsilon}\) has measure \(O_K(1/[j(\log j)^{1+2\varepsilon}])\). These measures are summable. Borel–Cantelli and \(N(t)\asymp T L\) for \(T\le t\le2T\) prove (2). Taking a countable compact exhaustion and a countable sequence \(\varepsilon\downarrow0\) gives a single full-measure set. The same bound applies to the empirical probability measure of \(t<\gamma\le2t\), by subtracting the cumulative discrepancies at the two heights and using \(N(2t)-N(t)\asymp t\log t\).

Theorem (1) also gives an effective exceptional-set estimate at each dyadic window. For \(\eta>0\), the measure of scales in \(K\) with \(\sup_{T\le t\le2T,I}|C_\alpha(t,I)|>\eta T\) is \(O_K(L^3/(\eta^2T))\). The input and proof in this note are analytic derivations from the cited theorems.
