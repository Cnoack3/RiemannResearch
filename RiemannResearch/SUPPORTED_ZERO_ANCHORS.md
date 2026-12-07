# Supported zero anchors and exact-gap deletion

Let \(D_T=N(2T)-N(T)\) count occurrence labels, with multiplicity, in \((T,2T]\). Write \(L=\log(2T)\) and \(s_T=\log(T/(2\pi))/(2\pi)\). For a nonzero unfolded gap \(u\) the signed singleton reading equals the number of ordered label pairs at physical difference \(d=u/s_T\), divided by \(D_T\). At zero one must erase exactly the self-label. Distinct tied partners remain.

## Fixed and moving roots

For every prescribed countable gap set \(S\), one countable exceptional set \(E_S\) works simultaneously for every root and partner in the dyadic sample. For any positive zero \(\rho\), every copy of \(\rho\), and every \(T\notin E_S\) with \(2\pi<T<\Im\rho\le2T\), the root has its actual real part, ordinate and prime-phase coordinates in the support of the finite occurrence law. Each of its nonzero singleton partner indicators for \(u\in S\) is zero. Generic cutoffs are dense in the admissible open interval. A fixed original zero can be sampled in these blocks only while \(T<\Im\rho\).

For every \(T\ge64\) there is a positive \(u_T\) with signed reading at least \(1/D_T\). Two disjoint eight-unit subwindows furnish the labels. For this very same \(u_T\), almost every admissible cutoff has reading zero. The size of the spike tends to zero as a lower bound, and \(u_T\) can depend on \(T\). An almost-everywhere conclusion about point evaluations cannot be extended to every cutoff by full support of the height law.

## Consecutive occurrence blocks

Discard a start whose block of \(k+1\) original labels reaches past the upper endpoint or meets an exterior occurrence. If the exterior has \(X\) labels up through \(2T\), at most \(k+(k+1)X\) starts are discarded. For the closed strip \(|\beta-1/2|\le w/L\), the repository's Ingham estimate bounds the discarded fraction by
\[
\frac{k}{D_T}+C(k+1)L^2e^{-4w/3}.
\]
At every sufficiently large real \(T\) this holds for every \(k\ge0\) and \(w\ge0\). Taking \(w=\tfrac34[\log(k+1)+2\log L+g]\) gives \(k/D_T+Ce^{-g}\). For every integer-valued \(k(T)\) with \(\log(k(T)+1)=o(L)\), choose any \(g(T)\to\infty\) with \(g(T)=o(L)\). The strip then shrinks and the retained fraction tends to one along all real cutoffs. Selberg's one-log estimate at any available exponent \(a\) gives the alternative bound \(k/D_T+C_a(k+1)e^{-aw}\) for \(0\le w\le L/2\). Classical Selberg permits \(a=1/4\). Jutila’s 1983 paper permits every fixed \(0<a<1\). Baluyot's Theorem 1.2.1 permits each fixed \(0<a<8/7\). The one-log analytic estimate is an explicit input to the Lean deduction.

Given \(S\), there exist \(T_n\to\infty\) and a centered block of \(2n+1\) actual labels at \(T_n\). Every label has \(|\beta-1/2|\le1/(n+1)\) and satisfies all the prescribed nonzero singleton tests. For a real mark \(b\), every open neighborhood of \(b\) has positive upper dyadic occurrence frequency if and only if \(b=1/2\). Each neighborhood can use a different subsequence. Requiring this property for the real part of every original zero is equivalent to RH.

## Uniform control on exceptional heights

Let \(m_t\) be the number of dyadic labels at ordinate \(t\), extended by zero, and \(Q_j=\sum_t m_t^j\). For any deletion of \(X\) labels, let \(e_t\le m_t\) be their occupancy at \(t\). For every real translation \(d\), the directed pairs lost at their first endpoint number \(A_d=\sum_t e_t m_{t+d}\). Cauchy–Schwarz and \(3ab^2\le a^3+2b^3\) give
\[
A_d^2\le X\sum_t e_t m_{t+d}^2\le XQ_3.
\]
Translation is injective, including for negative shifts. Counting the other endpoint by \(-d\) gives a uniform loss bound \(2\sqrt{XQ_3}/D_T\). The finite inequality and the deduction from the repository's cubic upper bound are checked in Lean. Independently, the repository's unconditional Cauchy row bound gives every exact ordinate fibre size at most \(C\log(2T+3)\). The finite Ingham bound therefore gives singleton deletion error \(O(L^3 e^{-4w/3})\), uniformly in all nonzero gaps at all sufficiently large real heights. At \(w=(9/4)\log L+(3/4)g\) this is \(O(e^{-g})\). This Lean theorem has no imported Fujii or Selberg moment hypothesis.

There is also a sharper paper-level estimate using all the fixed Fujii moments. For every fixed \(p>1\), Hölder on the deleted labels and weighted Young on the ordinate fibres give
\[
A_d^p\le X^{p-1}\sum_t e_t m_{t+d}^{p}
\le X^{p-1}\sum_t\frac{m_t^{p+1}+p m_{t+d}^{p+1}}{p+1}
=X^{p-1}Q_{p+1}.
\]
The sums in the last expression run over the union of the finite supports of the two translated functions. Integrating the \((p+1)\)-st short-window count moment bounds \(Q_{p+1}\ll_p D_T\). Indeed, each fibre of size \(m_t\) contributes \(m_t^{p+1}\) throughout an interval of length \(1/L\). At each integration height the sum of these contributions is bounded by the \((p+1)\)-st power of the count in that window. Two adjacent dyadic integration ranges cover the lower endpoint. Thus, uniformly in all nonzero \(u\), the loss is \(O_p((X/D_T)^{1-1/p})\). For a Selberg strip the loss is \(O_{a,p}(e^{-a(1-1/p)w})\). Consequently each fixed \(0<\lambda<8/7\) gives a uniform singleton deletion error \(O_\lambda(e^{-\lambda w})\) by choosing \(a,p\) with \(\lambda<a(1-1/p)\). Both \(p\) and \(a\) are fixed before the height threshold and the constants.

For every prescribed countable set \(S\), every fixed \(u\in S\setminus\{0\}\), and every family of retained labels with \(X/D_T\to0\), the cubic bound gives the following equivalence. The ordinary signed reading tends to zero as \(T\to\infty\) if and only if, for every \(\varepsilon>0\), there is \(T_0(u,\varepsilon)\) such that at every \(T\in E_S\) with \(T\ge T_0\), the kept pairs at exact physical difference \(u/s_T\) number less than \(\varepsilon D_T\). This remaining in-band estimate concerns the ordinates themselves. It is open. The zero-gap tie term and the pair correlation limit on intervals of positive length remain open as well.

## Sources

- [Chourasiya and Simonič, An explicit form of Ingham's zero density estimate, Corollary 1](https://arxiv.org/abs/2507.15184)
- [Simonič, Explicit zero density estimate for the Riemann zeta-function near the critical line, J. Math. Anal. Appl. 491 (2020), 124303](https://doi.org/10.1016/j.jmaa.2020.124303)
- Jutila, Zeros of the zeta-function near the critical line, Studies in Pure Mathematics, Birkhäuser (1983), pp. 385–394.
- [Baluyot, On the Zeros of Riemann's Zeta-function, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)
- [Arias de Reyna and Rodgers, On convergence of points to limiting processes, Corollary 35, using Fujii's estimate](https://arxiv.org/html/2311.13441v2#S5.SS3)
