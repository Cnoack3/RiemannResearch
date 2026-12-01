# The horizontal correction at integer and prime bases

Let \(L=\log T\), let
\[
 w=\frac{1}{48.0718\,L^{2/3}(\log L)^{1/3}},\qquad
 U=\frac{2L-h(T)}{1-2w},
\]
where \(h(T)\to\infty\) and \(h(T)=o(wL)\). For every nontrivial zeta zero occurrence \(\rho=\beta+i\gamma\) at \(0<\gamma\le T\), put \(d_\rho=|\beta-1/2|\). Define the sharp-height sums
\[
 P_T(u)=\sum_\rho e^{iu\gamma},\qquad
 Z_T(u)=\sum_\rho e^{u(\rho-1/2)},\qquad
 D_T(u)=Z_T(u)-P_T(u).
\]
Reflection preserves both the ordinate and analytic multiplicity. It gives the exact identity
\[
 D_T(u)=\sum_\rho e^{iu\gamma}\big(\cosh(u d_\rho)-1\big).
\]
The normalization below is the physical height \(T\).

**Theorem.** Fix \(\varepsilon>0\) and \(0<\delta<24500/56947=0.4302245947\ldots\). For all sufficiently large real \(T\), uniformly for real \(X\) with \(T\le X\) and \(\log(2X)\le U\), let \(B_X\) denote either the integers or the primes in \((X,2X]\). Then
\[
 \frac{\#\{n\in B_X:\ \max(|P_T(\log n)|,|Z_T(\log n)|,|D_T(\log n)|)>\varepsilon T\}}{\#B_X}
 \ll_{\varepsilon,\delta}T^{-\delta}.
\]
The estimate controls all three sums on the same set of bases. In particular one may use \(2X\le T^2\exp(\theta wL)\) for every fixed \(\theta<4\) with the displayed lower cutoff \(X\ge T\). The statement gives a proportion in every such block. The status of an individually prescribed prime remains a separate question.

There is a continuous companion with the same exponent. The subset of \([-U,U]\) where the same maximum exceeds \(\varepsilon T\) has Lebesgue measure \(O_{\varepsilon,\delta}(T^{-\delta})\). The integer estimate requires its own sampling argument.

## 1. Bounds at the outer edge of the critical strip

Put \(y_\rho=1/2-d_\rho\) and \(\eta=13/60\). For \(0<y<1/2\), let \(F_T(y)=\#\{\rho:y_\rho\le y\}\). Reflection gives \(F_T(y)=2N_+(1-y,T)\), with inclusive abscissa and height. In particular the eventual zero-free region gives \(y_\rho\ge w(T)\) up to height \(T\). For ordinates above the zero-free theorem's starting height this uses monotonicity of \(w\). The finitely many earlier zeros lie a fixed positive distance from either edge of the strip. [Bellotti, published zero-free region](https://doi.org/10.1016/j.jmaa.2024.128249) · [Bellotti, Theorem 1.2 and Corollary 1.4, including the constant 48.0718](https://arxiv.org/html/2508.02041v1#S1)

For any fixed \(K>1\), the same Theorem 1.2 gives \(F_T(Kw)=O_K(1)\). Its strict count converts to the inclusive count here by using height \(T+1\) and a slightly larger fixed multiplier than \(K\). Its proof counts occurrences via the local logarithmic derivative in Lemma 2.4. Thus for \(0\le u\le U\),
\[
 T^{-1}\sum_{y_\rho\le Kw}(\cosh(ud_\rho)-1)
 \ll_K \exp((1/2-w)U-L)=e^{-h(T)/2}.
\]

For the next interval Huxley's uniform bound gives \(F_T(y)\ll L^{44}\exp((24/13)yL)\) for \(0<y\le1/8\), since \(3/(2-3y)\le24/13\). Take \(K=64\). Stieltjes integration by parts yields
\[
 \frac1T\sum_{Kw<y_\rho\le1/8}e^{Ud_\rho}
 \le e^{U/2-L}\left[e^{-U/8}F_T(1/8)
       +U\int_{Kw}^{1/8}e^{-Uz}F_T(z)\,dz\right]
 \ll L^{44}e^{U/2-L-(U-24L/13)Kw}=o(1).
\]
Indeed \(U=2L+(4+o(1))wL\), and \(64(2-24/13)>2\). [Ingham and Huxley density formulas with their logarithmic factors](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/Ivic-Sanutalk.pdf#page=5)

On the fixed compact interval \(1/8\le y\le\eta\), a density exponent strictly smaller than \(2y\) is available with a uniform margin. For \(y\le1/5\) use \(9y/(6-7y)\) from Heath-Brown. For \(1/5\le y\le13/60\) use \(9y/[8(1-2y)]\) from the improved Bourgain estimate. The latter coefficient is at most \(135/68<2\). Consequently for some \(c<2\), \(F_T(y)\ll e^{cyL}\) throughout this fixed interval. To see the uniformity when the literature supplies a height threshold depending on \(y\), choose a finite mesh, bound the count on each cell by that at its right endpoint, and absorb the mesh error and the fixed \(T^\xi\) loss in the strict margin. The same integration by parts, now starting at \(1/8\), bounds the contribution by \(O(e^{U/2-L-(U-cL)/8})=o(1)\). Together the three estimates prove
\[
 \sup_{|u|\le U}\,T^{-1}
 \sum_{y_\rho\le\eta}(\cosh(ud_\rho)-1)=o(1).
\]
[Density exponents, Theorems 11.18 and 11.22](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html) · [Tao, Trudgian and Yang](https://doi.org/10.1090/mcom/4138)

## 2. The squared weights on the rest of the strip

Set \(a_\rho=\cosh(Ud_\rho)-1\) and \(\delta_* = 24500/56947\). For all \(\delta'<\delta_*\),
\[
 T^{-2}\sum_{y_\rho>\eta}a_\rho^2\ll_{\delta'} T^{-\delta'}.
\]
Indeed \(a_\rho^2/T^2\le \exp(U-2L-2Uy_\rho)=T^{-4y_\rho+o(1)}\) uniformly. At each fixed \(y\) in the table a density estimate \(F_T(y)\ll_\xi T^{Q(y)+\xi}\) holds for every \(\xi>0\). Each interval gives \(4y-Q(y)\ge\delta_*\).

| Interval for \(y\) | \(Q(y)\) | Source |
|---|---|---|
| \(13/60\le y\le2/9\) | \(9y/[8(1-2y)]\) | Improved Bourgain estimate, Theorem 11.22 |
| \(2/9\le y\le12/53\) | \(9y/(6-7y)\) | Ivić, Corollary 11.31 |
| \(12/53\le y\le4/17\) | \(6y/(4-5y)\) | Ivić, Corollary 11.31 |
| \(4/17\le y\le40/167\) | \(15y/(10-13y)\) | Ivić, Corollary 11.31 |
| \(40/167\le y\le6/25\) | \(9y/(6-8y)\) | Ivić, Corollary 11.31 |
| \(6/25\le y\le1/2\) | \(15y/(8-5y)\) | Guth–Maynard, Theorem 11.16 in the cited compilation |

The last endpoint also follows from \(F_T(1/2)=N(T)\ll TL\). The functions \(4y-Q(y)\) are concave on their respective intervals, so their minima occur at endpoints. The smallest endpoint value is \(160/167-180/341=\delta_*\), from the fifth row at \(40/167\). For a rigorous summation, partition each of the six intervals into finitely many cells \([l,r]\) of length at most \(m\), counting each occurrence once. A cell costs at most \(T^{-4l+Q(r)+\xi+o(1)}\ll T^{-\delta_*+4m+\xi+o(1)}\). Choose \(m,\xi>0\) inside the slack \(\delta_*-\delta'\). [Statements and ranges of all six bounds](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html) · [Guth and Maynard](https://annals.math.princeton.edu/2026/203-2/p06)

## 3. Sampling the signed sum at logarithms of integers

For a subset \(S\) of occurrences and real nonnegative weights \(v_\rho(n)\) nondecreasing on \(X<n\le2X\), set \(b_\rho=\sup_n v_\rho(n)\). With \(\tau_{\rho\rho'}=\gamma_\rho-\gamma_{\rho'}\), the exact square is
\[
 \frac1X\sum_{X<n\le2X}\left|\sum_{\rho\in S}n^{i\gamma_\rho}v_\rho(n)\right|^2
 =
 \sum_{\rho,\rho'\in S}\frac1X\sum_{X<n\le2X}
       n^{i\tau_{\rho\rho'}}v_\rho(n)v_{\rho'}(n).
\]
For \(0<|\tau|\le T\le X\), the derivative of \(\tau\log t/(2\pi)\) has constant sign, varies monotonically, and has distance \(\gg |\tau|/X\) from the nearest integer throughout \([X,2X]\). Kusmin–Landau and the trivial bound give \(O(X\min(1,|\tau|^{-1}))\) for every partial interval sum of \(n^{i\tau}\). Abel summation against \(v_\rho v_{\rho'}\) bounds each normalized entry by \(O(b_\rho b_{\rho'}k(\tau))\), where \(k(0)=1\) and \(k(\tau)=\min(1,|\tau|^{-1})\) otherwise. This includes different occurrences at the same ordinate. [Graham and Kolesnik, Theorem 2.1](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=7)

Riemann–von Mangoldt gives \(O(L)\) occurrences in every unit interval through \(T\). Summing the unit-distance shells gives \(\sup_\rho\sum_{\rho'\in S}k(\tau_{\rho\rho'})\ll L(1+\sum_{j\le T}1/j)\ll L^2\). Symmetry and \(2b_\rho b_{\rho'}\le b_\rho^2+b_{\rho'}^2\) prove that the normalized square is \(O(L^2\sum_{\rho\in S}b_\rho^2)\). [Titchmarsh, Theorem 9.2](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)

For the part of \(D_T\) with \(y_\rho>\eta\) use \(v_\rho(n)=\cosh(d_\rho\log n)-1\), so \(b_\rho\le a_\rho\). For \(P_T\) use \(v_\rho=1\) and every occurrence. The resulting means, after division by \(T^2\), are respectively \(O_{\delta'}(L^2T^{-\delta'})\) and \(O(L^3/T)\). The omitted part of \(D_T/T\) tends to zero uniformly by §1. Chebyshev's inequality with thresholds \(\varepsilon/3\), the identity \(Z_T=P_T+D_T\), and \(\#((X,2X]\cap\mathbb Z)\sim X\) prove the integer claim. For primes use the same exceptional integer count and \(\pi(2X)-\pi(X)\asymp X/\log X\). Here \(\log X\le U=O(L)\), and choosing \(\delta<\delta'<\delta_*\) absorbs this additional logarithm. In particular the estimate applies uniformly to the prime blocks under the stated condition on \(X\).

For the continuous claim expand the same square over \(0\le u\le U\), replacing \(n^{i\tau}\) by \(e^{iu\tau}\). The integral over any partial interval is \(O(\min(U,2/|\tau|))\), with the coincident-ordinate bound \(U\). The row sums are \(O(L(U+L))=O(L^2)\). Sections 1 and 2 now give the same exceptional-measure conclusion. Reflection gives the negative half of the interval. This document supplies written analytic proofs from the cited density, counting and first-derivative estimates.
