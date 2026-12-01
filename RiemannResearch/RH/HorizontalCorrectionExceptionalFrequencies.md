# Horizontal correction beyond the quadratic frequency band

Let \(L=\log T\), and count every nontrivial zeta zero \(\rho=\beta+i\gamma\) with \(0<\gamma\le T\), including multiplicity. Define \(d_\rho=|\beta-1/2|\), \(\delta_\rho=1/2-d_\rho\), and
\[
 D_T(u)=T^{-1}\left(\sum_\rho e^{iu\gamma}-\sum_\rho e^{u(\rho-1/2)}\right),\quad
 w=w(T)=\frac{1}{48.0718\,L^{2/3}(\log L)^{1/3}},\quad
 U_*=\frac{2L}{1-2w}.
\]
The angular circle frequency is \(u=2\pi k\alpha\). The rescaling here uses \(T\). In particular \(2L\) corresponds to \(x=T^2\) under \(u=\log x\).

## Theorems for the actual zero occurrences

For sufficiently large \(T\), uniformly on \(0\le U\le U_+=(2L+\log L)/(1-2w)\),
\[
 \int_0^U |D_T(u)|^2\,du
 \ll \exp\!\big((1-2w)U-2L\big)+e^{-4Lw}.                    \tag{1}
\]
In particular, throughout \(0\le u\le 2L\), the total Lebesgue measure where \(|D_T(u)|>\varepsilon\) is \(O(\varepsilon^{-2}e^{-4Lw})\). With \(U=(2L-h(T))/(1-2w)\), \(h(T)\to\infty\) and \(0\le h(T)\le2L\), that total measure tends to zero. The endpoint \(U_*\) gives a bounded integral. The integral divided by \(U\) tends to zero as far as \(U=(2L+\log L-h(T))/(1-2w)\) when \(h\to\infty\) and \(h=o(L)\). The exact width satisfies \(U_*=2L+4Lw+O(Lw^2)\).

For Lebesgue-almost every fixed \(\alpha>0\), there is \(T_0(\alpha)\) such that for every real \(T\ge T_0(\alpha)\) and every integer \(k\) with \(0<|2\pi k\alpha|\le U_+(T)\),
\[
 |D_T(2\pi k\alpha)|
 \ll \exp\!\big((1/2-w)|2\pi k\alpha|-L\big)+e^{-Lw}.       \tag{2}
\]
The same full-measure set works for every function \(h\) above. Consequently all circle modes in \(|2\pi k\alpha|\le(2L-h)/(1-2w)\) have horizontal correction \(o(T)\) simultaneously, at all sufficiently large real heights. At \(x\le T^2\) (positive \(u\)) their normalized corrections are \(O(e^{-Lw})\). On this full-measure set the actual ordinate and centered Landau sums themselves are both \(o(T)\) uniformly in the nonzero modes of the \(h\)-window.

These conclusions give frequency-measure and circle-scale statements. The estimate for every prescribed frequency uses a different argument and gives \(|D_T(u)|\ll u^2/L\) through \(2L\). [Uniform signed estimate](SignedHorizontalTransferSlopeTwo.md) · [Fixed-frequency constants and their hypotheses](HorizontalTransferProfile.md)

## Exact Gram integral and its bound

Reflecting each zero to \(1-\overline\rho\) at the same ordinate preserves multiplicity. Put \(b_j(u)=\cosh(u d_j)-1\). Then \(T D_T(u)=-\sum_j b_j(u)e^{iu\gamma_j}\) and \(D_T(-u)=\overline{D_T(u)}\). For any selected subset of the reflected occurrence list, set \(S_I(u)=\sum_{i\in I}b_i(u)e^{iu\gamma_i}\). Its exact energy is
\[
 \int_0^U |S_I(u)|^2\,du
 =\sum_{i,j\in I}\int_0^U b_i(u)b_j(u)
             \cos\!\big(u(\gamma_i-\gamma_j)\big)\,du.         \tag{3}
\]
For a nonzero height difference \(s=\gamma_i-\gamma_j\) the corresponding complex integral equals
\[
 \frac{b_i(U)b_j(U)e^{isU}}{is}
 -\frac{1}{is}\int_0^U (b_i b_j)'(u)e^{isu}\,du.
\]
The product is nonnegative and increasing from zero. Its integral with the phase has absolute value at most \(b_i(U)b_j(U)\min(U,2/|s|)\), with kernel \(U\) for equal heights. Riemann–von Mangoldt gives \(O(L)\) occurrences in every interval of length one through \(T\). At a fixed \(i\), the group \(|s|<1\) costs \(O(UL)\), and the groups \(m\le|s|<m+1\), \(m\ge1\), cost \(O(L\sum_{m\le T}1/m)\). Bounding the product of endpoint weights by half the sum of their squares and summing the symmetric kernel gives
\[
 \int_0^U |S_I(u)|^2\,du\ll L(U+L)\sum_{i\in I}b_i(U)^2.    \tag{4}
\]
This bound includes repeated ordinates. It also holds for constant weights \(b_i=1\), by integrating the exponential directly. [Bellotti and Wong, zero-counting function](https://doi.org/10.1090/mcom/4133)

## The zeros near the edges of the strip

Bellotti's asymptotic zero-free region gives \(\delta_j\ge w(T)\) for all occurrences through sufficiently large \(T\). The stated width decreases with height, and the finitely many zeros below its starting height have positive distance from both edges. Bellotti's bounded census at every fixed multiple of that width gives \(O(1)\) occurrences with \(\delta_j<10w(T)\), after reflection. To include the upper ordinate endpoint, apply the strict-count theorem at \(T+1\) with the larger fixed width \(11w(T+1)\). Denote this set by \(E\) and its complement by \(B\). [Bellotti, asymptotic zero-free region](https://doi.org/10.1016/j.jmaa.2024.128249) · [Bellotti, *Bulletin of the London Mathematical Society*, Corollary 1.4](https://doi.org/10.1112/blms.70442)

For each \(u\ge0\), \(|S_E(u)|/T\ll e^{(1/2-w)u-L}\). Integration of its square thus gives \(O(e^{(1-2w)U-2L})\), since \(1-2w\) is bounded away from zero.

For the other occurrences, it suffices to estimate the diagonal in (4) at \(U_+\). The classical Ingham bound implies \(N(1-\delta,T)\ll L^5 e^{3L\delta}\) throughout \(0\le\delta\le1/2\). Indeed its exponent is \(3\delta/(1+\delta)\). The inclusions of endpoints can again be handled by increasing \(T\). Integrating \(e^{2Ud_j}\) from \(d_j=0\), and bounding the tail of the bulk by the full reflected count, gives, for \(U=U_+\),
\[
 \begin{aligned}
 T^{-2}\sum_{j\in B} b_j(U)^2
 &\ll L/T + U L^5 e^{U-2L}
       \int_{10w}^{1/2}\exp\big(-(2U-3L)\delta\big)\,d\delta\\
 &\ll L/T + L^5\exp\big(U-2L-(2U-3L)10w\big).
 \end{aligned}
\]
Here \(2U-3L\ge L\) and \(U-2L=(4+o(1))Lw\). Inserting (4) shows that the normalized bulk energy is \(O(e^{-5Lw})\) on the whole \(U_+\)-window because \(Lw/\log L\to\infty\). The inequality \(|z_1+z_2|^2\le2|z_1|^2+2|z_2|^2\) proves (1), with room in the bulk exponent. [Ingham's density estimate, statement and explicit version](https://arxiv.org/abs/2507.15184)

## Simultaneous circle characters at all heights

Fix \(0<a<b\) and \(X=2^j\). Classify the occurrences through \(X\) into \(E_X,B_X\) using \(w(X)\). Chronologically order \(B_X\), with any order inside a tied height. Each height cutoff gives a prefix. Write \(N=N(X)\) and pad the list with zero weights to a power of two. Every prefix splits into at most \(1+\lceil\log_2(2+N)\rceil\) disjoint dyadic index blocks. Cauchy–Schwarz bounds its squared sum by that many times the sum of squared block sums. Majorize the latter by the sum over *all* blocks in the binary partition. At each level the blocks are disjoint, so (4) sums to the same diagonal bound. Hence
\[
 \int_0^{U_+(X)}\max_m\left|X^{-1}
       \sum_{\substack{i\in B_X\\i\text{ in first }m}} b_i(u)e^{iu\gamma_i}\right|^2du
 \ll (1+\log N)^2 e^{-5(\log X)w(X)}.                        \tag{5}
\]
Both \(U_+(T)\) and \((\log T)w(T)\) are eventually increasing, as follows by differentiation. If \(X/2\le T\le X\) and \(0<2\pi k\alpha\le U_+(T)\) then \(k\le U_+(X)/(2\pi a)\). Pulling the left side of (5) back to \(\alpha\in[a,b]\) at each such positive \(k\) multiplies the upper bound by at most \(1/(2\pi k)\). Summing gives an additional \(O_a(\log\log X)\). Chebyshev's inequality at threshold \(e^{-(\log X)w(X)}\) gives a series summable in \(j\), since \((\log X)w(X)\asymp j^{1/3}/(\log j)^{1/3}\). Borel–Cantelli supplies this bound for every sufficiently large \(j\), every admissible \(k\), and every prefix.

For \(T\in[X/2,X]\) the normalization changes by at most a factor two. Only \(O(1)\) labels from \(E_X\) can enter any prefix and each included label individually satisfies \(d_i\le1/2-w(T)\). Restoring them gives (2). Conjugation handles negative \(k\), and a countable exhaustion of the positive \(\alpha\)-axis removes the compact interval restriction. With constant weights, the same proof has integral in (5) bounded by \(O((\log X)^5/X)\) using \(N(X)\ll X\log X\). It therefore also gives uniform \(o(T)\) for the nonzero ordinate harmonics in the \(U_+\)-window for almost every \(\alpha\). Equation (2) transfers this conclusion to the centered Landau sums on the \(h\)-window. A particular prescribed scale, such as \(\alpha=\log p/(2\pi)\), requires separate arithmetic information.

## Averaging the exact endpoint over heights

At \(U_*(T)\) one can also make the *unnormalized-in-frequency* integral vanish after averaging over logarithmic height. Write \(w_y=w(e^y)\). For \(V\to\infty\),
\[
 \frac1V\int_V^{2V}\int_0^{U_*(e^y)}
             |D_{e^y}(u)|^2\,du\,dy\ll\frac{1}{V w_V}.
\]
The union of the sets \(E_{e^y}\), \(V\le y\le2V\), lies in a single bounded census through \(e^{2V}+1\) with width \(10w_V\). This width is at most \(20w(e^{2V}+1)\) for large \(V\), so the same fixed-width theorem applies. For an included label put \(G(y)=y(\delta_i-w_y)\). From its first possible height in this interval, \(y\ge\max(V,\log\gamma_i)\), one has \(\delta_i\ge w_y\). Differentiation gives \(G'(y)=\delta_i-w_y/3+w_y/(3\log y)\ge(2/3)w_y\gg w_V\). Its frequency integral after division by \(e^{2y}\) is \(O(e^{-4G(y)})\) since \(d_i\ge1/2-10w_V\) and \(2d_i U_*-2y=-4G(y)/(1-2w_y)\). Integration in \(y\) costs \(O(1/w_V)\) per label. Cauchy–Schwarz across the bounded census and the bulk estimate above prove the claim.

The frequency and circle statements are written analytic deductions from the cited zero-count, density, and zero-free region estimates.
