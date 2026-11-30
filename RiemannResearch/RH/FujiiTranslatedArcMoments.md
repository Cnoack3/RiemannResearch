# Translated sharp arcs for each fixed scale of the zeta ordinates

Fix \(\alpha>0\). Count every occurrence of a positive zero ordinate up to \(T\), including multiplicities. Let \(N=N(T)\), let \(\mathbb T=\mathbb R/\mathbb Z\) have Haar probability \(du\), and write
\[
\nu_T=\frac{1}{T}\left(\sum_{0<\gamma\le T}\delta_{\{\alpha\gamma\}}-N\,du\right),
\qquad Z_{T,\ell}(u)=\nu_T([u,u+\ell)),\quad 0\le\ell\le1.
\]
The arc is oriented and may cross zero. Its length is \(\ell\). The count in \(Z\) uses a sharp half-open interval throughout.

**Theorem.** There are constants \(A_\alpha,c_\alpha>0\) such that, for every sufficiently large \(T\) and every \(\ell\),
\[
\sup_{1\le p<\infty}\frac{\|Z_{T,\ell}\|_{L^p(du)}}{p}\le A_\alpha,
\qquad \int_{\mathbb T}\exp(c_\alpha |Z_{T,\ell}(u)|)\,du\le 2.
\tag{1}
\]
In particular the RMS translated-arc discrepancy at probability normalization is \(O_\alpha(T/N)=O_\alpha(1/\log T)\), uniformly in \(\ell\). All averaging in (1) is over the common translation of the two endpoints. The scale \(\alpha\) is prescribed, including at a prime resonance. Fujii's unconditional worst-interval estimate is \(O_\alpha(\log\log T/\log T)\). The worst-interval problem requires control at individual endpoint translations. [Ford–Soundararajan–Zaharescu, introduction and Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/fsz.pdf)

## Folding the zero count

Work first on a height interval \((X,2X]\). Write \(N(t)=M(t)+S(t)+O(1/t)\) away from zero ordinates, with \(M(t)=(t/(2\pi))\log(t/(2\pi))-t/(2\pi)+7/8\) and \(S(t)=\pi^{-1}\arg\zeta(1/2+it)\) in the usual continuous-argument convention. At a fixed endpoint it suffices that \(N(t)=M(t)+O(\log(2t))\). A bounded length interval near \(X\) contains \(O_\alpha(\log(2X))\) zero occurrences. [Goldston, §§1, 10](https://arxiv.org/pdf/math/0412313)

For \(0\le u<1\), the preimages of the translated arc have endpoints \((j+u)/\alpha\) and \((j+u+\ell)/\alpha\), \(j\in\mathbb Z\). Sum over the consecutive indices \(J_X\) such that \([j/\alpha,(j+2)/\alpha]\subset[X,2X]\). At most a bounded number of boundary cells are omitted, costing \(O_\alpha(\log(2X))\) uniformly in the translation and length. For almost every \(u\) no moving endpoint is a zero ordinate. Subtracting the expected count \(\ell(N(2X)-N(X))\) gives
\[
\sum_{j\in J_X}\left[S((j+u+\ell)/\alpha)-S((j+u)/\alpha)\right]
       +O_\alpha(\log(2X)).                                             \tag{2}
\]
Indeed \(M''(t)=1/(2\pi t)\), so on each complete cell the \(M\)-increment across the translated arc differs from \(\ell\) times the \(M\)-increment across the reference cell by \(O_\alpha(1/X)\). The omitted boundary increments and replacement of \(M(2X)-M(X)\) by \(N(2X)-N(X)\) cost \(O_\alpha(\log(2X))\).

For \(m\ge1\) and a cutoff \(y\) to be chosen, put \(P_y(t)=\pi^{-1}\sum_{p<y}p^{-1/2}\sin(t\log p)\) and \(R(t)=S(t)+P_y(t)\). The unconditional Selberg moment approximation grants a bounded \(L^{2m}\) mean for \(R\) for every fixed \(m\). The uniform dependence on \(m\) used below comes from Karatsuba–Korolev. [Selberg’s 1946 theorem in Goldston, Theorem 8, (10.5)](https://arxiv.org/pdf/math/0412313#page=21) · [Karatsuba–Korolev, Chapter I §3 Theorem 1 and Chapter II §2 Lemma 7](https://www.mathnet.ru/links/5e1eebb723fbe0da5d8f2d363672c026/rm1741_eng.pdf)

Fix \(0<\eta<0.001\). On an interval \([t,t+H]\), \(H=t^{27/82+\eta}\), put \(x=t^{\eta/10}\). The density hypothesis in Chapter II of Karatsuba–Korolev holds for **every** sufficiently large \(t\) in this choice by Chapter I §3 Theorem 1. Lemma 7 on pp. 439–440 then gives
\[
 \int_t^{t+H}|R(v)|^{2m}\,dv\le H(C_\eta m)^{2m}
 \quad (1\le m<\log x/192,\quad x^{1/(4m)}<y\le x^{1/m}).
\]
Starting at \(X\), take consecutive intervals of these lengths until \(2X\) is covered. Their combined length is \(O(X)\). For every starting point use the **same** \(y=X^{\eta/(20m)}\), which lies in the indicated range once \(X>2\). Consequently, with \(b=\eta/4000\), for all integers \(1\le m\le b\log X\),
\[
   \int_X^{2X}|R(t)|^{2m}\,dt \ll X(C_\eta m)^{2m}.                     \tag{3}
\]

A direct dyadic estimate also gives (3). Take \(\varepsilon=1/88\), \(x_0=e^{20000}\) and \(y=X^{3\varepsilon/m}\). For \(X\ge\max(2T_0,x_0^{m/\varepsilon})\), Theorem 5 and Corollary 2 of Simonič, Trudgian and Turnage-Butterbaugh bound the \(2m\)-th root of the dyadic mean by \(e^{12.8471}m\), using primes \(p\le y\). The endpoint convention \(p<y\) changes that norm by at most \(1/\pi\). Thus all \(1\le m\le(\varepsilon/\log x_0)\log X\) qualify for sufficiently large \(X\). The alternate cutoff still satisfies \(\sqrt y\log(2y)\ll X\), as needed in the folded prime sum below. [Simonič–Trudgian–Turnage-Butterbaugh, Theorem 5 and Corollary 2](https://arxiv.org/pdf/2010.10675#page=7)

The remainder terms in (2) fold onto the physical height interval. For \(s=0\) or \(s=\ell\), the substitution \(t=(j+u+s)/\alpha\) gives disjoint integration cells as \(j\) varies. From the finite-sum convexity inequality and (3),
\[
\int_0^1\left|\sum_{j\in J_X}R((j+u+s)/\alpha)\right|^{2m}du
  \le |J_X|^{2m-1}\alpha\int_X^{2X}|R(t)|^{2m}dt .
\tag{4}
\]
The \(2m\)-th root is \(O_\alpha(mX)\), with \(\eta\) fixed once for all \(X,m\).

The folded prime polynomial is \(O_\alpha(X)\) pointwise. Put \(d=2\pi\alpha\), \(x_j=\exp(dj)\), and assign each integer \(n\ge2\) to the nearest integer \(j\) to \(\log n/d\). Then \(n\asymp_\alpha x_j\) and the geometric progression bound is
\[
 \left|\sum_{k\in J_X}e^{i(k+u+s)\log n/\alpha}\right|
 \ll_\alpha \min(X,1/\|\log n/d\|_{\mathbb R/\mathbb Z})
 \ll_\alpha \min(X,x_j/|n-x_j|).
\]
Interpret the bound as \(O_\alpha(X)\) at exact resonance. Within each nonempty bin, permit this full bound for the integer nearest \(x_j\), with coefficient \(O_\alpha(x_j^{-1/2})\). The other integer distances, in increasing order, are \(\gg k\) for their index \(k\ge1\), including a possible tie at a half-integer. Their total weighted contribution is \(O_\alpha(\sqrt{x_j}\log(2x_j))\). Summing over geometric bins up to \(x_j\ll_\alpha y\) gives
\[
   O_\alpha\bigl(X+\sqrt y\log(2y)\bigr)=O_\alpha(X).
\]
The bound for primes follows by inclusion in the positive integer majorant. It covers both shifts in (2), uniformly. Together (2)–(4) give the \(O_\alpha(mX)\) bound for the centered, unnormalized dyadic count.

Split \((0,T]\) into dyadic pieces \((X,2X]\) down to \(\sqrt T\), including pieces with \(X\ge\sqrt T/2\). The signed centered count on the omitted initial segment has absolute value \(O(\sqrt T\log T)\). For \(m\le (b/4)\log T\), the dyadic estimates apply on every retained piece for all sufficiently large \(T\). Minkowski’s inequality and \(\sum X\le T\) give \(\|Z_{T,\ell}\|_{2m}\ll_\alpha m\). For \(m>(b/4)\log T\), the elementary bound \(|Z_{T,\ell}|\le N(T)/T\ll\log T\) gives the same result. Monotonicity of \(L^p\) norms on Haar probability passes to every finite \(p\ge1\). The exponential series and \(n!\ge(n/e)^n\) give (1) by reducing \(c_\alpha\).

## Centered primitive, signed tests and translated indicators

Let
\[
   V_T(u)=\nu_T([0,u))-\int_0^1\nu_T([0,v))\,dv .
\]
This periodic mean-zero primitive satisfies \(Z_{T,\ell}(u)=V_T(u+\ell)-V_T(u)\) for almost every \(u\). Integrating over \(\ell\) gives \(V_T(u)=-\int_0^1Z_{T,\ell}(u)d\ell\). Jensen and (1) show that \(V_T\) has uniformly bounded exponential Orlicz norm. All these assertions permit atoms and multiplicities. No value at the single anchoring point \(u=0\) is inferred from an integral over translations.

Let \(g_\alpha\) be the Ford–Zaharescu signed density, zero off the countable set of prime-log resonances, and \(G_\alpha\) its periodic mean-zero primitive. FZ proves convergence of \(\int h\,d\nu_T\) to \(\int h\,g_\alpha du\) for smooth circle tests, including every trigonometric polynomial. Integration by parts now gives the same conclusion for every periodic absolutely continuous \(h\) with
\[
 \int_0^1 |h'(u)|\log(2+|h'(u)|)\,du<\infty.                            \tag{5}
\]
In detail, \(\int h\,d\nu_T=-\int h'V_Tdu\). Bounded exponential norm pairs with \(L\log L\) by Orlicz–Hölder for the complementary functions \(e^s-s-1\) and \((1+t)\log(1+t)-t\). The latter satisfies the doubling condition, so bounded functions, smooth approximations and trigonometric polynomials are dense in its Luxemburg norm. Subtract the mean of the approximating derivative to keep its integral zero, then take a periodic primitive. The approximation error is uniform in \(T\), and the same estimate applies to bounded \(G_\alpha\). This proves (5), including all \(W^{1,p}(\mathbb T)\) for \(p>1\). [Ford–Zaharescu, Theorem 1 and Corollary 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

Equivalently, for each fixed weight \(w\in L\log L(\mathbb T)\),
\[
 \sup_{0\le\ell\le1}\left|
 \int_0^1 w(u)\left[Z_{T,\ell}(u)-\int_{[u,u+\ell)}g_\alpha(v)\,dv\right]du
 \right|\longrightarrow0 .
\tag{6}
\]
For a trigonometric polynomial weight this follows from the fixed Fourier limits and the bounded multipliers \(e^{2\pi i j\ell}-1\) acting on the primitive. The exponential bounds for \(Z\) and boundedness of \(g_\alpha\) then pass to all such \(w\) by density. In particular (6) allows the translation to be averaged over any fixed measurable subset of the circle. Evaluating directly at a prescribed translation is the remaining sharp signed-interval problem.

## Recovering Fujii's worst-case bound and sharpness in translation mean

Put \(K=N/T\), so \(K\asymp\log T\). Positivity of the counting measure implies
\[
 V_T(u+h)-V_T(u)\ge-Kh,\qquad 0\le h\le1 .
\]
The formula holds with the left-continuous primitive and half-open arcs, also across the identified endpoints. Near the supremum \(M_T\) of \(V_T\), the right arc of length \(1/K\) therefore has \(V_T\ge M_T-1-o(1)\), where the auxiliary \(o(1)\) can be made arbitrarily small by the choice of the starting point. Near the infimum \(m_T\), the left arc of length \(1/K\) has \(V_T\le m_T+1+o(1)\). For \(K\ge1\), the exponential integral for \(V_T\) consequently bounds \(e^{c_\alpha M_T}\) and \(e^{-c_\alpha m_T}\) by \(O_\alpha(K)\). Taking the difference of the endpoint primitive values in each arc proves
\[
  \sup_{u,\ell}\frac{|\#\{\gamma:\{\alpha\gamma\}\in[u,u+\ell)\}-\ell N|}{N}
       \le \frac{M_T-m_T}{K}
       \ll_\alpha \frac{\log(2+K)}{K}.
\]
The height range in this count is \(0<\gamma\le T\). This recovers Fujii's unrestricted \(O_\alpha(\log\log T/\log T)\) estimate, including the anchored arcs. The improved translated-arc estimate (1) controls a typical endpoint at the smaller \(1/\log T\) scale.

At a prime resonance \(\alpha=a\log p/(2\pi q)\), let \(r=p^{-a/2}\). Equation (6) implies weak \(L^2\) convergence of \(Z_{T,\ell}\) to \(G_\alpha(\,\cdot+\ell)-G_\alpha\) for each fixed length. Weak lower semicontinuity of the norm and orthogonality of the sines in the primitive below give
\[
 \liminf_{T\to\infty}\|Z_{T,\ell}\|_2
 \ge \frac{\log p}{2\pi^2 q}
       \left(\sum_{j\ge1}\frac{r^{2j}(1-\cos(2\pi qj\ell))}{j^2}\right)^{1/2}.
\]
The right side is positive whenever \(q\ell\notin\mathbb Z\). Thus for these fixed resonant scales and arc lengths the normalized RMS is bounded above and below by positive multiples of \(1/\log T\).

## Circle Wasserstein distance at a prescribed scale

Use the geodesic circle of circumference one and write \(\mu_T=N^{-1}\sum\delta_{\{\alpha\gamma\}}\). Every circle 1-Lipschitz test has \(|h'|\le1\) almost everywhere. Kantorovich–Rubinstein duality and the mean-zero primitive give
\[
 W_1(\mu_T,du)\le (T/N)\int_0^1|V_T(u)|du \ll_\alpha 1/\log T .
\]
For \(\alpha=a\log p/(2\pi q)\) with coprime positive integers \(a,q\) and prime \(p\), set \(r=p^{-a/2}\). Then the FZ primitive is
\[
 G_\alpha(u)=-\frac{\log p}{2\pi^2q}\sum_{m\ge1}\frac{r^m}{m}\sin(2\pi qmu).
\]
Its sign is constant on each open half-period and alternates, since the sine series is the imaginary part of \(-\log(1-re^{2\pi iqu})\). The periodic primitive of \(-\operatorname{sgn}(G_\alpha)\) is a circle 1-Lipschitz test. Applying (5) to this specific test and integrating the sine series over half-periods gives
\[
 \liminf_{T\to\infty}(\log T)\,W_1(\mu_T,du)
 \ \ge\ 2\pi\int_0^1|G_\alpha(u)|\,du
 \ =\ \frac{2\log p}{\pi^2q}\sum_{\substack{m\ge1\\m\ \mathrm{odd}}}\frac{r^m}{m^2}.
\]
Thus the unconditional upper bound has the correct order at each prime resonance. The proof uses one-dimensional Wasserstein duality. A sharp joint theorem for several simultaneous coordinates has additional analytic and approximation requirements.

This note gives a written analytic deduction from the named published theorems. The uniform signed asymptotic for every individual sharp arc at every prescribed \(\alpha\), and an improvement of Fujii's unrestricted worst-arc upper bound, remain open in this argument.
