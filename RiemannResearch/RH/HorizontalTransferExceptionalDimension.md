# Hausdorff dimension of the exceptional circle scales for horizontal transfer

Count every zero occurrence \(\rho=\beta+i\gamma\) with \(0<\gamma\le T\), including multiplicities. Put
\[
 L=\log T,\qquad w(T)=\frac1{48.0718 L^{2/3}(\log L)^{1/3}},\qquad
 U_*(T)=\frac{2L}{1-2w(T)},\qquad
 d_\rho=|\beta-1/2|,\quad y_\rho=1/2-d_\rho .
\]
The signed correction is the centered Landau sum minus the ordinate sum, divided by \(T\). Reflection gives the finite identity
\[
 H_T(u)=\frac1T\sum_{0<\gamma\le T}
 \left(e^{u(\rho-1/2)}-e^{iu\gamma}\right)
 =\frac1T\sum_{0<\gamma\le T} e^{iu\gamma}(\cosh(u d_\rho)-1).
 \tag{1}
\]
Write \(H_T^{\,c}\) for the last sum restricted to \(y_\rho\ge13/60\). Let \(B_T\) be the list with \(y_\rho\le64w(T)\), and write \(H_T^{\,e}\) for its contribution to (1). These cuts are disjoint at sufficiently large heights.

**Theorem.** There is a set \(E\subset(0,\infty)\) with
\[
 \dim_{\rm H} E\le\frac{32447}{56947}=0.569775\ldots
 \tag{2}
\]
such that for every fixed \(\alpha\notin E\) there exists \(\eta(\alpha)>0\) with
\[
 \sup_{k\in\mathbb Z:\ |2\pi k\alpha|\le U_*(T)}
       |H_T^{\,c}(2\pi k\alpha)|=o_\alpha(T^{-\eta(\alpha)}).
 \tag{3}
\]
For one absolute \(c>0\), throughout the same harmonic band,
\[
 H_T(2\pi k\alpha)=H_T^{\,e}(2\pi k\alpha)
                 +O(e^{-cLw(T)})+o_\alpha(T^{-\eta(\alpha)}).
 \tag{4}
\]
The edge list has bounded cardinality. Consequently for every \(g(T)\to+\infty\) the full correction tends to zero uniformly for all \(k\) with \(|2\pi k\alpha|\le U_*(T)-g(T)\), through all real heights \(T\to\infty\). At the exact endpoint (4) retains the signed edge list. The exceptional set is common to every such function \(g\). Prescribed individual scales, including prime resonances, require separate estimates. The [ordinate-only exceptional dimension theorem](MetricOrdinateExceptionalDimension.md) concerns the centered interval count.

## Published density inputs and the diagonal estimate

Put \(\delta_*=24500/56947\). We use two published-density deductions in the [proof for prime bases](HorizontalTransferAtPrimeBases.md). First, for each \(\delta<\delta_*\) and each fixed \(A>0\),
\[
 \frac1{X^2}\sum_{\substack{0<\gamma\le X\\y_\rho\ge13/60}}
  e^{2V_Xd_\rho}\ll_{\delta,A} X^{-\delta},
 \qquad V_X=2\log X+A(\log X)w(X)+2 .
 \tag{5}
\]
For clarity, the exponent in the summand is \(4(\frac12-y_\rho)\log X+o(\log X)\), uniformly. By reflection, the population at \(y_\rho\le y\) is controlled by twice the right-side density at \(1-y\), with the total count used at \(y=1/2\). On the intervals cut by
\[
 13/60,\quad 2/9,\quad 12/53,\quad4/17,\quad40/167,\quad6/25,\quad1/2,
\]
the respective counting exponents \(Q(y)\) sufficient here are
\[
 \frac{9y}{8(1-2y)},\quad\frac{9y}{6-7y},\quad
 \frac{6y}{4-5y},\quad\frac{15y}{10-13y},\quad
 \frac{9y}{6-8y},\quad\frac{15y}{8-5y}.
\]
Every \(4y-Q(y)\) is concave on its interval, so the minimum occurs at an endpoint. The minimum among these endpoint values is \(\delta_*\). Apply the fixed-abscissa estimates on a sufficiently fine finite mesh, bounding shell counts at their upper \(y\)-endpoint and weights at their lower endpoint. All height thresholds can then be met simultaneously. The strict margin \(\delta_*-\delta\) absorbs the mesh error, the density epsilon and the \(o(\log X)\) in the exponent. [Tao–Trudgian–Yang, zero-density theorems 11.16, 11.22 and 11.31](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html) · [Guth–Maynard](https://annals.math.princeton.edu/2026/203-2/p06)

Second, for every real frequency \(|u|\le U_*(T)\), the contribution in (1) from \(64w(T)<y_\rho<13/60\) has absolute value \(O(e^{-cLw(T)})\). On \(64w< y\le1/8\), Huxley's count is \(O(L^{44}\exp((24/13)L y))\); summing the radial weights by parts gives a factor \(O(L^{44}\exp(U_*/2-L-(U_*-(24/13)L)64w))\). Since \(U_*=(2+o(1))L\) and \(U_*/2-L=(2+o(1))Lw\), this decays exponentially in \(Lw\). Use monotonicity of the unsigned summands to take \(u=U_*\). On the compact range \(1/8\le y\le13/60\), the density coefficients \(9/(6-7y)\) on \([1/8,1/5]\) and \(9/[8(1-2y)]\) on \([1/5,13/60]\) are strictly below two. Finite meshes using this fixed gap give a power saving. The zero-free width gives \(y_\rho\ge w(T)\) eventually at every height up to \(T\); the bounded initial set satisfies this as \(w(T)\to0\). Bellotti's fixed-multiple census gives \(\#B_T=O(1)\), using a slightly larger strip and height to include boundaries. Therefore
\[
 |H_T^{\,e}(u)|\ll \exp\!\big((|u|-U_*(T))(1/2-w(T))\big).
 \tag{6}
\]
[Bellotti, zero-free region, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3) · [Bellotti, bounded edge count, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2)

## Height maxima and derivatives in frequency

Let \(X=2^j\), \(X/2\le T\le X\), and take \(A=6\) in (5). For large \(X\), all these bands are contained in \([ -V_X+1,V_X-1]\): on this shell \(L\le\log X\), \(Lw(T)\le(\log X)w(X)\), and \(U_*(T)\le 2L+5Lw(T)\). By reflection it suffices to consider positive frequencies. Sort the central labels of height at most \(X\) in nondecreasing order. Write \(F_m(u)=X^{-1}\sum_{i\le m} e^{iu\gamma_i}b_i(u)\), with \(b_i(u)=\cosh(d_i u)-1\). Each central sum with a real height cutoff is one such prefix, multiplied by \(X/T\in[1,2]\).

For any subset \(S\) of those labels, a family of nonnegative nondecreasing differentiable weights \(a_i\) on \([0,V_X]\), and constants \(|z_i|\le1\), finite expansion and integration by parts give
\[
 \int_0^{V_X}\left|\frac1X\sum_{i\in S}z_i a_i(u)e^{iu\gamma_i}\right|^2du
 \ll \frac1{X^2}\sum_{i,j\in S} a_i(V_X)a_j(V_X)
        \min\{V_X,2/|\gamma_i-\gamma_j|\}.
 \tag{7}
\]
Use \(V_X\) at a tie. The integration-by-parts bound follows because the product weight has total variation equal to its endpoint difference. Each kernel row is \(O((\log X)^2)\): within distance one there are \(O(\log X)\) labels by Riemann–von Mangoldt, and the unit shells beyond it contribute \(O(\log X)\sum_{1\le \ell\le X}1/\ell\). Thus (7) is at most \(O((\log X)^2 X^{-2}\sum_{i\in S}a_i(V_X)^2)\).

Pad the ordered list with zeros to a power of two. A prefix decomposes into at most \(O(\log X)\) binary intervals. Apply Cauchy–Schwarz to this decomposition, bound a prefix maximum by the sum of squared block contributions at all levels, and integrate. Blocks at each of the \(O(\log X)\) levels partition the list, so (7) acquires at most \(O((\log X)^2)\) additional loss. This works both for \(F_m\) and for \(X^{-1}F'_m\). For the latter, differentiate the finite sum; the two resulting families have coefficients \(i\gamma_i/X\) with weights \(b_i(u)\), and coefficients \(1/X\) with weights \(d_i\sinh(d_i u)\). Both endpoint weights are bounded by \(e^{V_Xd_i}\). By (5), absorbing the logarithms with an intermediate exponent, for every \(\delta<\delta_*\),
\[
 \int_0^{V_X}\left(\max_m |F_m(u)|^2+
                  X^{-2}\max_m |F'_m(u)|^2\right)du
       \ll_\delta X^{-\delta}.
 \tag{8}
\]

## A cover common to every moving band

Let \(0\le\eta<\delta_*/2\), and define \(E_\eta\) to be the positive \(\alpha\) at which the supremum in (3) fails to be \(o(T^{-\eta})\). Fix a compact scale interval \([a,b]\subset(0,\infty)\) and \(\varepsilon>0\). Partition \([0,V_X-1]\), with the last grid cell extended if necessary, into intervals \(J\) of length \(1/X\). For each prefix, the fundamental theorem of calculus and Cauchy–Schwarz imply
\[
 \sup_J |F_m|^2\le 2X\int_J |F_m|^2+
                              (2/X)\int_J |F'_m|^2 .
\]
Indeed, start at a point where the squared modulus is at most the cell mean. Taking the maximum in \(m\) before summing all cells gives, by (8), at most \(O_{\varepsilon,\delta}(X^{1-\delta+2\eta})\) cells where any prefix exceeds \(\varepsilon X^{-\eta}\).

Inside \([a,b]\), the substitution \(u=2\pi k\alpha\) has \(1\le k\ll_a\log X\) for this band. Each bad cell pulls back to an interval of length \(1/(2\pi kX)\). The \(s\)-dimensional covering cost in the shell is consequently
\[
 O_{a,\varepsilon,\delta}(X^{1-\delta+2\eta-s}\log X).
\]
The dyadic sum is finite for every \(s>1-\delta+2\eta\). Passing to the limsup of the covers, taking countably many thresholds and compact intervals, and sending \(\delta\uparrow\delta_*\), yields \(\dim_{\rm H}E_\eta\le 1-\delta_*+2\eta\). The \(k=0\) term vanishes identically and negative \(k\) give conjugates, so this estimate controls every integer harmonic. Take \(E=\bigcap_{n:\,1/n<\delta_*/2}E_{1/n}\). Its dimension satisfies (2), and for \(\alpha\notin E\) at least one positive exponent in (3) works. Equations (1), (5)–(6) and the intervening-strip estimate give (4) and the asserted convergence. This proof is a written analytic deduction from the cited results.
