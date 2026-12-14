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

**Written theorem.** The power rates (3) and (4) in this argument are stronger than the Lean convergence statements below. There is a set \(E\subset(0,\infty)\) with
\[
 \dim_{\rm H} E\le\frac{32447}{56947}=0.569775\ldots
 \tag{2}
\]
such that for every fixed \(\alpha>0\) outside \(E\) there exists \(\eta(\alpha)>0\) with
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

## Lean proof for the actual sums

[CircleHarmonicLimits](../Analysis/CircleHarmonicLimits.lean) gives the all-height statement with \(U_g=(2L-g)/(1-2w)\). The single exceptional set works for **every** diverging surplus. Since \(U_*-g=U_{(1-2w)g}\) and \(1-2w\to1\), this includes the convention in the theorem above. At the exact ceiling, Lean retains a signed list thinner than \(64w\). The proof proceeds as follows.

1. [HarmonicExponentialGram](../Analysis/HarmonicExponentialGram.lean) uses a translated interval in place of integration by parts in (7). For \(V\ge1\), average the integrals of the nonnegative square on \([s-1,V+s]\) over \(0\le s\le1\). Each such interval includes \([0,V]\). For a pair \(q=z_i+\overline{z_j}\), the exact multiplier is
   \[
   I_q(0,1) I_q(-1,V),\qquad I_q(a,b)=\int_a^b e^{qt}\,dt.
   \]
   Both the trivial bound and \(q I_q(a,b)=e^{qb}-e^{qa}\) hold at ties. Using both gives
   \[
   |I_q(0,1)I_q(-1,V)|\le
   (V+2)\frac4{4+(\gamma_i-\gamma_j)^2}
   e^{(V+1)(|\Re z_i|+|\Re z_j|)}.
   \]
   The actual Cauchy row bound from the unit-interval count and the symmetric Schur estimate finish the integral bound. No gap or simplicity assumption enters.
2. [HarmonicHeightBlocks](../Analysis/HarmonicHeightBlocks.lean) assigns each occurrence the number of distinct zeros at strictly lower height. Slots can contain several copies or be empty. A prefix of length equal to the number of distinct zeros up to \(T\) includes exactly the occurrences through \(T\). The value and derivative of the normalized row have coefficient bounds \(1/X\) and \(2\). With \(X=2^{j+1}\) and grid width \(2/X\), the combined cost factor is \(1+4\cdot4=17\).
3. [HarmonicCentralLimit](../Analysis/HarmonicCentralLimit.lean) takes the supremum of the actual cutoff over the shell to construct the grid. The diagonal saving absorbs all four logarithms in the maximal estimate. [HarmonicCover](../Analysis/HarmonicCover.lean) covers **all prefixes** on the full band. For \(z=i\gamma\), even the unrestricted diagonal is bounded by \(N(X)\), so the exceptional dimension for the ordinary ordinate sum divided by \(T\) is zero, unconditionally. The unprojected central correction has the unconditional exceptional bound \(731/1095\) by Ingham, or \(32447/56947\) under the six fixed-abscissa estimates.
4. [HarmonicEdgeList](../Analysis/HarmonicEdgeList.lean) writes \(r=L(y-w)\). The compact estimates and Huxley, together with the bounded edge count and zero-free region, give
   \[
     \#\{y<13/60,\ r\le t\}\le C e^{1.99t}\quad(t\ge0).
   \]
   For every \(|u|\le U_*\), a single normalized term costs at most \(e^{-2r}\). The finite layer-cake identity therefore bounds the normalized sum over \(b<y<13/60\), for \(w\le b<13/60\), by
   \[
       200C\,e^{-L(b-w)/100}.
   \]
   Taking \(b=w+\log L/L\) gives \(O(L^{-1/100})\) for this intervening strip. Since \(Lw/\log L\to\infty\), this list is eventually contained in \(y\le(1+\eta)w\) for each fixed \(\eta>0\), and its cardinality is bounded. The estimate applies to the intervening strip only. The central convergence used here has no asserted rate.
5. [HarmonicCutoffTransfer](../Analysis/HarmonicCutoffTransfer.lean) proves the exact split and the endpoint equivalence. With the thin list from step 4, the full correction converges uniformly to zero at the exact cutoff if and only if the signed sum on this list does. At \(U_g\), each list term costs at most \(e^{-g/2}\), so every diverging surplus suffices. Taking \(g=\log L\) gives \(U_g-2L\to+\infty\). Only the difference includes the zero mode. Each individual sum before normalization at zero is \(N(T)\).

The main theorem takes the central density profile, the Tao–Bourgain compact profile, Huxley's uniform estimate, Bellotti's bounded count and Bellotti's asymptotic nonvanishing as explicit inputs. For the compact profile see [Table 11.1](https://teorth.github.io/expdb/blueprint/zero-density-chapter.html), including the Bourgain branch. The elementary cover, the paired integral, the derivative bound, actual height prefixes, and signed endpoint comparison are proved in Lean. The stronger positive power rate (3) above remains a written argument. A prescribed scale need not lie outside the exceptional set.

## A necessary and sufficient zero-free condition at the exact endpoint

[HarmonicEndpointJumps](../Analysis/HarmonicEndpointJumps.lean) identifies the remaining obstruction without taking absolute values of a sum across different ordinates. Define the condition
\[
  \text{for every } R>0,\ \text{eventually for all }0<\gamma\le T,\quad
       y_\rho>w(T)+\frac{R}{\log T}. \tag{9}
\]
This is stronger than exclusion through \(w(T)\) alone. There is no claim here that (9) has been established.

**Necessity at any one positive scale.** Suppose the correction tends to zero uniformly through the unshortened band at one fixed \(\alpha>0\) and at all sufficiently large real heights. Put \(p=2\pi\alpha\). Assume an occurrence \(\rho\) violates (9) at \(T\), and write \(Y=\gamma\). It suffices to consider arbitrarily large \(Y\), since each fixed finite initial segment has positive minimum distance from the edges and \(w(T)+R/\log T\to0\).

Choose \(Y/2\le S<Y\) including every ordinate strictly below \(Y\) and no occurrence at \(Y\). There are only finitely many ordinates to consider. Write \(A=1/2-w(T)\) and take the harmonic
\[
      u=p\left\lfloor\frac{\log S}{pA}\right\rfloor .
\]
Since \(w\) eventually decreases, this mode is eligible at both \(S\) and \(Y\). For large \(Y\), it has \(0\le u\le4\log T\), and
\[
     u d_\rho\ \ge\ \log S-p/2-4R .
\]
Write \(J_T=T H_T\). The jump is exactly
\[
  J_Y(u)-J_S(u)=e^{iuY}\sum_{\gamma'=Y}(\cosh(u d_{\rho'})-1).
\]
The sum on the right is nonnegative. Its modulus is at least \(Y e^{-p/2-4R}/4-1\) by the single offending copy, whereas the assumed transfer gives \(o(Y)\) by the triangle inequality. This proves (9) without density, simplicity, spacing, or a zero-free input.

**Sufficiency.** Suppose (9) holds and the central convergence and outer counting bound are available. For a fixed \(R>0\) take \(b=w+R/L\). The list is eventually empty by (9). The remaining outer strip costs at most \(200C e^{-R/100}\) uniformly on the exact band. First take the height limit and then let \(R\) increase. This proves convergence outside the set in (2), using the five stated analytic inputs.

Thus failure of (9) would preclude exact-cutoff transfer at **every** positive scale. Conversely, under the five inputs, convergence at a single positive scale implies convergence at every positive scale outside a common exceptional set of dimension at most \(32447/56947\). The argument depends on all real heights. A convergence statement at dyadic endpoints alone would not supply the two sides of a jump.
