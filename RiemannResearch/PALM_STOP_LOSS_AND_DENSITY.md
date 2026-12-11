# Stop-loss, moving strips and the fixed Palm window

Fix a cumulative cutoff \(0<\gamma\le T\), with \(D=N(0,T]\). Let \(m_\rho\) be the analytic multiplicity of a complex zero and \(m_\tau=\sum_{\Im\rho=\tau}m_\rho\) the total number of occurrences at an ordinate. Put \(A(T)=\sum_\rho m_\rho^2\). For a positive unfolded strike \(q\), write \(P_T(q)\) for the per-occurrence stop-loss on unordered distinct labels and \(P_T^+(q)\) for its strictly positive-gap part.

## The exact scale

For \(T>1\) and \(D>0\), the native stop-loss satisfies
\[
  \frac{2D}{q}\bigl(P_T(q)-P_T^+(q)\bigr)-(A(T)-D)
  =\sum_\tau m_\tau^2-\sum_\rho m_\rho^2=:C(T).
\]
The left side removes different copies of the same complex zero. The right side counts ordered pairs of distinct complex zeros at the same ordinate. If \(\rho=\beta+i\tau\) with \(\beta\ne1/2\), its reflection \(1-\beta+i\tau\) has the same multiplicity. Together their two orientations contribute \(2m_\rho^2\) at every cutoff beyond \(\tau\).

For any set \(E\) of excluded roots, split \(C(T)\) into pairs with both roots retained and pairs touching \(E\). Denote the latter count by \(C_E(T)\). When \(E=\{\rho:|\Re\rho-1/2|>d\}\), write \(C_{\rm out}(T,d)\). Along every schedule \(T_j\to\infty\), \(d_j\to0\), Lean proves
\[
  \mathrm{RH}
   \quad\Longleftrightarrow\quad
  C_{\rm out}(T_j,d_j)<2\quad\text{for infinitely many }j .
\]
The criterion permits any analytic multiplicity on the critical line. Dyadic cumulative cutoffs \(T_j=2^j\) work. An isolated block \((2^j,2^{j+1}]\) discards the height of a fixed root for all sufficiently large \(j\), so the prefix convention is essential to the fixed-root lower bound.

## The moving radial zero detector

On a height interval \((a,b]\) and for \(d>0\), set the detector radius to \(2^{-d}\). At regular radii just above this value the signed reading \(W_{a,b}(r)\) is the number of right-side occurrences with \(\beta\ge 1/2+d\). Reflection gives the finite equivalence
\[
 \lvert W_{a,b}(r)\rvert<1
 \quad\Longleftrightarrow\quad
 C_{\mathrm{out}}^{\ge}((a,b],d)<2 .
\]
Here the superscript includes both vertical edges, in agreement with the detector. This applies to each dyadic scan. Applied to cumulative prefixes \((0,T_j]\) with positive \(d_j\to0\), the detector reading is below one at all sufficiently close outer radii for infinitely many \(j\) exactly when RH holds. The outer neighborhood may depend on \(j\).

## What the proposed estimates control

There is an unconditional estimate on a specific shrinking strip. Write
\[
 d_g(T)=\frac{(9/4)\log\log T+(3/4)g}{\log T}.
\]
For all sufficiently large \(T\) and all \(g\ge0\) simultaneously, \(C_{\rm out}(T,d_g(T))/D\le K e^{-g}\). The proof charges each ordered pair to an excluded occurrence. Its number of tied neighbors is bounded by the unit-scale Cauchy row, which is \(O(\log T)\). The wider Ingham estimate gives \(O(T e^{-g})\) excluded occurrences, and \(D\gg T\log T\). Taking \(g=\log\log T\) gives the explicit half-width \(3\log\log T/\log T\) and a relative error \(O(1/\log T)\). On exactly this strip and any cumulative schedule, the normalized count tends to zero unconditionally, whereas the absolute threshold above remains equivalent to RH.

* The horizontal multiplicity hypothesis (HMH) makes \(C(T)/D\to0\). A sparse upper bound on the actual second factorial coefficient (the average of the number of unordered pairs of labels in a microscopic count window) implies HMH and density one of simple critical zeros in both cumulative and dyadic counts. The sparse upper bound is an arithmetic premise.
* Write \(U_E\) for the number of excluded occurrence labels. Fujii's third-moment input gives the uniform finite-height estimate \(C_E(T)/D\le B\sqrt{U_E/D}\) for sufficiently large \(T\). A slope-\(a\) uniform Selberg density estimate then gives \(C_{\rm out}(T,d)/D\le K\exp[-(a/2)d\log T]\) throughout \(0\le d\le1/2\). Slope two gives exponent one. The dyadic one-log Ingham input supplies slope \(4/3\) and hence exponent \(2/3\). The project's dyadic zero-detector excess bound implies the needed one-log estimate. Each density statement uses its stated hypothesis.
* Thus for \(d(T)\to0\) with \(d(T)\log T\to\infty\), normalized deletion can vanish while a hypothetical fixed off-line pair contributes at least two to the same unnormalized deletion at all large heights. The published microscopic counting-moment estimate is [Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/html/2311.13441v2). The Lean statement names the third-moment input explicitly.

The [rank-one Pareto determinant criterion](RH/SparseParetoZeroMarks.lean) uses the same distinction in scale. For fixed nonzero mark frequency, its determinant difference multiplied by \(2\pi D\) is a nonnegative marked mass. Arbitrarily small absolute marked mass at arbitrarily large cutoffs is equivalent to RH. A bound for the mass divided by height does not establish that criterion.

## A comparison that would reach the Palm theorem

On the running-LCM tower use \(I_*=[0,1/64]\), a fixed finite set \(F\) of critical ordinates, and \(S_j=\sum_{\gamma\in F}\Delta_{N_j,\gamma,I_*}\). One sufficient new arithmetic input is that, for fixed \(K\ge0\) and \(b<2\), the absolute comparison
\[
 C_{\rm out}(T_j,d_j)\le b+K S_j
\]
holds for infinitely many \(j\). With this input, any off-line zero forces \(\Delta_{N_j,\gamma,I_*}\ge\varepsilon\) infinitely often at one fixed \(\gamma\in F\) and some \(\varepsilon>0\). If all those deficits tend to zero, RH follows. The normalized moment estimates above do not establish this comparison. Vanishing of the Palm deficit at every simple critical zero also remains open.

The proofs are in [StopLossAnalyticDiagonal](Analysis/StopLossAnalyticDiagonal.lean), [StopLossExteriorPairs](Analysis/StopLossExteriorPairs.lean), [StopLossBandMoments](Analysis/StopLossBandMoments.lean), [StopLossWideIngham](Analysis/StopLossWideIngham.lean), [StopLossRadialDetector](Analysis/StopLossRadialDetector.lean) and [ParetoPalmStopLossTransfer](RH/ParetoPalmStopLossTransfer.lean).

## Integrating all widths

Write \(\delta_\rho=|\Re\rho-1/2|\), \(L=\log T\), \(\ell=\log L\). With the same ordered pairs as \(C(T)\), define
\[
 \begin{aligned}
 W(T)
 &=\sum_{\substack{0<\Im\rho=\Im\sigma\le T\\\rho\ne\sigma}}
    m_\rho m_\sigma\max(\delta_\rho,\delta_\sigma)^2\\
 &=\int_0^{1/2} 2x\, C_{\rm out}(T,x)\,\mathrm dx .
 \end{aligned}
\]
Indeed an ordered pair survives in the exterior count precisely for \(0\le x<\max(\delta_\rho,\delta_\sigma)\). Integrating its indicator with weight \(2x\) gives the displayed square. The copy construction includes all \(m_\rho m_\sigma\) choices, even when both roots lie outside the strip. It excludes all pairs of copies of the same complex root.

Let \(E(T)=\sum_\rho m_\rho\delta_\rho^2\). Retaining just the reflected partner in each row gives
\[
 E(T)\le\sum_\rho m_\rho^2\delta_\rho^2\le W(T).
\]
Conversely, if every Cauchy row is at most \(B_T\), the two-row bound integrated against \(2x\,\mathrm dx\) gives \(W(T)\le 2B_T E(T)\). In particular \(B_T=B\log(T+3)\) is available unconditionally.

The [finite identities and absolute criterion](Analysis/WeightedCollisions.lean) apply to all cumulative schedules \(T_j\to\infty\). The sum is nondecreasing and one off-line root forces
\[
 W(T)\ge 2m_\rho^2\delta_\rho^2 \qquad (T\ge\Im\rho>0).
\]
Consequently RH is equivalent both to \(\liminf_j W(T_j)=0\) and to \(W(T_j)\to0\). The floor depends on displacement, so the unweighted tolerance of two does not transfer to this test.

## Rates and their assumptions

Write \(R=W/D\) and \(r=C/D\). For every split width \(d\),
\[
 W\le d^2 C+\tfrac14 C_{\rm out}(T,d).
\]
The first term covers pairs entirely inside the strip. The second uses the bound \(1/4\) for any squared radius. Take \(g=2\ell\) in the wide Ingham theorem, so \(d=(15/4)\ell/L\). The result for all sufficiently large cutoffs is
\[
 (L/\ell)^2R\le (15/4)^2r+K/\ell^2 .
\]
This choice belongs only to the proof of the bound. The definition of \(W\) is independent of the split.

| Available input | Bound for \(W/D\) | Lean status |
| --- | --- | --- |
| Cauchy rows and wide Ingham | \(O(\ell^2/L)\) | Unconditional |
| Fujii third count moment | \(O(\ell^2/L^2)\) | Requires `FujiiThirdMomentAt 2` |
| HMH | \(o(\ell^2/L^2)\) | Requires HMH, also follows from `SparseSecondUpper` |
| Uniform Selberg slope \(a>0\) and Cauchy rows | \(O(1/L)\) | Requires `UniformSelbergDensity a` |
| Uniform slope \(a>0\) and Fujii | \(O(1/L^2)\) | Requires both estimates |
| Uniform slope, Fujii and HMH | \(o(1/L^2)\) | Requires the three inputs, with the same sparse second-moment option |

For the first three rows, the [wide-band proof](Analysis/WeightedCollisionRates.lean) uses respectively \(r=O(L)\), \(r=O(1)\) and \(r=o(1)\). The latter also follows from Fujii and a vanishing fraction of adjacent ties. The [sparse second factorial premise](Analysis/SparseFactorialSimplicity.lean) asks that for every \(c>0\) there be one fixed \(r>0\) for which the dyadic average of \(\binom{N_{\mathrm{win}}}{2}\) at width \(r/\mathrm{scale}(T)\) is eventually at most \(cr\).

For the [uniform density bounds](Analysis/WeightedCollisionDensity.lean), a tail \(C_{\rm out}(T,d)/D\le A e^{-kLd}\) gives \(L^2 R\le 2A/k^2\). With slope \(a>0\) and Fujii, \(k=a/2\). The one-log dyadic Ingham estimate supplies \(a=4/3\), also via the dyadic detector excess hypothesis. Slope two would give \(k=1\). Combining the exponential bound with \(C_{\rm out}/D\le r\) gives the additional estimate
\[
 \frac{C_{\rm out}}D\le\sqrt{Ar}\,e^{-aLd/4},
 \qquad L^2R\le\frac{32}{a^2}\sqrt{Ar}.
\]
This retains the actual tie fraction and gives the last row under HMH.

**Published inputs.** The \(O(1/L^2)\) estimate is unconditional on paper. Selberg's \(a=1/4\) suffices, as stated in [Ford and Zaharescu, Lemma 2](https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf). Its count with both ordinate signs majorizes the needed positive count. [Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/pdf/2311.13441) gives the dyadic moment via Fujii with \(A=2\) and \(k=3\). These inputs give \(C_{\rm out}/D\le A' e^{-Ld/8}\), hence \(L^2R\le128A'\). Formalizing the two analytic inputs remains open in Lean.

## The marked determinant at the same cutoff

Use the rank-one hole parameter \(-1\) and define
\[
 M_u(T)=2\pi D\,\Re\left(\det(I-G_1)-\det(I-G_{\cosh(u(\beta-1/2))})\right).
\]
Here \(G\) uses the sampled macroscopic coordinate \(\gamma/T\). The [exact mark identity](RH/SparseParetoZeroMarks.lean) gives
\[
 M_u(T)=\sum_\rho m_\rho(\cosh(u\delta_\rho)-1)|f_0(\gamma/T)|^2 .
\]
For every fixed \(u\ne0\), [the two-sided comparison](RH/ParetoWeightedCollisionMarks.lean) gives positive constants independent of \(T>0\) with
\[
 c_u E(T)\le M_u(T)\le C_u E(T),\qquad
 a_u W(T)\le\log(T+3)M_u(T),\quad M_u(T)\le b_u W(T).
\]
The sum of the nonnegative ordinate terms \(m_\rho/(1+\gamma^2)\) is at most the all-sign reciprocal constant, which is less than \(1/17\). A nontrivial zero with \(|\gamma|\le4\) would contribute at least \(1/(1+\gamma^2)\ge1/17\) by itself. Hence the first feature is nonzero on the entire compact sampling interval \([0,1]\), by its conductor-two factorization. Its squared modulus has a positive minimum. The cosh defect is bounded below by \(u^2\delta^2/2\) and above by \(4(\cosh(|u|/2)-1)\delta^2\). These estimates give the uniform constants. The logarithm enters in passing from occurrence mass to pairs.

## What remains at absolute scale

Even \(W/D=O(1/L^2)\) permits \(W=O(T/L)\). The exact target is that for each \(\varepsilon>0\) and \(H\) some cumulative \(T\ge H\) has \(W(T)<\varepsilon\). Equivalently the normalized statistic must fall below \(\varepsilon/D\) cofinally. The same absolute condition for \(M_u\) suffices by its own RH criterion.

The [fixed-window transfer](RH/ParetoPalmStopLossTransfer.lean) allows an additive error \(e_j\to0\) and a constant \(K>0\). It suffices to establish either
\[
 W(T_j)\le e_j+K S_j \quad\text{or}\quad M_u(T_j)\le e_j+K S_j
\]
infinitely often, together with vanishing of all deficits in the fixed finite anchor set. Under the first comparison, any fixed off-line root forces one fixed anchor to have deficit at least \(m_\rho^2\delta_\rho^2/(K|F|)\) infinitely often when \(F\) is nonempty. This follows by reserving half the reflected charge for the error and applying the finite pigeonhole principle. Both arithmetic comparisons and the required vanishing remain open. Choose simple critical anchors when seeking vanishing, since a multiple critical zero already produces a positive deficit in this window.
