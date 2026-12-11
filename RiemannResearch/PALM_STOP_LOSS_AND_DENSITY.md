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
