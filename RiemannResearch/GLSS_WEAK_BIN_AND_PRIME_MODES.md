# GLSS count asymptotics from consecutive prime-two modes

Write \(N=N(T)\) for all zero occurrences with \(0<\gamma\le T\), in order and counted with analytic multiplicity. For a distinct ordinate \(\tau\), let \(m_\tau\) count all its occurrences, including zeros at different real parts. Let \(N_0^s(T)\) count simple zeros on the critical line. Part I derives \(N_0^s(T)\sim N(T)\) from positive-gap PCC. Part II reaches the same conclusion via AH-Pairs, AH1 and AH2. The tests below impose no positive-gap limiting law. [GLSS I](https://doi.org/10.1112/mtk.70127) · [GLSS II](https://doi.org/10.1016/j.jnt.2026.05.010)

## The central bin of Part II

Use \(V=T\log T/(2\pi)\) and the paper's ordered central bin \((-1/4,1/4]\) above \(T/\log^2 T\), with \(P_0\) its count divided by \(V\). Write \(U\) for the raw count of pairs in this bin at unequal ordinates, \(L_0\) for all equal-ordinate ordered pairs at heights up to \(T/\log^2 T\), and \(B=P_0-U/V\). For every cutoff the counts satisfy
\[
 B+L_0/V=\sum_\tau m_\tau^2/V.
\]
As \(T\to\infty\), \(L_0/V=O(1/\log T)\) and \(B>1-\varepsilon\) eventually for every \(\varepsilon>0\). HMH, \(\sum_\tau m_\tau^2\sim N(T)\), is equivalent to the single upper requirement \(\forall\varepsilon>0\;\exists T_0\;\forall T\ge T_0,\ B(T)\le1+\varepsilon\). HMH implies the two simplicity conclusions in the GLSS count statement. The signed identity expressing \(M(P_0-1)\) in terms of the Part II remainders still contains \(P_0\). Rewriting it supplies no independent arithmetic estimate.

A sufficient way to keep the components separate is the following. For each \(\eta>0\), choose one positive even \(M\). For all sufficiently large \(T\) at that width require
\[
 R_\triangle/M\le\eta,\qquad 2E_M/M\ge-\eta,\qquad
 S_{1/2}/M+U/V\ge\tfrac12-\eta .
\]
Here \(E_M\) is the weighted sum of adjacent-bin errors and \(S_{1/2}\) the sum of the \(M\) positive half-integer bins. The identity \(R_\triangle=2E_M-(3/2-P_0)M+S_{1/2}\) gives \(B\le1+3\eta\). These inequalities permit cancellation, a one-sided aggregate in place of AH1's fixed-bin limits, and first-order accuracy in place of AH2's second-order constant. Their arithmetic verification is open. [Central-bin theorems](Analysis/GLSSCorrectedCentralBin.lean)

## Original consecutive edges in the moving band

Define the finite set of edges \(1\le j<N(T)\) using the physical gaps \(d_j=\gamma_{j+1}-\gamma_j\). For every integer \(H\ge1\) put
\[
 K_H(d)=\left|H^{-1}\sum_{a=0}^{H-1} e^{ia(\log2)d}\right|^2,\qquad
 S_H(T)=\sum_{j<N(T)} K_H(d_j).
\]
Expanding the square gives coefficient \((H-|k|)/H^2\) on \(e^{ik(\log 2)(\gamma_{j+1}-\gamma_j)}\) for \(|k|<H\). Estimating the score from prime arithmetic therefore requires the joint phase at two *successive* occurrences. A Landau mean at a single ordinate supplies a different sum.

Let \(S_H^{\rm in}(T,g)\) sum over original edges whose two occurrence labels belong to the repository's wide Ingham band. Its half-width for large \(T\) is \(((9/4)\log\log T+(3/4)g)/\log T\). Removing an exterior label creates no new edge in this sum. If \(X_T(g)\) is the number of exterior labels, then for every real \(T,g\) and every positive integer \(H\),
\[
 0\le S_H(T)-S_H^{\rm in}(T,g)\le2X_T(g).
\]
The proof charges at most two original edges to each exterior label and uses \(0\le K_H\le1\). For every eventually nonnegative function \(g(T)\), the normalized error tends to zero uniformly over **all** positive \(H\). For each fixed \(T\), \(S_H(T)\to A(T)=\sum_\tau(m_\tau-1)\) as \(H\to\infty\). Every actual consecutive physical gap is at most 8, below the first positive period \(2\pi/\log 2\). Thus the only resonant original edges are exact ties. [Prime-two and exterior theorems](Analysis/GLSSPrimeTwoBand.lean)

The same finite \(2X\) bound holds for **any** set of \(X\) deleted occurrence labels. In particular the equivalence below holds in any strip with \(o(N)\) exterior labels. Selberg’s unconditional one-log density estimate and reflection give \(X/N\ll e^{-w/4}\) for a strip of half-width \(w/\log T\) (include the boundary). Thus any \(w(T)\to\infty\), however slowly, suffices; taking \(w=o(\log T)\) makes the strip shrink. The finite comparison also allows a radius constant \(w=w(\varepsilon)\) chosen sufficiently large for each tolerance before \(T\) increases. The classical Selberg estimate is an external analytic input for this sharper strip. [Simonič, explicit version of Selberg’s density estimate](https://arxiv.org/abs/1910.08274)

For each such \(g\), \(N_0^s(T)/N(T)\to1\) is equivalent to
\[
 \tag{*}
 \forall\varepsilon>0\quad\exists T_0\quad\forall T\ge T_0\quad
 \exists H=H(T,\varepsilon)\ge1:\quad S_H^{\rm in}(T,g(T))<\varepsilon N(T).
\]
No rate or common choice of bandwidth is required. This is an open estimate for the zeta ordinates.

## Why the same test suffices for HMH

Let \(E=\sum_\tau m_\tau(m_\tau-1)\) be the ordered collision excess and \(Q_3=\sum_\tau m_\tau^3\). Weighted Cauchy–Schwarz gives
\[
 E^2\le A\sum_\tau (m_\tau-1)m_\tau^2\le A Q_3 .
\]
Fujii's published bound implies \(Q_3(T)\ll N(T)\) for the actual zeta ordinates without RH. Here are the cutoff details. On a dyadic block \(Y<\tau\le2Y\), set \(h=1/\log Y\). For \(t\in[\tau-h,\tau)\), the count \(n_h(t)=N(t+h)-N(t)\) includes the whole fibre at \(\tau\). At each \(t\), the sum of the cubes of the included fibre sizes is at most \(n_h(t)^3\). Finite summation and integration give
\[
 h\sum_{Y<\tau\le2Y}m_\tau^3
 \le \int_{Y-h}^{2Y}n_h(t)^3\,dt \ll Y .
\]
Corollary 35 of Arias de Reyna and Rodgers supplies the bound on \([Y,2Y]\); on \([Y-h,Y]\) use \([Y/2,Y]\) and its larger width \(1/\log(Y/2)\). Summation of \(O(Y\log Y)\) over dyadic blocks and \(N(T)\sim T\log T/(2\pi)\) give the claim.

The same argument gives a stronger quantitative paper corollary. Fix any integer \(p\ge2\). Corollary 35 at order \(p+1\) bounds \(Q_{p+1}=\sum m_\tau^{p+1}\ll_p N\). Hölder applied with weights \(m_\tau-1\) gives \(E\le A^{1-1/p}Q_{p+1}^{1/p}\). Thus for every fixed \(p\ge2\), \(E/N\ll_p(A/N)^{1-1/p}\). The constant may depend on \(p\). The new Lean inequality is the \(p=2\) case.

Consequently HMH, the three GLSS count asymptotics, density one of simple critical zeros, \(A/N\to0\), and (*) are equivalent for the actual zeros. In Lean the analytic input is exposed as a single translated third count moment at physical width \(2/\log T\). To match the prefix-window formulation, sum Corollary 35 over dyadic origin blocks up to \(T\). On each block \([Y,2Y]\) use width \(2/\log Y\ge2/\log T\); the fixed initial segment is bounded. Truncating to copies of height at most \(T\) decreases the count. The remaining deductions are in the repository. [Fujii as stated in §5.3, Theorem 34 and Corollary 35](https://arxiv.org/html/2311.13441v2#S5.SS3) · [Finite inequality and transfer](Analysis/GLSSHorizontalThirdMoment.lean)

## What is known about the upper bound in (*)

* **Adaptive bandwidth.** For every \(T\) with \(N(T)>0\) and every \(\eta>0\), all sufficiently large \(H\) satisfy \(S_H/N<1-N_0^s/N+\eta\), since \(A\le N-N_0^s\). The published simple-critical proportion \(\liminf N_0^s/N\ge0.407511457\) therefore gives \(S_H/N<0.592488543+\varepsilon\) for every \(\varepsilon>0\), every sufficiently large \(T\), and all sufficiently large \(H\) depending on \(T,\varepsilon\). The same holds in band. A finite sufficient choice for the approximation error below \(\eta\) when \(N>0\) is \(H>40\sqrt{\sum_{d_j>0}d_j^{-2}/(\eta N)}\), by the repository’s reciprocal-gap bound. [Pratt, Robles, Zaharescu and Zeindler, §8](https://doi.org/10.1007/s40687-019-0199-8)
* **Prescribed bandwidth.** Put \(H(T)=\lceil\log T/\log2\rceil\). Let \(G(T,H)\) count original edges with \(H(\log2)d_j/2\ge\pi\). For every \(H>0\),
  \[
  S_H+\bigl(1-(1+\pi)^{-2}-65/H^2\bigr)G(T,H)\le (N(T)-1)_+ .
  \]
  The estimate uses the repository's sinc comparison and \(|\sin x|\le\min(1,x-\pi)\) for \(x\ge\pi\). Theorem 1 of Simonič, Trudgian and Turnage-Butterbaugh supplies some \(c>0\) and \(\lambda>1\) with lower limiting fraction at least \(c\) of edges larger than \(\lambda\,2\pi/\log T\). A last edge crossing the cutoff changes the count by at most one. These edges enter \(G\). Hence \(\limsup_{T\to\infty} S_{H(T)}(T)/N(T)\le1-[1-(1+\pi)^{-2}]c<1\). The published density input and its asymptotic substitution are external to the finite Lean bound. [Theorem 1](https://arxiv.org/abs/2010.10675)
* **Sharp upper bound when both parameters are free.** For every cutoff with `N>0`, the maximum normalized score over positive widths is `(N-1)/N`, attained at `H=1`. Its infimum is `A/N`. At a fixed positive width the height limit is one. In fact, summing the pointwise sinc deficit over the original consecutive gaps gives
  \[
  0\le (N-1)_+-S_H(T)\le (H\log 2/2)T \qquad (T\ge0).
  \]
  The span of those gaps is at most \(T\). Thus \(H=o(\log T)\) suffices for convergence to one by the Riemann–von Mangoldt count. This allows \(H\to\infty\), for example \(H=\lfloor\sqrt{\log T}\rfloor\). The joint upper limit is one, also in the wide Ingham band by uniform exterior deletion. The prescribed and adaptive bounds above use different orders of quantification.
* **The prescribed width has a positive lower limit as well.** The small-gap part of Simonič–Trudgian–Turnage-Butterbaugh, Theorem 1, gives constants \(0<\mu<1\) and \(c_->0\) with lower limiting fraction at least \(c_-\) of gaps \(d_j\le 2\pi\mu/\log T\). Dropping the edge crossing the cutoff costs at most one. Fix \(\nu\in(\mu,1)\). For \(H=\lceil\log T/\log2\rceil\), these gaps eventually have \(H(\log2)d_j\le 2\pi\nu\). The finite theorem `short_edge_score_floor` gives a constant \(\delta(\nu)>0\) on every such edge, so \(\liminf S_H/N\ge\delta(\nu)c_->0\). The same conclusion holds in band. The gap-density input here is the [published Theorem 1](https://arxiv.org/abs/2010.10675).
* **Stop-loss.** For a positive strike \(q\), a zero gap contributes exactly \(q\) to the adjacent put. A linear upper bound \(Cq\) permits a positive tie fraction. To meet (*), one needs the normalized tie fraction to tend to zero. An estimate \(o(q)\) in the repository's successive small-strike and large-height criterion would suffice. [Original-edge shortfall](Analysis/InghamBandTieDensity.lean)

The different quantifier needed to remove every exception is visible in the same score. The repository proves that at arbitrarily large \(T\) the existence of one \(H\) with the **unnormalized unrestricted** \(S_H(T)<1\) is equivalent to RH together with simplicity of every nontrivial zero. A normalized density limit allows finitely many exceptional zeros. PCC and this unnormalized bound remain open. [Exact global criterion and reciprocal-gap bound](Analysis/PrimeTwoCollisionWindow.lean)

### Lower bounds from adjacent stop-loss

The adjacent stop-loss gives a quantitative lower bound at prescribed width. Write \(u_j=(\log T)d_j/(2\pi)\) and \(P_T(q)=N^{-1}\sum_{j\in\mathrm{band}}(q-u_j)_+\). Choose \(\mu<q<\nu<1\), where the published small-gap proportion below \(\mu\) is at least \(c_-\) in the lower limit. At logarithmic width the support of the put eventually lies inside prime-two angles of size \(2\pi\nu\). The two finite bounds `short_edges_le_band_stopLoss` and `band_score_ge_stopLoss` then give
\[
 \liminf_{T\to\infty} P_T(q)\ge (q-\mu)c_-,
 \qquad
 \liminf_{T\to\infty}S_H^{\rm in}/N\ge \delta(\nu)(1-\mu/q)c_->0 .
\]
The original band loses at most two edges per exterior label. The published theorem counts gaps of size zero as well.

For the simplicity question, let \(P_T^+(q)\) be the same put on strictly positive original band gaps and let \(A_{\rm in}\) count adjacent ties there. For every \(q>0\), `originalBandShortfall_split` gives the exact difference \(P_T(q)-P_T^+(q)=q A_{\rm in}/N\). Thus at **one fixed positive strike**, density one is equivalent to the lower bound \(P_T^+(q)\ge P_T(q)-\varepsilon q\) eventually for every \(\varepsilon>0\). This arithmetic estimate is open.

There is an unconditional numerical lower bound for the strict adjacent put. If \(J_+\) is the set of strictly positive retained edges, put–call parity yields
\[
 P_T^+(q)=q |J_+|/N - N^{-1}\sum_{j\in J_+}u_j
             +N^{-1}\sum_{j\in J_+}(u_j-q)_+.
\]
Their total physical length is at most \(T\). Across the full list each distinct ordinate contains at most one simple critical zero, and there is one positive edge between successive distinct ordinates. Deleting exterior labels costs at most \(2X_T=o(N)\) such edges in the wide band. Hence \(|J_+|\ge N_0^s-1-2X_T\) for positive count. The Riemann–von Mangoldt formula and [Pratt–Robles–Zaharescu–Zeindler, §8](https://doi.org/10.1007/s40687-019-0199-8) give, for every fixed \(q>0\),
\[
 \liminf_{T\to\infty} P_T^+(q)\ge \max(0,0.407511457q-1).
\]
The finite put–call parity and tie identities are in [InghamBandTieDensity](Analysis/InghamBandTieDensity.lean).
The finite bound `strict_band_stopLoss_lower` in [GLSSPrimeTwoBand](Analysis/GLSSPrimeTwoBand.lean) retains the exterior count and the physical span. The numerical corollary uses the external simple-critical proportion.
