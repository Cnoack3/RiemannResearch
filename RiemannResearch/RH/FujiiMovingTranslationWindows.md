# Signed counts in moving translation windows at a fixed angular scale

Let α ≠ 0 be fixed, T ≥ 3, L = log T and e(u)=exp(2πiu). Every sum is over positive ordinates of actual zeta zeros with multiplicity. For the half-open circle arc I of any length and its translate I+u, set
\[
 Z_{T,I}(u)=\frac{\#\{\gamma\le T:\{\alpha\gamma\}\in I+u\}-N(T)|I|}{T},
 \qquad G_I(u)=\int_{I+u} g_\alpha(v)\,dv .
\]
Here \(g_\alpha\) is the Ford–Zaharescu signed density, zero at nonresonant scales. The results below hold at every prescribed scale, including prime-log resonances. Constants may depend on the scale. This is an analytic deduction at the signed **T** normalization.

## Sharp arcs with a shrinking average over the origin

1. Fix any nonnegative smooth probability density \(\psi\) compactly supported on the real line. Periodize \(\psi_w(u)=w^{-1}\psi(u/w)\) on the circle. If \(w\to0\) and \(w\sqrt{\log T}\to\infty\), then
\[
 \sup_{I,u}|(\psi_w*Z_{T,I})(u)-G_I(u)|\longrightarrow 0 .
\]
For instance \(w=(\log T)^{-0.49}\) works at every fixed nonzero α. The smoothing is in the starting point of a true half-open interval. Its length can depend on T.

2. For the literal uniform average over a translation window, if \(w\to0\) and \(w\sqrt{\log T/\log\log T}\to\infty\), then
\[
 \sup_{I,u}\left|\frac1w\int_0^w Z_{T,I}(u+v)\,dv-G_I(u)\right|\longrightarrow0 .
\]
Both statements concern averages of the actual counts. The all-origin, unsmoothed signed interval conjecture at a prescribed α remains open.

## The low harmonics

It suffices by reflection to take α>0. For integer k≥1, put \(x_k=e^{2\pi\alpha k}\), \(b_k=\log x_k\), and \(a_{T,k}=T^{-1}\sum_{0<\gamma\le T} e(k\alpha\gamma)\). Write \(g_k=\int e(kv)g_\alpha(v)\,dv\), so \(g_k=-\Lambda(x_k)/(2\pi\sqrt{x_k})\) at an integer prime power and zero otherwise. For k≤c_αL with c_α small enough,
\[
 |a_{T,k}-g_k|\le C_\alpha k^2/L+E_{\alpha,k}(T)
     +C_\alpha\bigl(\sqrt{x_k}\log^2(2x_kT)+L/(\sqrt{x_k}\log x_k)\bigr)/T.
\]
The nonnegative near-resonance errors satisfy \(\eta_\alpha(T)=\sum_{k\ge1}E_{\alpha,k}(T)\to0\). This last convergence can depend on arithmetic properties of α.

In detail, zeros of equal positive ordinate pair under \(\rho\mapsto1-\overline\rho\). The character with \(x_k^{\rho-1/2}\) differs from the ordinate character by the factor \(\cosh(b_k(\beta-1/2))-1\) after summation. Selberg's positive-slope zero-density bound gives \(\#\{|\beta-1/2|>v:\,0<\gamma\le T\}\ll TL e^{-Lv/4}\). Integrating the derivative of \(v^2e^{b_kv}\) against this tail gives \(\sum|\beta-1/2|^2 e^{b_k|\beta-1/2|}\ll T/L\) when \(b_k\le L/8\). Taylor's inequality for cosh gives the term \(C_\alpha k^2/L\). Apply the uniform Landau formula to the paired sum. If \(n_k\) is the nearest prime power to \(x_k\ne n_k\), take
\[
 E_{\alpha,k}(T)=\frac{\Lambda(n_k)}{2\pi\sqrt{x_k}}\left|\frac1T
 \int_0^T e^{it\log(x_k/n_k)}\,dt\right|.
\]
Set it to zero at exact resonances, where the main term already equals \(g_k\). Each term tends to zero and is bounded by \(C_\alpha(1+k)e^{-\pi\alpha k}\). This proves the summable error claim. Negative modes follow by complex conjugation. [Ford–Zaharescu, Lemmas 1–2 and the resonant density](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

The low-harmonic estimate extends to \(2\pi|\alpha|k\le bL\) for every fixed \(0<b<8/7\). Choose \(b<a<8/7\). Baluyot’s Theorem 1.2.1, using Conrey’s mollifier method with \(\theta=a/2\), gives the uniform one-logarithm bound \(N(1/2+v,T)\ll_a TL e^{-aLv}\). By zero symmetry and integration of the derivative of \(v^2e^{bLv}\),
\[
 \sum_{0<\gamma\le T}|\beta-1/2|^2 e^{bL|\beta-1/2|}
 \ll_a TL\int_0^\infty(2v+bLv^2)e^{-(a-b)Lv}\,dv
 \ll_{a,b} T/L .
\]
Thus the same \(O_{\alpha,b}(k^2/L)\) displacement estimate applies throughout this band. Here \(x_k\le T^b\). Geometric summation gives \(O_{\alpha,b}(T^{b/2-1}L^2+L/T)=o(1)\) for the displayed Landau remainders, since \(b<2\). This increases the allowed frequency cutoff while giving the same powers of \(w\) in the estimates below. [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=25)

## Smooth window proof

The nonzero Fourier coefficients of any indicator of a circle arc are bounded by \(1/(\pi |k|)\), uniformly in endpoints. Multiplication by the smooth window adds a factor \(O_{\psi,M}((1+w|k|)^{-M})\). The horizontal-displacement contribution for \(k\le c_\alpha L\) is \(O_\psi(1/(Lw^2))\) by summation. The near-resonance sum costs \(O(\eta_\alpha(T))\). The sum of the remaining Landau errors is \(o_\alpha(1)\) uniformly in the window and arc, since \(x_k\le T^{1/8}\). At higher frequencies use \(|a_{T,k}-g_k|\ll L\); their total is \(O_{\psi,M}(L (Lw)^{-M})\), which vanishes for M>2 in the stated range. The Fourier expansions are absolutely summable after smoothing. Finally \(G_I\) has a Lipschitz constant at most \(2\|g_\alpha\|_\infty\) independent of I, so convolution changes it by \(O_{\alpha,\psi}(w)\).

## Uniform window proof

Let \(J_H\) be the normalized positive Jackson kernel of degree ≤H and first absolute moment \(O(1/H)\), constructed by squaring a Fejér kernel as in [the prescribed-scale dyadic proof](PrescribedScaleDyadicJointLaw.md). The uniform window has Fourier multiplier bounded by \(\min(1,1/(\pi w|k|))\). Consequently the truncated convolution \(J_H*\mathbf1_{[0,w)}/w\) and the interval indicator give a total low-mode displacement error \(O_\alpha(H/(wL))\). The near-resonance and Landau remainders are again \(o_\alpha(1)\), uniformly for H≤c_αL.

Fujii's discrepancy bound gives \(\sup_{I,u}|Z_{T,I}(u)|\ll_\alpha\log L\). The bias \(G_I\) is uniformly bounded. Translating a window by v changes its indicator on a set of measure at most \(2\|v\|_{\mathbb R/\mathbb Z}\), so its difference from Jackson convolution has \(L^1\) norm \(O(1/H)\). After division by w the total truncation error for \(Z_{T,I}-G_I\) is \(O_\alpha(\log L/(wH))\). With \(H=\lfloor\sqrt{L\log L}\rfloor\), the two errors combine to \(O_\alpha(\sqrt{\log L/L}/w)\). The difference between the averaged bias and its value at u is \(O_\alpha(w)\). This proves the second result. [Fujii's all-interval discrepancy bound, as stated by Ford–Soundararajan–Zaharescu](https://www.ford126.web.illinois.edu/wwwpapers/fsz.pdf)

For perspective, density \(1+\tfrac12\cos(2\pi jx)\) is a positive probability density on the unit circle. Each fixed nonconstant Fourier coefficient eventually vanishes and the Wasserstein distance to Haar is \(O(1/j)\). Yet multiplying its signed error on \([0,1/4)\) by j gives \(\sin(\pi j/2)/(4\pi)\), which oscillates. This example explains the logical gap between smooth-test or transport bounds and the raw signed interval conclusion. It is independent of any conjecture about actual zeros.
