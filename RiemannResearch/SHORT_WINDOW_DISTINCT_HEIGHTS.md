# The short-window upper bound and the unweighted distinct-height question

Let \(L=\log T/(2\pi)\), \(S=TL\). Take \(0<\gamma\le T\) with analytic multiplicity. Denote by \(P_T(q)\) the positive-gap count over these occurrences in \(0<L(\gamma'-\gamma)\le q\), divided by \(S\). Write \(D_T(q)\) for the same count after replacing each occupied height by a single point. In this note \(D_T\) is the distinct pair count, not the ordinate-to-Landau transfer. Put \(C_T=S^{-1}\#\{(\rho,\rho'):\gamma=\gamma'\}\), counting ordered occurrences including self-pairs.

## The existential-width upper bound is a theorem about actual zeros

The [Lean definition](Analysis/MontgomeryPositiveGapDensity.lean#L68) asks, for every \(\varepsilon>0\), for a *fixed* \(R\ge1\) such that eventually
\[
 E_T(R):=\frac1T\sum_{0<\gamma,\gamma'\le T}
     (R/L-|\gamma'-\gamma|)_+\ \le\ R^2+\varepsilon R .
\]
The unconditional formula of Goldston, Lee, Schettler and Suriajaya in §6, immediately before (6.1), is precisely
\[
 E_T(R)=R^2+\pi^{-2}\log(2+R)+O(R^2/L)+O(\sqrt{\log(2+R)}),\qquad 0<R\le L .
\]
In particular, with one absolute implied constant, the height-independent upper error is \(o(R)\). Fix \(R\ge1\) so that it is at most \(\varepsilon R/2\). Then increase \(T\) so that \(R\le L\) and the remaining \(O(R^2/L)\) is at most \(\varepsilon R/2\). This discharges the proposition for the actual zeros. The formula retains diagonal pairs, ties, and the upper-height cutoff. GLSS obtain it from Propositions 1 and 2, the latter being Fujii's unconditional increment theorem. [GLSS, §§5–6](https://arxiv.org/html/2503.15449v4#S6) · [Existing Lean transfer from Fujii](Analysis/GLSSZeroCounts.lean#L201)

There is also a second-moment proof starting from the unshifted \(k=1\) Selberg approximation in Goldston's Theorem 8 (10.5). At fixed \(R\), compare the centered zero-count increment with the corresponding increment of Selberg's prime polynomial in \(L^2\). The two endpoint approximation errors cost \(O(1)\) in norm. The prime diagonal has limiting squared norm \(\pi^{-2}\int_0^{2\pi R}(1-\cos u)\,du/u=O(\log(2+R))\), and the finite-height boundary errors vanish at fixed \(R\). Thus the variance has a sublinear upper bound. [Detailed Selberg argument](CONTINUOUS_DPP_SPECTRAL_RIGIDITY.md#a-second-moment-proof-for-the-complete-zero-process) · [Goldston, Theorem 8](https://arxiv.org/pdf/math/0412313#page=21)

## What the triangle gives for a sharp pair count

For an individual positive gap \(d=L(\gamma'-\gamma)\), \(\int_0^R\mathbf 1_{\{d\le u\}}\,du=(R-d)_+\). Counting the two orientations of each positive pair gives the finite identity
\[
 E_T(R)=R C_T+2\int_0^R P_T(u)\,du .
\]
At \(R=1\), \(0\le C_T\le E_T(1)\ll1\) for large \(T\). At large fixed \(q\), put \(h=(\log(2+q))^{1/4}\), so that \(0<h\le q/2\) eventually. Monotonicity bounds \(2P_T(q)+C_T\) between the two secants
\[
 \frac{E_T(q)-E_T(q-h)}h
 \quad\hbox{and}\quad
 \frac{E_T(q+h)-E_T(q)}h .
\]
Their quadratic-part slopes are \(2q-h\) and \(2q+h\). The differences of the explicit logarithms, after division by \(h\), are \(O(1/q)\). Each remainder contributes \(O(\sqrt{\log(2+q)}/h+q^2/(Lh))\). It follows, with an absolute constant, that
\[
 \limsup_{T\to\infty}\left|P_T(q)+C_T/2-q\right|
 \ll (\log(2+q))^{1/4}
\]
for all sufficiently large fixed \(q\). The implied constant is independent of \(q\). In particular
\[
 \lim_{q\to\infty}\limsup_{T\to\infty}\left|P_T(q)/q-1\right|=0,\qquad
 \limsup_{q\to\infty}\limsup_{T\to\infty} D_T(q)/q\le1 .
\]
These are large-width results. At a prescribed rational \(q>0\) the GLSS error survives the height limit; the same secant argument does not determine \(D_T(q)\).

## The remaining arithmetic question

The selected distinct-height law requires, for *every fixed* \(q\in\mathbb Q_{>0}\),
\[
 \lim_{T\to\infty}D_T(q)=\int_0^q[1-\operatorname{sinc}^2(\pi u)]\,du .
\]
By the [checked equivalence](Analysis/MicroscopicDistinctGapMomentTransfer.lean#L35) and the proved short-window upper bound this is equivalent, for the actual zeros, to full positive-gap Montgomery pair correlation with multiplicities. In particular it would give density-one simplicity on the critical line by GLSS Theorem 1. The proof of the first claim does not give this second claim.

Even a simple process with the correct logarithmic number variance need not have these distinct-pair limits. Independently displace each point of the stationary intensity-one sine process by \(+1/2\) or \(-1/2\), with equal probabilities. The resulting process is stationary and simple: coincidences would require an original pair exactly one unit apart, of zero probability by the absolutely continuous factorial measure on each bounded window, followed by countable exhaustion. Let \(K(x)=\operatorname{sinc}(\pi x)\). Independence of the marks on distinct points gives its pair density
\[
 \widetilde g(x)=1-\tfrac12K(x)^2-\tfrac14K(x-1)^2-\tfrac14K(x+1)^2 .
\]
Thus \(\widetilde g(0)=1/2\) by continuity, while the sine density has value zero. On small positive windows the respective cumulative masses are \(q/2+o(q)\) and \(O(q^3)\). Meanwhile the number variance on a window of length \(R\) is \(R-\int (R-|x|)_+[1-\widetilde g(x)]dx\). Translating the two shifted terms back, using the 1-Lipschitz triangle and \(\int_\mathbb R K^2=1\), bounds the absolute difference from sine number variance by \(1/2\), uniformly in \(R\). Both processes therefore have the same leading coefficient \(1/\pi^2\). This example tests the logical sufficiency of the variance data. The distinct-height law for zeta itself remains open.
