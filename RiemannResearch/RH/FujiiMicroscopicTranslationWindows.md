# Shrinking translation windows in the signed Ford–Zaharescu interval law

Fix \(\alpha>0\), including a prescribed prime resonance. Count all occurrences of zeros \(\rho=\beta+i\gamma\) with \(0<\gamma\le T\), with analytic multiplicity. Put \(N=N(T)\), \(L=\log T\), \(x_\rho=\{\alpha\gamma\}\), and let
\[
 \mu=N^{-1}\sum_\rho\delta_{x_\rho},\qquad
 \nu=T^{-1}\bigl(\sum_\rho\delta_{x_\rho}-N\,dx\bigr).
\]
Here \(dx\) is probability Haar measure on the unit-period circle. For \(0\le\ell\le1\) set
\(I_b=[b,b+\ell)\) modulo one,
\(Z_\ell(b)=\nu(I_b)\) and \(G_\ell(b)=\int_{I_b}g_\alpha(x)\,dx\).
The density \(g_\alpha\) is the explicit bounded Ford–Zaharescu resonance density. Write \(k*Z_\ell(b)=\int k(v)Z_\ell(b-v)\,dv\). All constants below are uniform in \(\ell\); any supremum norm includes every center \(b\).

**Theorem.** Let \(k=k_T\) be any nonnegative circle probability density of bounded variation, and let \(V=|Dk|(\mathbb T)\) be its total variation. There is a sequence \(E_\alpha(T)\to0\), independent of \(k,\ell\), such that for all sufficiently large \(T\),
\[
 \sup_\ell\|k*(Z_\ell-G_\ell)\|_\infty
    \ \le\ E_\alpha(T)+C_\alpha V\,\frac{(\log L)^2}{L}.                 \tag{1}
\]
For each fixed \(1\le r<\infty\), with constants and a null sequence independent of the kernel and arc length,
\[
 \sup_\ell\|k*(Z_\ell-G_\ell)\|_{L^r(db)}
    \ \le\ E_{\alpha,r}(T)+C_{\alpha,r}V/L .                             \tag{2}
\]
Define \(a(k)=\int_{\mathbb T}\|v\|_{\mathbb T}k(v)\,dv\). To replace \(k*G_\ell\) by \(G_\ell\), add at most \(2\|g_\alpha\|_\infty a(k)\) to either right-hand side. Indeed translating either endpoint of the arc by \(v\) changes its density integral by at most \(2\|g_\alpha\|_\infty\|v\|_{\mathbb T}\).

In particular, take normalized Lebesgue density on a centered interval of length \(w=w(T)\le1\), with \(w\to0\). It has \(V\le2/w\) and \(a(k)\le w/2\). The signed asymptotic holds uniformly over all arc lengths and centers when \(wL/(\log L)^2\to\infty\). Uniformly in length in the translation \(L^r\) norm, every \(w\) with \(wL\to\infty\) suffices. The same conclusions hold for fixed compactly supported smooth probability profiles rescaled and periodized at width \(w\), since \(V=O(1/w)\) and \(a(k)=O(w)\). The estimates concern sharp arcs averaged over translations, including a sharp box average. An asymptotic at one prescribed unsmoothed center would require an additional argument.

## The approximation and the analytic inputs

Let \(F_H(x)=H^{-1}|\sum_{j=0}^{H-1} e^{2\pi ijx}|^2\) and \(J_H=F_H^2/\int F_H^2\), for integral \(H\ge2\). This even nonnegative Jackson kernel has mass one, Fourier degree \(2H-2\), and \(\int F_H^2\asymp H\). Define \(K_H(x)=H(1+H\|x\|_{\mathbb T})^{-4}\). The entire trigonometric extension satisfies, for real \(x,y\),
\[
 |J_H(x+iy)|\le C e^{C H|y|} K_H(x),\qquad
 \int_{\mathbb T}\|x\|_{\mathbb T}J_H(x)\,dx\ll H^{-1}.                 \tag{3}
\]
Use \(F_H(z)=H^{-1}(\sin(\pi H z)/\sin(\pi z))^2\) with removable values at the integers. Its finite expansion gives \(|F_H(z)|\ll H e^{C H|y|}\), and \(|\sin(\pi z)|\ge|\sin(\pi x)|\gg\|x\|_{\mathbb T}\) gives \(|F_H(z)|\ll H^{-1}\|x\|_{\mathbb T}^{-2}e^{C H|y|}\) away from them. Taking the smaller bound and squaring proves (3).

Let \(f_b(x)=\int k(v)\mathbf 1_{I_{b-v}}(x)\,dv\) and \(P_b=J_H*f_b\), convolving in \(x\). With \(\tilde k(x)=k(-x)\), \(f_b=\mathbf 1_{I_b}*\tilde k\), so \(P_b''=(\delta_b-\delta_{b+\ell})*D\tilde k*J_H\). Its nonzero Fourier coefficients satisfy \(|\widehat P_b(h)|\le1/(\pi |h|)\), uniformly in the kernel, length and center. Its constant is \(\ell\).

The [translated sharp-arc moment proof](FujiiTranslatedArcMoments.md) gives \(\sup_\ell\|Z_\ell\|_p\ll_\alpha p\) for \(1\le p<\infty\). The periodic centered primitive \(V_T\) with \(dV_T=\nu\) satisfies the same bounds. For the supremum-norm estimate we use Fujii's discrepancy bound \(D_\alpha(T)\ll_\alpha\log L/L\). Selberg's quarter-slope zero density together with reflection gives the following exponential tail for \(d_\rho=|\beta-1/2|\) under uniform sampling of actual occurrences:
\[
 \mathbb P_T(d_\rho>t)\ll e^{-cLt}\quad(t\ge0).
\]
Here \(N(T)\asymp TL\), and one may take a fixed positive \(c\) independent of \(T\). These three inputs concern the same zeros at the same height. [Fujii's bound in Ford–Soundararajan–Zaharescu, §1](https://arxiv.org/abs/0805.2745) · [Selberg's bound in Ford–Zaharescu, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

For a fixed constant \(A_\alpha\) covering the exponential in (3) at \(y=\pm\alpha d_\rho\), put \(Y_\rho=d_\rho^2 e^{A_\alpha H d_\rho}\). The exponential tail gives for every \(p\ge1\)
\[
 \|Y\|_{L^p(\mathbb P_T)}\ll(p/L)^2
      \quad\text{if }pA_\alpha H\le cL/2.                              \tag{4}
\]
To see this, sum over \(j\le Ld_\rho<j+1\) for integers \(j\ge0\). The \(p\)-th power moment is bounded by
\(C L^{-2p}e^{c/2}\sum_{j\ge0}(j+1)^{2p}e^{-cj/2}\le L^{-2p}(C' p)^{2p}\), using the exponential integral for the last inequality. No independence of \(d_\rho\) and \(x_\rho\) is used.

## Separating Landau's term from displacement

Extend \(P_b\) to its entire finite Fourier polynomial in \(z\). Replace each \(P_b(x_\rho)\) by \(P_b(x_\rho-i\alpha(\beta-1/2))\). Reflection in the critical line preserves the ordinate and multiplicity. Pairing signs cancels the first derivative term in Taylor's formula. From (3), the absolute summed replacement error divided by \(T\) is at most a constant depending on \(\alpha\) times
\[
 \frac NT \sum_{a\in\{0,\ell\}} \int |D\tilde k|(dv)\,
  \mathbb E_T\bigl[Y_\rho K_H(x_\rho-b-a-v)\bigr].                     \tag{5}
\]
The two endpoints are counted with multiplicity in this upper bound; the signed derivative formula itself takes their difference. The factor \(\alpha^2\) from the second derivative and the Taylor integration in \(y\) are included in the constant.

We next evaluate the replaced sum, divided by \(T\) and centered by \(N\ell/T\), uniformly in \(b,\ell,k\). For \(h>0\) the exponential for its \(h\)-th mode is \(X_h^{\rho-1/2}\) with \(X_h=e^{2\pi\alpha h}\). For \(h<0\), reflection makes the summed mode the complex conjugate of the corresponding positive mode. Ford–Zaharescu Lemma 1, equation (3.1), expresses the positive sum divided by \(T\) as
\[
 -\frac{\Lambda(n_h)}{2\pi\sqrt{X_h}}\,
      \frac1T\int_0^T e^{it\log(X_h/n_h)}dt
 +O\left(\frac{\sqrt{X_h}\log^2(2X_hT)}{T}
          +\frac{\log(2T)}{T\sqrt{X_h}\log X_h}\right),               \tag{6}
\]
where \(n_h\) is a nearest prime power. For each fixed \(h\) the integral average tends to zero unless \(X_h=n_h\), when it equals one. The resulting values are exactly the \(g_\alpha\) Fourier moments. By the existence of a power of two at most \(2X_h\) and at least \(X_h\), \(n_h\le 2X_h\). Thus the main term in absolute value is \(O_\alpha((h+1)e^{-\pi\alpha h})\), uniformly in \(T\). The same bound holds for the limiting term. If \(2\pi\alpha H\le L/2\), all \(1\le h\le2H\) satisfy \(\sqrt{X_h}\le T^{1/2}\). The remainders in (6) times the coefficient bounds sum to \(o_\alpha(1)\). Dominated convergence of the summable positive-mode majorant, followed by conjugation for the negative modes, then gives
\[
 \sup_{\ell,b,k}\left|
 T^{-1}\!\left(\sum_\rho P_b(x_\rho-i\alpha(\beta-1/2))-N\ell\right)
 -\int P_b(x)g_\alpha(x)\,dx\right|\longrightarrow0.                 \tag{7}
\]
It suffices here to compare the retained modes of the two polynomials. The error can converge slowly for certain fixed \(\alpha\); no Diophantine rate enters the conclusion. [Ford–Zaharescu, Lemma 1 and their explicit signed density](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

## Uniform in the endpoint translation

Take \(p=\lceil\log L\rceil\), \(q=p/(p-1)\), and \(H=\lfloor c_\alpha L/\log L\rfloor\), with \(c_\alpha>0\) sufficiently small for (4) and (7). For any center \(b\) and any \(1\le q\le2\),
\[
 \int (1+H\|x-b\|_{\mathbb T})^{-4q}\,d\mu(x)
       \ll_\alpha H^{-1}+D_\alpha(T)\ll_\alpha H^{-1}.                \tag{8}
\]
Indeed the level sets are arcs, the Haar integral is \(O(1/H)\), and the probabilities of these arcs under \(\mu\) differ from their Haar measures by at most the discrepancy. In particular \(\|K_H(x-b)\|_{L^q(\mu)}\ll_\alpha H^{1/p}\), uniformly in \(b\). Apply Hölder with (4) to (5), remembering \(N/T\asymp L\). The displacement costs \(O_\alpha(Vp^2H^{1/p}/L)=O_\alpha(V(\log L)^2/L)\).

For removal of \(J_H\), Young's inequality and the BV translation bound \(\|\tau_tk-k\|_1\le V\|t\|_{\mathbb T}\) give
\[
 \|k-J_H*k\|_1\ll V/H.                                                \tag{9}
\]
The original centered integral of \(f_b\) is \(k*Z_\ell(b)\), and that of \(P_b\) is \(J_H*k*Z_\ell(b)\) by evenness of \(J_H\). Since \(\|Z_\ell\|_\infty\ll_\alpha (N/T)D_\alpha(T)\ll_\alpha\log L\), their difference costs \(O_\alpha(V\log L/H)\). The corresponding difference on \(G_\ell\) costs \(O_\alpha(V/H)\), using \(\|g_\alpha\|_\infty<\infty\). Equations (5), (7) and (9) prove (1).

## Finite translation moments at logarithmic resolution

Fix \(1\le r<\infty\) and choose \(H=\lfloor c_{\alpha,r}L\rfloor\), with \(c_{\alpha,r}>0\) small enough for (7) and (4) at \(p=2r\). Put
\[
 B(b)=\mathbb E_T K_H(x_\rho-b),\qquad
 F(b)=\mathbb E_T\left[K_H(x_\rho-b)Y_\rho\right].
\]
The empirical identity \(d\mu=db+(T/N)dV_T\) gives, by periodic integration by parts,
\[
 \|B\|_{2r-1}\le \|K_H\|_1+(T/N)\|K_H'\|_1\|V_T\|_{2r-1}
             \ll_{\alpha,r}1 .                                       \tag{10}
\]
The tent-shaped distance profile defining \(K_H\) is absolutely continuous, has \(O(1)\) mass and total variation \(O(H)\), so the integration is valid also for the empirical atoms. Jensen under the probability proportional to \(K_H(x_\rho-b)\,d\mathbb P_T(\rho)\) gives
\[
 F(b)^r\le B(b)^{r-1}\mathbb E_T\left[K_H(x_\rho-b)Y_\rho^r\right].
\]
Cauchy–Schwarz on the positive measure \(K_H(x_\rho-b)\,db\,d\mathbb P_T(\rho)\) yields
\[
 \int F(b)^rdb\le
 \left(\int B(b)^{2r-1}db\right)^{1/2}
 \left(\|K_H\|_1\mathbb E_T Y_\rho^{2r}\right)^{1/2}
 \ll_{\alpha,r} L^{-2r}.                                              \tag{11}
\]
Minkowski applied to (5) now bounds the translation \(L^r\) norm of the displacement by \(O_{\alpha,r}(V/L)\). Finally (9) with the translated-arc moment bound gives \(O_{\alpha,r}(V/H)\) for Jackson removal on \(Z_\ell\), and the same for \(G_\ell\). Together with (7) this proves (2).

## A finite one-sided test for the full sharp-arc law

Put \(w=(\log L)^3/L\) and \(m=\lceil L\log L\rceil\). At each sufficiently large \(T\), take the cyclic grid of \(m\) equal cells; let \(\mathcal A_T\) consist only of arcs with grid endpoints and with at most \(\lceil mw\rceil+2\) cells. At this fixed \(\alpha\),
\[
 \sup_{b,\ell}|Z_\ell(b)-G_\ell(b)|\to0
 \quad\Longleftrightarrow\quad
 \max_{A\in\mathcal A_T}
        \left(\frac{\#\{\rho:x_\rho\in A\}-N|A|}{T}\right)_+\to0.      \tag{12}
\]
The number of short test arcs is \(O(L(\log L)^5)\). The criterion calls only for an upper bound on their centered counts.

Necessity follows from \(\|g_\alpha\|_\infty<\infty\) and \(\max_{A\in\mathcal A_T}|A|\le w+3/m\to0\). For sufficiency let the maximum on the right be \(\eta_T\). Enclose any half-open arc of length at most \(w\) in a half-open grid arc by rounding the two endpoints outward in a lift to the real line. Its length increases by at most \(2/m\). Positivity of the counting measure yields
\[
 V_T(b+h)-V_T(b)=Z_h(b)\le e_T,\qquad
 e_T=\eta_T+2N/(mT)=o(1),\qquad 0\le h\le w.                          \tag{13}
\]
Here \(V_T\) is the periodic mean-zero primitive with its half-open convention, and \(N/(mT)\ll1/\log L\).

Let \(G\) be the continuous periodic mean-zero primitive of \(g_\alpha\). Integrating the uniform forward box-average conclusion (1) over the arc length \(\ell\in[0,1]\) gives
\[
 \sup_b\left|w^{-1}\int_0^w V_T(b+v)\,dv-G(b)\right|=o(1),
\]
since \(\int_0^1 [V_T(u+\ell)-V_T(u)]\,d\ell=-V_T(u)\), with the same identity for \(G\). The forward box is a translate of the centered one and its first absolute translation moment is at most \(w\). Evaluating at \(b-w\) and using uniform continuity of \(G\) gives the corresponding backward box average at \(b\). By (13), the forward average is at most \(V_T(b)+e_T\), and the backward average is at least \(V_T(b)-e_T\). Therefore \(\sup_b |V_T(b)-G(b)|\to0\), which proves (12) for every sharp half-open arc by subtraction at its two endpoints. The grid maximum on the right remains a substantive estimate for the actual ordinates.

The estimates use analytic results of Fujii, Selberg and Ford–Zaharescu, together with the translated-arc moment argument. This is a written proof; it does not assert a proof-assistant verification of the analytic estimates.
