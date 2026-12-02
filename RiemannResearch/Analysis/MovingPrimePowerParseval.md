# Moving prime-power Parseval and consecutive zeta gaps

List the ordinates of the nontrivial zeros with \(0<\gamma\le T\) in nondecreasing order as \(\gamma_0,\ldots,\gamma_{N-1}\). Each zero contributes its analytic multiplicity. Distinct zeros with the same ordinate occupy distinct ranks. Write \(L=\log T\), fix a prime \(p\), and put \(h=\log p\). All formulas below use genuine pairs or blocks within the cutoff.

## The three terms in the finite-height identity

For a finite array \(c_{ab}\), \(a,b\ge0\), and \(0\le\ell<N\), write \(J=N-\ell\) and set
\[
 P_j=\sum_{a,b}c_{ab}e^{ih(a\gamma_j-b\gamma_{j+\ell})},\quad
 Q_j=\sum_{a,b}c_{ab}e^{ih(a-b)\gamma_j},\quad
 E=\frac1J\sum_{j<J}|P_j|^2 .
\]
Let \(A_d=\sum_{a-b=d}c_{ab}\), \(D=\{a-b:(a,b)\in S\}\),
\(G=\sum_d|A_d|^2\), and
\[
 \chi_T(m)=N^{-1}\sum_{j<N}e^{imh\gamma_j},\qquad
 C_m=\sum_{\substack{d,e\in D\\d-e=m}}A_d\overline{A_e}.
\]
Then \(C_{-m}=\overline{C_m}\), \(C_0=G\), and
\[
 E-G=R_{\rm chron}+R_{\rm end}+\sum_{m\ne0}C_m\chi_T(m),
\]
where, with \(\Delta_j=P_j-Q_j\),
\[
 R_{\rm chron}=\frac1J\sum_{j<J}\big(2\Re(\Delta_j\overline{Q_j})+|\Delta_j|^2\big),
 \qquad
 R_{\rm end}=\frac{\ell}{N}\frac1J\sum_{j<J}|Q_j|^2-\frac1N\sum_{J\le j<N}|Q_j|^2 .
\]
Indeed, expanding the full diagonal mean gives \(\sum_m C_m\chi_T(m)\). The remaining two differences are obtained by inserting the valid-start diagonal average between the two means.

Put \(M=\sum|c_{ab}|\) and \(B=\sum b|c_{ab}|\). The unit-circle Lipschitz bound gives \(|\Delta_j|\le Bh(\gamma_{j+\ell}-\gamma_j)\). Since both moduli are at most \(M\),
\[
 \big||P_j|^2-|Q_j|^2\big|\le 2MBh(\gamma_{j+\ell}-\gamma_j).
\]
Their sum has the exact boundary representation
\[
 \sum_{j<J}(\gamma_{j+\ell}-\gamma_j)
 =\sum_{s<\ell}(\gamma_{J+s}-\gamma_s)\le\ell T ,
\]
and every index on the right is strictly below \(N\). The two terms of \(R_{\rm end}\) each belong to \([0,M^2\ell/N]\). Consequently
\[
 |R_{\rm chron}|\le\frac{2MBh\,\ell T}{N-\ell},\qquad
 |R_{\rm end}|\le \frac{M^2\ell}{N}.
\]
Each individual span is also at most \(T\). Thus its mean is at most \(T\min(1,\ell/J)\le 2\ell T/N\), by splitting at \(\ell=N/2\). In particular \(|R_{\rm chron}|\le 4MBh\,\ell T/N\) for every valid lag. With bounded \(M\), the chronological term tends to zero under \(\ell Bh=o(L)\), using \(N\sim TL/(2\pi)\). To control the endpoint term as well, \(\ell/N\to0\) suffices. This extra condition matters when \(B\) can be small. For instance, take \(\ell=N-1\) and \(Q(t)=1+e^{ih(t-\gamma_0)}\). Then \(B=0\), \(E=4\), and \(G=2\).

## Signed FMZ resonance and subcritical bandwidth

For \(m\ne0\) let \(y=|m|h\), \(x=e^y=p^{|m|}\). Complex conjugation supplies the negative modes from the positive modes. Put
\[
 b_p(m)=\frac{\log p}{2\pi\sqrt{x}},\qquad
 r_T(m)=\chi_T(m)+\frac{T}{N}b_p(m).
\]
In particular the signed expansion is
\[
 E=G+R_{\rm chron}+R_{\rm end}
 -\frac{T}{N}\sum_{m\ne0}C_m b_p(m)+\sum_{m\ne0} C_m r_T(m).
\]
Both sums are real when positive and negative \(m\) are paired. The coefficient on a nonzero power is \(\log p\), independent of its exponent.

**Direct published estimate.** FMZ Lemmas 1–2, at the exact prime power \(x\), give uniformly for \(0<y\le L/(50\log L)\)
\[
 |r_T(m)|\ll\frac1N\left[
   \sqrt{x}\log^2(2xT)+\frac{\log(2T)}{\sqrt{x}\,\log x}
      +\frac{Ty^2}{L}+\frac{T}{L^{10}}\right].
\]
Lemma 1 gives the exact-resonance main term for \(\sum x^\rho\) and the first two errors after division by \(\sqrt{x}\). Lemma 2 bounds the error from replacing \(\beta\) by \(1/2\). Thus the grouped remainder is bounded by the sum of this displayed envelope with weights \(|C_m|\). If \(H=\max_{d,e\in D}|d-e|h\) (set \(H=0\) for an empty support), then \(\sum_{m\ne0}|C_m|\le(\sum |A_d|)^2\le M^2\). The direct formula reaches \(H=L/(50\log L)\) with vanishing count-normalized remainder for bounded \(M\). [Ford, Meng and Zaharescu, Lemmas 1 and 2](https://arxiv.org/pdf/1511.06814)

**Repository estimates.** For a coefficient-sensitive bound set
\[
 W=\sum_{d\ne e}|A_d|\,|A_e|(1+|d-e|h)^2\le M^2(1+H)^2 .
\]
The unconditional uniform rational estimate, specialized to \(n=p^{|m|},\,m'=1\) and then conjugated, gives
\[
 \Big|\sum_{m\ne0} C_m r_T(m)\Big|
 \ll \frac TN\,\frac{(\log L)^2}{L}\,W.
\]
The estimate with the repository hypothesis \(\mathrm{UniformSelbergDensity}(1/4)\) gives \(\ll (T/N)W/L\). The bounds are uniform over the finite coefficient arrays. The signed main term has magnitude \(O(M^2/L)\), since \(h e^{-|m|h/2}\le 2/e\). Thus a fully unconditional repository range is \(H=o(L/\log L)\), along with the chronological and endpoint conditions above. More generally one can require the displayed weighted error to vanish even when some individual grouped frequencies lie beyond this band. [Unconditional log-log rate](ActualZeroLoglogRate.lean) · [Selberg-input uniform rational rate](ActualRationalFMZRate.lean)

**Classical widening.** Selberg's published one-log density estimate gives \(\#\{|\beta-1/2|>t\}\ll TL e^{-Lt/4}\) for \(0\le t\le 1/2\), by reflection. For \(y\le L/8\) reflection changes the complex Landau sum to its cosine-hyperbolic weight and yields
\[
 \left|\sum_{\rho}(x^{i\gamma}-x^{\rho-1/2})\right|
 \le \sum_{\rho}(\cosh(y|\beta-1/2|)-1)
 \ll TL\int_0^\infty y\sinh(yt)e^{-Lt/4}\,dt
 = O\!\left(TL\frac{y^2}{(L/4)^2-y^2}\right).
\]
Pairing by reflection is an identity of sums over all analytic occurrences. Combining this inequality with FMZ Lemma 1 gives \(r_T(m)=O((1+y)^2/L^2)\) on this band. For example the contour error \(\sqrt{x}\log^2(2xT)/N\ll T^{-15/16}L\) there. Consequently \(H=o(L)\) suffices analytically for bounded \(M\). The Lean theorem for this wider rate takes the classical Selberg estimate as a hypothesis. For any fixed lag with \(0\le a,b\le K(T)\), one has \(H\le2Kh\) and \(B\le KM\). This gives \(K(T)\log p=o(L)\) with the classical input and \(K(T)\log p=o(L/\log L)\) from the unconditional repository estimate. [Ford and Zaharescu, Lemma 2](https://arxiv.org/pdf/math/0405459) · [Reflection estimate in Lean](ActualZeroFMZComparison.lean)

## Critical two-term energies

Take a fixed \(d\ge 1\), \(J_d=N-d>0\), \(g_{jr}=\gamma_{j+r+1}-\gamma_{j+r}\), and
\[
 Z_j(u)=\exp\!\left(i\sum_{r=0}^{d-1}u_rg_{jr}\right),\qquad
 \Phi_T^{(d)}(u)=J_d^{-1}\sum_{j<J_d}Z_j(u).
\]
The repository transform is \((J_d/N)\Phi_T^{(d)}(u)\). For any \(q\in\mathbb C\) the valid-start mean energy is exactly
\[
 {\cal E}_T^{(d)}(u;q)=J_d^{-1}\sum_{j<J_d}|1-qZ_j(u)|^2
   =1+|q|^2-2\Re(q\Phi_T^{(d)}(u)).
\]
It follows that \({\cal E}(u;1)=2-2\Re\Phi\) and \({\cal E}(u;-i)=2-2\Im\Phi\). The latter polynomial is \(1+iZ_j\). These signs use the positive exponent in the gap characteristic function. For \(d=1,\ k\ge0\), the phase convention in the pair polynomial gives \(e^{-ikh(\gamma_{j+1}-\gamma_j)}\) at \((a,b)=(k,k)\). Conjugating the two-term polynomial preserves its squared norm and conjugates its coefficient. For \(k=0\) combine the two coefficients on the same monomial. At any integer vector \(\mathbf k\), the block character with \(u_r=k_r h\) is the product of successive endpoint prime characters of orders \(-k_r,+k_r\).

For a target \(\xi\in\mathbb R^d\), choose \(k_r=\lfloor L\xi_r/(2\pi h)+1/2\rfloor\). Shifted adjacent gaps telescope separately, so \(\sum_{j<J_d}g_{jr}\le T\). The error in the characteristic function is therefore at most
\[
 \frac{T}{J_d}\sum_{r<d}|k_rh-L\xi_r/(2\pi)|
 \le \frac{d hT}{2J_d}.
\]
The error for either energy probe is at most \(d hT/J_d\). This is \(O_d(h/L)\) for fixed \(d\), uniformly in \(\xi\). Fixed \(p\) suffices. For a varying prime, \(h=o(L)\) suffices for this rounding step.

## Exact remaining sine-Palm obligation

Let \(0=X_0<X_1<X_2<\cdots\) enumerate the right-hand points of the unit-intensity sine process under its Palm law at zero. With \(K(x)=\sin(\pi x)/(\pi x)\), \(K(0)=1\), its reduced Palm kernel is \(K(x-y)-K(x)K(y)\). Write
\[
 \psi_d(\xi)=\mathbb E^0\exp\!\left(i\sum_{r<d}\xi_r(X_{r+1}-X_r)\right).
\]
For a single gap there is an explicit Fredholm target. For \(s\ge0\),
\[
 \mathbb P^0(X_1>s)=\det(I-K^0_{(0,s)}),\qquad K^0(x,y)=K(x-y)-K(x)K(y).
\]
Indeed \(X_1>s\) is the reduced Palm void event in \((0,s]\). The count there has the law of a sum of independent Bernoulli variables with parameters equal to the restricted kernel eigenvalues. Its probability of zero is their product \(\prod_j(1-\lambda_j)\). [Hough, Krishnapur, Peres and Virág, Theorem 7](https://arxiv.org/abs/math/0503110)

For every fixed \(d\) and every \(\xi\), the needed limits are
\[
 {\cal E}_T^{(d)}(h\mathbf k(T,\xi);1)\longrightarrow 2-2\Re\psi_d(\xi),\qquad
 {\cal E}_T^{(d)}(h\mathbf k(T,\xi);-i)\longrightarrow 2-2\Im\psi_d(\xi).
\]
These conditions are necessary and sufficient for convergence of each fixed-dimensional unfolded gap law, by the finite-height identities, the rounding estimate, and the multivariate Lévy continuity theorem. Equivalently the existing rounded prime-gap transforms must converge to \(\psi_d(\xi)\), since \(J_d/N\to1\). Rational vectors suffice because the unfolded valid-start transforms have Lipschitz constant at most \(LT/(2\pi J_d)\to1\) in the \(\ell^1\) metric, and \(\psi_d\) is continuous. The Palm one-point intensity \(1-K(x)^2\) counts all partners of the origin. Nearest and successive partners require the joint ordered-point distribution.

For the adjacent real probe the two monomials have the same exponent difference, zero, and their grouped coefficients cancel exactly. The grouped FMZ error and the grouped Haar energy are both zero. The entire microscopic observable is in the chronological difference when \(k\log p\) is of order \(L\). The convergence to the displayed sine-Palm values remains open. [Arias de Reyna and Rodgers, Theorem 2 and §5.2](https://arxiv.org/html/2311.13441v2) · [Shirai and Takahashi, Theorem 1.7](https://doi.org/10.1016/S0022-1236(03)00171-X)
