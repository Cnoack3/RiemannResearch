# Prime phases of one zeta zero and a Hermitian soft edge

Choose a nontrivial zero occurrence uniformly among \(0<\gamma\le T\), with each analytic multiplicity retained. Write \(N=N(T)>0\), \(L=\log T\) and \(z_p=\exp(i\gamma\log p)\). The finite-dimensional phase vector converges, for each fixed finite set of primes, to independent uniform circle variables. This is the finite-coordinate projection of the repository's [actual infinite prime-torus theorem](../Analysis/ActualInfinitePrimeTorus.lean).

## A Hermitian observable with the Tracy–Widom law

Fix positive integers \(n,B\), and split the first \(D=B n(n+1)/2\) primes into disjoint sets \(P_{ij}\) of size \(B\), one for each \(1\le i\le j\le n\). Form the single random Hermitian matrix
\[
 H_{ii}=\sqrt{2/B}\sum_{p\in P_{ii}}\Re z_p,\qquad
 H_{ij}=B^{-1/2}\sum_{p\in P_{ij}}z_p\quad(i<j),\qquad
 H_{ji}=\overline{H_{ij}} .
\]
Every entry is evaluated at the *same* sampled ordinate. Define
\[
 Y_{n,B,T}=n^{1/6}\big(\lambda_{\max}(H)-2\sqrt n\big).
\]
Let \(H^{\mathrm H}_{n,B}\) denote the same function of \(D\) independent Haar phases. Let \(G_n\) be the unnormalized GUE, with independent \(N(0,1)\) diagonal entries and independent upper-triangular complex Gaussian entries with real and imaginary parts independent \(N(0,1/2)\). The lower triangle is obtained by conjugation.

**Theorem.** For each fixed \(n,B\), \(H\Rightarrow H^{\mathrm H}_{n,B}\) as \(T\to\infty\). For fixed \(n\), \(H^{\mathrm H}_{n,B}\Rightarrow G_n\) as \(B\to\infty\). More quantitatively, with an absolute constant \(C\),
\[
 \sup_x\left|\Pr\{\lambda_{\max}(H^{\mathrm H}_{n,B})\le x\}
                -\Pr\{\lambda_{\max}(G_n)\le x\}\right|
 \le C\,\frac{n(n+1)}{2\sqrt B}.
\]
Thus, for every real \(s\), with any \(B(n)\) for which \(n^2/\sqrt{B(n)}\to0\), in particular \(B(n)=n^5\),
\[
 \lim_{n\to\infty}\lim_{T\to\infty}\Pr\{Y_{n,B(n),T}\le s\}
   = F_2(s)=\det(I-K_{\rm Ai})_{L^2(s,\infty)},\qquad
 K_{\rm Ai}(x,y)=\int_0^\infty {\rm Ai}(x+t){\rm Ai}(y+t)\,dt .
\]

**Proof.** The matrix map is continuous on the finite torus. The continuous mapping theorem and joint Haar convergence give the first assertion. Under Haar the disjoint blocks are independent. Each diagonal summand \(\sqrt2\cos\Theta\) has mean zero and variance one. Whitening an upper-triangular summand gives \((\sqrt2\cos\Theta,\sqrt2\sin\Theta)\), with mean zero and identity covariance. The finite-dimensional CLT applied to each block, and independence, give the GUE limit at fixed \(n\).

For the quantitative estimate, successively replace the independent \(n(n+1)/2\) blocks by their Gaussian counterparts. Conditional on the other blocks, the event \(\lambda_{\max}\le x\) is the inverse image of the closed convex set \(\{A:A\preccurlyeq xI\}\) under an affine map from \(\mathbb R\) or \(\mathbb R^2\). The resulting set is convex for every realization of the other blocks. Bentkus's Berry–Esseen inequality for convex sets bounds the change in its conditional probability by \(400d^{1/4}\mathbb E|X|^3/\sqrt B\) with whitened summand \(X\) and \(d=1,2\). Here \(|X|\le\sqrt2\), so the bound is uniform in the other entries, \(n\) and \(x\). Telescoping proves the claim. [Bentkus, *On the dependence of the Berry–Esseen bound on dimension*](https://doi.org/10.1016/S0378-3758(02)00094-0)

The fixed-\(n,B\) largest-eigenvalue law under Haar has no atoms. Condition on all off-diagonal entries. The diagonal entries have a joint Lebesgue density, since each is a sum of independent variables having the arcsine density up to scaling. For fixed \(x\), the polynomial \(\det(H^{\mathrm H}_{n,B}-xI)\) in the diagonal entries has coefficient one on their product. Its zero set has Lebesgue measure zero. Hence convergence of the random matrices gives convergence of their largest-eigenvalue CDFs at every \(x\).

The GUE used here has matrix density proportional to \(\exp(-\operatorname{Tr}G_n^2/2)\). Johnstone–Ma use density proportional to \(\exp(-\operatorname{Tr}M^2)\), with center \(\sqrt{2n}\) and scale \(2^{-1/2}n^{-1/6}\). Multiplying their matrix by \(\sqrt2\) gives exactly the convention in the theorem. At \(s\ge s_0\) their error bound yields
\[
 \left|\lim_{T\to\infty}\Pr\{Y_{n,B,T}\le s\}-F_2(s)\right|
 \le C n^2/\sqrt B+C(s_0)n^{-2/3}e^{-s}.
\]
Taking \(B\ge n^{16/3}\) makes the block comparison error \(O(n^{-2/3})\). [Johnstone–Ma, Theorem 1](https://doi.org/10.1214/11-AAP819) · [Tracy–Widom, *Level-spacing distributions and the Airy kernel*](https://arxiv.org/abs/hep-th/9211141)

The continuity of every fixed-\(n,B\) Haar CDF upgrades the convergence as \(T\to\infty\) to uniform convergence of CDFs, by monotonicity and a finite quantile grid. In particular one can choose a simultaneous diagonal \(n(T)\to\infty\) with \(B(n)=n^5\). Quantitative Fourier estimates also give a specified schedule for the first-prime construction. [Explicit height bound](PrimeOrbitGUEExplicitHeight.md)

Johansson's square exponential last-passage model has rate-one weights and passage time \(G(n,n)\) from \((1,1)\) to \((n,n)\). Its centered variable \((G(n,n)-4n)/(2^{4/3}n^{1/3})\) has limit \(F_2\). This identifies the same KPZ one-point distribution for the constructed matrix-edge observable. Its matrix size \(n\) is chosen by the construction. This argument gives no corresponding law for a gap between actual zeta ordinates, their largest ordinate under a cutoff, or a KPZ height process. [Johansson, Theorem 1.6](https://arxiv.org/pdf/math/9903134)

## A Gaussian limit with the prime cutoff growing with height

Let \(K=K(T)\to\infty\), with \(\log K=o(\log\log T)\). For the first \(K\) primes, the actual occurrence statistic
\[
 X_{K,T}=\sqrt{2/K}\sum_{j=1}^K\cos(\gamma\log p_j)
 \quad\text{converges in distribution to }N(0,1).
\]
The restriction allows, for example, \(K=\lfloor\exp(\sqrt{\log\log T})\rfloor\). There is no centering by an uncomputed empirical mean.

**Proof.** Fix a positive integer \(r\). Expanding the \(r\)-th power gives a finite sum of characters with absolute coefficient sum at most \((2K)^{r/2}\). By unique factorization, a nonconstant character has frequency \(\pm v\), \(v=\log x>0\), \(x=a/b>1\) and \(a,b\le R=p_K^r=L^{o(1)}\). The last bound uses \(p_K\ll K\log(2K)\). We have \(1/R\le v\le\log R\), since \(\log(a/b)\ge(a-b)/a\). Constant characters have mean one under both laws.

The uniform Landau formula for \(\sum x^\rho\), divided by \(\sqrt{x}N\), bounds its main term by \(O(\log(2x)/(\sqrt{x}L))=O(1/L)\). Indeed the quotient of exponentials in the nearest-prime-power term has modulus at most \(T\), and that prime power is at most \(2x\). Its two errors are \(O(\sqrt x\,\log^2(2xT)/(TL)+1/(Tv))\), uniformly negligible here by the bounds on \(R\). Reflection at the same height gives the exact relation
\[
 \sum_{\gamma\le T,\,\gamma>0}\big(x^{\rho-1/2}-e^{iv\gamma}\big)
  =\sum_{\gamma\le T,\,\gamma>0} e^{iv\gamma}\,[\cosh(v(\beta-1/2))-1].
\]
Selberg's single-log density estimate gives an upper bound \(C TL e^{-tL/4}\) for the number of occurrences with \(|\beta-\tfrac12|>t\). Integrating \(v\sinh(vt)\) against this tail and dividing by \(N\asymp TL\) gives \(O(v^2/((L/4)^2-v^2))=O(v^2/L^2)\). Here \(v=o(\log L)\). Conjugation of the ordinate sum gives the bound at the negative frequency as well. Thus the modulus of the actual empirical mean of each nonconstant character is \(O_r(1/L)\) uniformly over the expansion. [Ford–Zaharescu, Lemmas 1 and 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7)

It follows that the \(r\)-th moment differs from the corresponding Haar moment by \(O_r((2K)^{r/2}/L)=o(1)\). Under Haar the statistic is a standardized sum of \(K\) independent copies of the bounded, centered, variance-one variable \(\sqrt2\cos\Theta\). Its moments converge to the Gaussian moments: in the expansion of a fixed moment, any index that appears just once gives zero; terms with all indices paired give the Gaussian pairing count; all other surviving terms have fewer than \(r/2\) distinct indices and vanish after normalization. The normal law is moment-determinate, which proves the actual-zero CLT.

The two fluctuation laws above apply to different observables evaluated at one uniformly chosen occurrence. The Gaussian law counts prime coordinates in an additive sum. The Tracy–Widom law follows that sum through independent-entry Hermitian assembly and the largest eigenvalue at a growing size. Both deductions in this note are analytic.
