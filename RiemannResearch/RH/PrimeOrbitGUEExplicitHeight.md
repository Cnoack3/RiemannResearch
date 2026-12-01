# A Tracy–Widom statistic of one zeta ordinate at explicit matrix dimensions

Choose one analytic zero occurrence uniformly among those with \(0<\gamma\le T\). Put \(L=\log T\) and \(A=\log L\). For large \(T\), assign the first \(D=n(n+1)B/2\) primes in increasing order to disjoint blocks of \(B\) primes, one block for each upper-triangular entry of an \(n\times n\) matrix (row-major order). For angles \(\theta_p=\gamma\log p\bmod 2\pi\), let the diagonal entry of \(W\) be \(\sqrt{2/B}\sum_p\cos\theta_p\), the strict upper-triangular entry \(B^{-1/2}\sum_p e^{i\theta_p}\), and the lower entry its conjugate. The observable is
\[
 E_{n,B}(\gamma)=n^{1/6}\bigl(\lambda_{\max}(W)-2\sqrt n\bigr).
\]

At either of the following simultaneous height schedules its distribution tends unconditionally to the GUE Tracy–Widom law \(F_2\). For every fixed real \(s\), the error bounds hold as \(T\to\infty\).

| Prime block | Matrix dimension | \(\left|\Pr(E_{n,B}\le s)-F_2(s)\right|\) |
|---|---|---|
| \(B=1\) | \(n=\lfloor(A/\log A)^{1/2}\rfloor\) | \(O_{s,\omega}(n^{-1/3+\omega})\) for every fixed \(0<\omega<1/3\) |
| \(B=n^5\) | \(n=\lfloor(A/\log A)^{1/7}\rfloor\) | \(O_s(n^{-1/2})\) |

Here \(F_2(s)=\det(I-K_{\mathrm{Ai}})_{L^2(s,\infty)}\), with \(K_{\mathrm{Ai}}(x,y)=\int_0^\infty\mathrm{Ai}(x+r)\mathrm{Ai}(y+r)\,dr\). This is a one-point soft-edge law for an auxiliary Hermitian matrix evaluated at an actual zero ordinate. No assumption on RH, pair correlation or multiplicities enters. The comparison with raw gaps or correlations of the zeta ordinates would require further arithmetic estimates. [Tracy and Widom, *Level-spacing distributions and the Airy kernel*](https://arxiv.org/pdf/hep-th/9211141)

## Uniform prime characters at the selected height

Write \(\mu_T\) for the law of the \(D\) angles and \(m_D\) for normalized Haar measure. For degree \(M\), put \(G=M\sum_{j\le D}\log p_j\). If \(G\le\sqrt L\), then at all sufficiently large \(T\)
\[
 \max_{0<\lVert k\rVert_\infty\le M}
 \left|\int e^{ik\cdot\theta}\,d\mu_T(\theta)\right|\ll L^{-1}.
 \tag{1}
\]
Unique prime factorization gives a rational frequency \(a/b=\prod_{j\le D}p_j^{k_j}\ne1\). Replace \(k\) by \(-k\) if necessary to have \(x=a/b>1\). Both positive integers \(a,b\) are at most \(e^G\); hence \(0<v=\log x\le G\) and \(v\ge(a-b)/a\ge e^{-G}\).

Ford–Zaharescu's uniform Landau formula, Lemma 1, bounds \(\sum x^\rho\) by a nearest-prime-power term of size at most \(T\Lambda(n_x)/(2\pi)\), and errors \(O(x\log^2(2xT)+\log(2T)/v)\). The term has this bound even at a prime power, by the integral representation of its divided difference. The nearest prime power satisfies \(n_x\le 2x\) by comparison with powers of two. Since \(N(T)\asymp TL\), division by \(\sqrt{x}N(T)\) gives a bound
\[
 \ll \frac{(1+v)e^{-v/2}}{L}
       +\frac{e^{G/2}L}{T}+\frac{e^G}{T}\ll L^{-1}.
\]
The last term retains control when \(x\) is close to one. Reflection \(1-\bar\rho\) preserves each ordinate and pairs horizontal displacements of opposite signs. Subtracting the two sums thus gives the exact signed identity
\[
 \sum_\rho \bigl(x^{\rho-1/2}-e^{iv\gamma}\bigr)
 =\sum_\rho e^{iv\gamma}\bigl(\cosh(v(\beta-1/2))-1\bigr).
\]
Selberg's uniform tail estimate, Ford–Zaharescu Lemma 2, bounds the occurrence fraction with \(|\beta-1/2|>t\) by \(O(e^{-Lt/4})\). Integrating \(v\sinh(vt)\) against this tail bounds the difference divided by \(N(T)\) by \(O(v^2/((L/4)^2-v^2))=O(1/L)\) for \(v\le\sqrt L\). This proves (1). [Ford and Zaharescu, §3, Lemmas 1 and 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7)

## Transferring a moving soft-edge test to Haar

For \(\lVert f\rVert_\infty\le1\) with Lipschitz constant \(K\), set \(g(\theta)=f(E_{n,B}(\theta))\). Varying a single angle by arc distance \(r\in[0,\pi]\) changes the matrix operator norm by at most \(\sqrt{2/B}\,r\). For a diagonal entry this is the cosine Lipschitz bound. For an off-diagonal entry the change is supported on a two-dimensional block with eigenvalues \(\pm|\Delta W_{ij}|\). Weyl's inequality therefore bounds the single-coordinate variation of \(g\) by \(K\sqrt{2/B}\,n^{1/6}r\).

Convolve on each circle with the probability Fejér kernel of degree \(M\), giving the trigonometric polynomial \(P_Mg\). On \([-\pi,\pi]\) the kernel is \(O(\min(M+1,1/((M+1)r^2)))\) relative to uniform angular measure, by its sine quotient. Its first absolute moment is \(O(\log(M+1)/(M+1))\). Changing one angle at a time yields
\[
 \|g-P_Mg\|_\infty\ll K\frac{n^{1/6}D}{\sqrt B}
       \frac{\log(M+1)}{M+1}.
\]
The constant coefficient of \(P_Mg\) is \(\int g\,dm_D\). It has \((2M+1)^D\) possible modes and \(\|P_Mg\|_{L^2(m_D)}\le1\). Parseval and Cauchy–Schwarz bound the sum of absolute coefficients by \((2M+1)^{D/2}\). Applying (1) to the nonconstant modes gives the comparison
\[
 \left|\int g\,d\mu_T-\int g\,dm_D\right|
 \ll K\frac{n^{1/6}D}{\sqrt B}\frac{\log(M+1)}{M+1}
       +\frac{(2M+1)^{D/2}}{L}.
 \tag{2}
\]

For the one-prime schedule take \(M=n^4\). For the block schedule take \(M=n^6\). In both cases \(G\ll MD\log(D+1)\le\sqrt L\) eventually, since \(p_j\ll j\log(j+1)\) and \(MD\) grows at most polynomially in \(A\). Direct substitution into the Fourier coefficient term gives
\[
 \frac{D\log(2M+1)}{2A}\longrightarrow
 \begin{cases}1/2 & (B=1),\\ 3/14 & (B=n^5).\end{cases}
\]
Thus this term in (2) is \(L^{-1/2+o(1)}\) and \(L^{-11/14+o(1)}\), respectively.

## Haar edges and quantitative threshold transfer

Under \(m_D\) with \(B=1\), the normalized matrix \(W/\sqrt n\) satisfies the complex Wigner hypotheses of Schnelli–Xu, Assumption 1.1. Its upper-triangular entries are independent, centered and bounded after rescaling by \(\sqrt n\). The strict upper entries have \(\mathbb E|W_{ij}|^2=1\) and \(\mathbb E W_{ij}^2=0\), and the diagonal variance is one. The theorem requires independence between upper-triangular entries and the indicated moments of each complex entry. Thus Theorem 1.3 yields the Haar edge CDF with error \(O_{s_0,\omega}(n^{-1/3+\omega})\) for thresholds above any fixed \(s_0\). The normalization \(n^{2/3}(\lambda_{\max}(W/\sqrt n)-2)\) is exactly \(E_{n,B}\). [Schnelli and Xu, Assumption 1.1 and Theorem 1.3](https://arxiv.org/pdf/2102.04330#page=3)

For \(B=n^5\), the independent Haar blocks can instead be replaced by independent Gaussian entries. Conditional on the other entries, \(\{\lambda_{\max}(W)\le t\}\) is convex in a single real diagonal or complex off-diagonal block since it is equivalent to \(tI-W\) being positive semidefinite. The fixed one- or two-dimensional convex-set Berry–Esseen estimate costs \(O(B^{-1/2})\) per block after matching covariance. The normalized third moment is uniformly bounded for the underlying single-angle summands. Telescoping over blocks gives \(O(n^2/\sqrt B)=O(n^{-1/2})\). For the resulting finite GUE, the CDF differs from \(F_2\) by \(O_{s_0}(n^{-2/3})\) on the same range. [Prime-block Gaussian construction](PrimeOrbitHermitianEdge.md) · [Bentkus, convex-set Berry–Esseen bound](https://doi.org/10.1137/S0040585X97981123) · [Johnstone–Ma bound as stated in Schnelli–Xu, Theorem 1.2](https://arxiv.org/pdf/2102.04330#page=3)

Finally sandwich the indicator of \((-\infty,s]\) between linear ramps of width \(\eta\), each bounded by one and \(1/\eta\)-Lipschitz. Their Haar integrals are bounded between the Haar CDFs at \(s-\eta\) and \(s+\eta\) (or strict thresholds with one extra width). The Airy CDF is smooth in a neighborhood of \(s\) by the Tracy–Widom formula, so moving those thresholds costs \(O_s(\eta)\).

For \(B=1\), take \(\eta=n^{-1/3}\). The first term of (2) is \(O(n^{-3/2}\log n)\). For \(B=n^5\), take \(\eta=n^{-1/2}\). The first term is \(O(n^{-5/6}\log n)\). The Fourier coefficient terms are smaller than every fixed inverse power of \(n\). Combining the Haar edge estimates with the two ramp inequalities proves the asserted actual-zero rates.

The height schedules, moving Fourier comparison and matrix edge transfers above are analytic proofs from the stated published inputs.
