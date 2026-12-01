# A joint mesoscopic CLT for reflected zeta zeros

Put \(L=\log T\), choose \(m=m(T)\to\infty\) with \(m=o(L)\), and set \(H=2\pi m/L\). The random variable is the starting height \(t\), uniform on \([T,2T]\). All sums use the nontrivial zeros \(\rho=\beta+i\gamma\) with their analytic multiplicities. Write \(x_\rho=(\gamma-t)/H\), \(d_\rho=\beta-\tfrac12\). Every compactly supported test below samples only positive ordinates for large \(T\).

## The joint law

Fix finitely many compactly supported, real or complex tests \(f_1,\ldots,f_s\). On the pieces of a finite common partition each test extends \(C^2\) to the closed piece, with zero extension outside its support. Let \(J_j(a)=f_j(a+)-f_j(a-)\), and let \(\mathcal A\) be the union of their jump locations. Values at the partition endpoints can be assigned either way. For each \(T\), a zero meets any specified endpoint only on a null set of starting heights.

For real deterministic tilts \(\lambda_j=\lambda_j(T)\), assume
\[
 \max_j\frac{|\lambda_j|}{L}
   =o\!\left(\frac{(\log m)^{1/4}}{\sqrt m}\right).
\]
Define the centered statistics and the limit by
\[
 X_{T,j}=\sum_\rho f_j(x_\rho)e^{\lambda_j d_\rho}-m\int_{\mathbb R} f_j(x)\,dx,
 \qquad Y_j=\frac{1}{\sqrt2}\sum_{a\in\mathcal A}J_j(a)G_a ,
\]
where the \(G_a\) are independent real standard Gaussians. Then
\[
 \frac{\pi}{\sqrt{\log m}}(X_{T,1},\ldots,X_{T,s})
       \ \Longrightarrow\ (Y_1,\ldots,Y_s).
\]
All fixed mixed moments of real and imaginary parts converge. For real tests the limiting covariance is \(\tfrac12\sum_a J_i(a)J_j(a)\). For complex tests the displayed representation specifies both the Hermitian covariance and the pseudocovariance. Replacing \(m\int f_j\) by the expectation of its tilted sum gives the same limit.

## Exact reflection and local density bound

At each positive ordinate \(\rho\mapsto1-\bar\rho\) preserves multiplicity and interchanges \(d\) and \(-d\). Hence, for any such test and real \(\lambda\), the whole error from inserting the tilt is exactly
\[
 \sum_\rho f(x_\rho)(e^{\lambda d_\rho}-1)
   =\sum_\rho f(x_\rho)(\cosh(\lambda d_\rho)-1).
\]
Choose fixed \(A<B\) enclosing the support. For \(v\ge0\), let \(D_v(t)\) count occurrences in \((t+AH,t+BH]\) with \(|d_\rho|>v\). For each fixed integer \(p\ge1\), there is \(b_p>0\) such that
\[
 \|D_v\|_{L^p(dt/T)}\ll_{p,A,B}m e^{-b_pLv}.
\]
Indeed reflection gives twice the right-hand count with \(\beta>\tfrac12+v\). Apply Proposition 2.5 of Maples–Rodgers to the right-hand count at parameter \(T'=3T\), start \(y=t+AH\), and window parameter \(W=(B-A)H\log T'\). The translated averaging interval is contained in \([0,T']\) for large \(T\). Its normalization incurs only the fixed factor \(T'/T\) in the \(p\)-th moment. Here \(W\asymp_{A,B}m\) and \(1\le W\le (T')^{1/4}\) eventually. For any fixed \(0<c<1/2\) the proposition bounds that moment by \(O_{p,c}(W^p(T')^{-cv})\). One may take \(b_p=c/p\). The tail vanishes for \(v\ge1/2\).

Layer cake and Minkowski, with \(s=|\lambda|\), now yield for \(s<b_pL\)
\[
 \left\|\sum_\rho f(x_\rho)(e^{\lambda d_\rho}-1)\right\|_p
 \le \|f\|_\infty\int_0^{1/2}s\sinh(sv)\,\|D_v\|_p\,dv
 \ll_{p,f}m\,\frac{s^2}{(b_pL)^2-s^2}.
\]
At \(s=0\) the error vanishes. For each fixed \(p\), the growth assumption makes the error \(o_{L^p}(\sqrt{\log m})\). For \(u=L/m\) and a fixed \(k\), setting \(\lambda=ku\) gives the stronger \(O_{p,f,k}(1/m)\) bound on the unnormalized error. The density theorem used here is unconditional. [Maples–Rodgers, Proposition 2.5, equation (7)](https://arxiv.org/pdf/1404.3080#page=5)

## The limiting covariance from jumps

Take any fixed real linear combination \(g\) of real and imaginary parts of the unweighted tests. With Fourier convention \(\widehat g(\xi)=\int g(x)e^{-2\pi i\xi x}\,dx\), integration by parts on the smooth pieces gives
\[
 \widehat g(\xi)=\frac{1}{2\pi i\xi}\sum_{a\in\mathcal A}J_g(a)e^{-2\pi i\xi a}
                 +O_g(|\xi|^{-2}),\qquad |\xi|\ge1.
\]
When \(a\ne b\), the integral \(\int_1^m e^{2\pi i(b-a)\xi}\,d\xi/\xi\) stays bounded by integration by parts. Thus the truncated Fourier energy is
\[
 V_m(g)=\int_{-m}^m |\xi|\,|\widehat g(\xi)|^2d\xi
       =\frac{\log m}{2\pi^2}\sum_a J_g(a)^2+O_g(1).
\]
If some jump is nonzero, the energy diverges. Maples–Rodgers Theorem 1.2 gives mean \(m\int g+o(1)\), variance asymptotic to \(V_m(g)\), and the Gaussian law. Their moment proof, equation (9) for uniform height averaging, controls every fixed even moment of the normalized statistic. [Maples–Rodgers, Theorem 1.2 and §3](https://arxiv.org/pdf/1404.3080#page=2)

If all jumps vanish, \(V_m(g)=O_g(1)\). For each fixed even order \(p\), the centered unweighted statistic is bounded in \(L^p\). In §3 of Maples–Rodgers, take an even real smoothing kernel as in Lemma 3.1. Equation (10) bounds the smoothed centered moment by \(O_{p,g}(1)\), and reflection makes that statistic real. Equations (11)–(13) bound in \(L^p\) each of the three errors restoring real ordinates, the original test, and the deterministic center \(m\int g\). These estimates use a nonnegative probability weight with quadratic decay and compact Fourier support. A normalized squared sinc centered at \(3/2\), dilated so its first zeros fall outside \([1,2]\), has a positive minimum on \([1,2]\). It therefore dominates uniform height averaging up to a constant. The triangle inequality proves the asserted bound. The normalized zero-jump projection consequently tends to zero in \(L^p\). [Maples–Rodgers, Lemmas 3.1 and 3.3–3.5](https://arxiv.org/pdf/1404.3080#page=6)

Cramér–Wold on real and imaginary parts gives the stated joint law for unweighted statistics, including projections whose limiting variance vanishes. The local density bound transfers it to the reflected statistics by Slutsky's theorem. Higher even moment bounds give uniform integrability of each fixed mixed polynomial and hence its limiting expectation. Applying this to first moments also justifies centering the tilted statistics by their expectations.

## One revolution and neighboring counts

Let \(u=L/m\), so \(H=2\pi/u\), and write \(K=N(t+H)-N(t)\). For \(k\ne0\) a fixed integer set
\[
 A_k=\sum_{t<\gamma\le t+H} e^{ku(\rho-1/2-it)}.
\]
The tests \(\mathbf1_{(0,1]}\) and \(\mathbf1_{(0,1]}e^{2\pi ikx}\) have the same jumps \(+1,-1\) at \(0,1\). Their integrals are \(1\) and \(0\), respectively. The difference test has no jumps. For every fixed \(p\ge1\), its centered unweighted sum is \(O_{L^p,k}(1)\), and tilting the harmonic costs \(O_{L^p,k}(1/m)\). In particular
\[
 A_k=K-m+O_{L^p,k}(1).
\]
Jointly for any finite set of these fixed harmonics, the variables \(\pi(K-m)/\sqrt{\log m}\) and \(\pi A_k/\sqrt{\log m}\) all converge to the same real \(G=(G_0-G_1)/\sqrt2\). Their imaginary fluctuations vanish at this scale. The ordinary count has variance \(\sim\pi^{-2}\log m\), so the same leading variance holds for each real harmonic part. A smooth test vanishing at the window endpoints has a zero limit at this logarithmic normalization. A Gaussian law for its bounded-scale fluctuations would require a separate theorem. [First-moment and taper estimates on one revolution](MesoscopicOneRevolutionZeroLaw.md)

For adjacent intervals \((0,1]\) and \((1,2]\) in rescaled height, the normalized centered counts tend jointly to \((G_0-G_1,G_1-G_2)/\sqrt2\). Each limiting variance is one and the correlation is \(-1/2\). For finitely many intervals with no common endpoints, the limiting counts are independent after centering and scaling, even when their interiors overlap.

This is an analytic proof about actual zero occurrences at a random starting height. It does not identify a microscopic kernel or an edge process. The mesoscopic theorem and local density input are published in Kenneth Maples and Brad Rodgers, *Bootstrapped zero density estimates and a central limit theorem for the zeros of the zeta function*.
