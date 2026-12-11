# The running-LCM Palm limit at a critical zero of arbitrary multiplicity

**Paper proof for review.** This argument concerns the full-divisor stages in *To Be Proven*. The full divisor mesh and the matching legal lower bound remain open in Lean. A [separate fixed-window estimate](LCM_PALM_FIXED_WINDOW.md) shows that a multiple critical zero forces positive deficit on [0,1/64] without those inputs. The [moment identities](RH/ParetoPalmTranslateMoments.lean) and [conditional integrated mode limit](RH/ParetoLCMModeTrace.lean) have their own Lean declarations.

## Claim

Put \(D=\operatorname{lcm}(1,\ldots,M)\), \(L=\log D\), \(N=D-1\). Let \(\rho=1/2+i\gamma\) be a critical zero of multiplicity \(m\). Write \(P_0=1,P_1,\ldots\) for the orthonormal shifted Legendre polynomials on \([0,1]\) with Lebesgue measure. For the full legal diagonal in the residue chart,

\[
 A_M(x)\longrightarrow
 1-\sum_{k=0}^{m-1}\left|\int_0^1 e^{-2\pi ixu}P_k(u)\,du\right|^2.
\]

Consequently on each bounded Borel window \(W\) the auxiliary reduced-Palm minus legal trace has limit

\[
 \lim_{M\to\infty}\Delta_{D-1,\gamma,W}
 = \sum_{k=1}^{m-1}\int_W
 \left|\int_0^1 e^{-2\pi ixu}P_k(u)\,du\right|^2 dx.
\]

The limit vanishes at every simple critical zero. It is strictly positive for \(m\ge 2\) and every positive-measure window. In particular the first running-LCM obligation is equivalent to simplicity of all critical-line zeros. The second would require a proof that a zero to the right forces a multiple critical-line zero. This argument supplies neither assertion about the actual multiplicities.

## 1. A mesh of divisor logarithms

For every fixed \(B>1\) and \(0<\eta<1/2\), each \(a\in[\eta L,(1-\eta)L]\) lies within \(O_B(M^{-B})\) of \(\log d\) for some \(d\mid D\). This is a statement about all large \(M\). Only the elementary bounds \(M\log 2-\log(M+1)\le L\le M\log M\) are needed. For the upper bound use \(D\mid M!\). For the lower bound, each binomial coefficient \(\binom Mk\) divides \(D\). Indeed every difference of floors in the factorial valuation formula is either zero or one, and there are at most \(\lfloor\log_p M\rfloor\) terms for prime \(p\). Sum the \(M+1\) coefficients to get \(2^M\le(M+1)D\).

**Sieve observation.** Suppose the positive integer \(1\le Q\le\exp(C\log^2 M)\) and at each prime \(p\mid Q\) we forbid \(b_p\le b\) residue classes with \(b_p<p\), for fixed \(C,b\). Every interval of length at least \(M^\delta\), \(\delta>0\) fixed, contains an admissible integer for large \(M\), uniformly in these data.

Indeed the number \(s\) of primes involved is \(O(\log^2 M)\) and \(\sigma=\sum b_p/p=O_b(\log\log M)\) by ordering these distinct integers. The product \(\Pi=\prod(1-b_p/p)\) is at least \((\log M)^{-C'}\). To see this, bound the finitely many \(p\le 2b\) separately and use \(\log(1-t)\ge-2t\) for the rest. In inclusion-exclusion, truncate at an odd \(K\asymp A\log\log M\) to get a lower bound. By the Chinese remainder theorem the main term on an interval of length \(X\) equals \(X\) times the truncated product expansion. The omitted absolute tail is at most \(\sum_{k>K}\sigma^k/k!\le \Pi/2\) upon taking \(A\) sufficiently large, by \(k!\ge(k/e)^k\). The sum of the rounding errors is bounded by \(\sum_{k\le K}\binom{s}{k}b^k=\exp(O((\log\log M)^2))=o(M^\delta\Pi)\). This proves the observation, also for intervals translated arbitrarily.

**Fine binary choices.** Take \(t_i=M^{-1/4}2^{-i}\) until the first \(t_I\le M^{-B}\). For each \(i\), construct four independent pairs of products. Within each pair one can replace the smaller product by the larger and increase its logarithm by a number in \([0.9t_i,1.1t_i]\). All individual factors across all pairs will be pairwise coprime integers at most \(M^{3/4}\).

Here is the construction of one pair. Write \(t_i=M^{-\beta}\), take \(r=\lceil 2\beta\rceil\), and let \(H\) be the product of primes at most \(2^r\). Then \(1/4\le \beta/r\le 1/2\) and \(r=O_B(1)\). For \(j=0,\ldots,2^r-1\) split \(n+Hj\) between two products according to the parity of the binary digit sum of \(j\). The absolute logarithmic difference equals

\[
 \left|\prod_{\ell=0}^{r-1}(1-T_{H2^\ell})\log n\right|
 = (r-1)!\,H^r 2^{r(r-1)/2}\,n^{-r}(1+O_B(1/n)),
\]

where \(T_h f(n)=f(n+h)\). The formula follows by integrating the \(r\)-th derivative of the logarithm over the product of the step intervals. Write \(c_r\) for the displayed coefficient. Choose \(n\equiv1\bmod H\) within a sufficiently small fixed relative distance of \((c_r/t_i)^{1/r}\). This gives the stated tolerance. All factors are \(O_B(M^{1/2})\). Two different factors of this pair have no common prime divisor since any common prime divides \(H(j-j')\), hence \(H\).

To keep the new factors coprime to all earlier ones, write \(n=1+Hk\). Each previously used prime \(p\nmid H\) forbids at most \(2^r<p\) classes of \(k\), and primes dividing \(H\) are already avoided. The product of all earlier factors is \(\exp(O_B(\log^2 M))\), since there are \(O_B(\log M)\) factors. The available interval of \(k\) has length \(\gg_B M^{1/4}\). The sieve observation applies uniformly at each step.

**Coarse choices.** Start with the smaller product of each fine pair, with total logarithm \(a_0=O_B(\log^2 M)\). The primes in \((M^{3/4},M]\) are disjoint from these pairs and have total logarithm \(L-O(M^{3/4}\log M)\), since the omitted prime powers contribute at most \(M^{3/4}\log M\). Use a prefix of these primes, in any order, whose logarithm \(a_1\) leaves
\[
 2\log M\le R=a-a_0-a_1\le3\log M .
\]
This is possible since every individual increment is at most \(\log M\) and \(a\) is in the fixed interior. Set \(z=e^{R/6}\in[M^{1/3},M^{1/2}]\). Choose six integers in \([z(1-M^{-3/10}),z]\), coprime to the fine factors and to one another. The interval length is at least \(M^{1/30}\), so the same sieve observation with one forbidden class per prime applies successively. Their product leaves a nonnegative log shortfall at most \(12M^{-3/10}\le t_0\).

Process the four alternatives at each level \(i\) in order, taking any increase that fits the current shortfall. The new shortfall is at most \(1.1t_i\). Indeed the incoming shortfall is at most \(2.2t_i\), while the four available increases total at least \(3.6t_i\), so one must have been skipped. At the last level the shortfall is at most \(1.1M^{-B}\). Every selected factor is at most \(M\), and the factors are pairwise coprime, so their product divides \(D\). This proves the mesh claim.

## 2. The physical model and the upper bound

Use the complex span of \(g_d(n)=(n\bmod d)/d\) over all \(d\mid D\). Its norm is \(\sum_{n\ge1}|f(n)|^2/(n(n+1))\) under the square root. In the log coordinate its isometric image is

\[
 v_f(y)=e^{-y/2}f(\lfloor e^y\rfloor),\qquad f(0)=0,\quad y\in\mathbb R.
\]

The exact variational expression for the diagonal is
\[
 A_M(x)=\sup_{\|f\|=1}\left|L^{-1/2}
  \int_\mathbb R v_f(y)e^{-i(\gamma+2\pi x/L)y}\,dy\right|^2 .
\]
This follows by projecting the evaluation vector onto the complex legal subspace. The real and imaginary parts in the repository formula give the same quantity.

Every such \(f\) is periodic with period \(D\). For a fixed integer \(k\ge0\) and \(L\ge1\),
\[
 \int_D^\infty |f(\lfloor z\rfloor)|z^{-3/2}(\log z)^k\,dz
 \le C_kD^{-3/2}L^k\sum_{r=1}^D |f(r)|
 \le C'_kL^k\|f\|.
\]
For the first inequality group the intervals \([qD+r,qD+r+1)\) with \(q\ge1\), \(0\le r<D\); the series \(\sum q^{-3/2}(1+\log(q+1))^k\) converges. For the second, use Cauchy–Schwarz with weights \(1/(r(r+1))\).

Every legal Mellin transform vanishes at \(\rho\) to order at least \(m\), by the exact atom identity \(\zeta(s)(1/d-d^{-s})/s\). Therefore \(\int_\mathbb R y^k v_f(y)e^{-i\gamma y}\,dy=0\) for \(0\le k<m\), by differentiation under the integral. The tail bound shows that on unit vectors these integrals truncated at \(L\) and divided by \(L^{k+1/2}\) are \(O_k(L^{-1/2})\). The \(k=0\) tail estimate also permits truncation of the evaluation at \(\gamma+2\pi x/L\), uniformly in \(x\).

Set \(w(u)=\sqrt L\,v_f(Lu)e^{-i\gamma Lu}\) on \([0,1]\), so \(\|w\|_2\le1\). For each polynomial \(p\) of degree below \(m\), \(\int_0^1 w(u)p(u)\,du=O_p(L^{-1/2})\). Subtracting the orthogonal polynomial projection from the exponential in the variational expression yields
\[
 \limsup_M A_M(x)\le
 \operatorname{dist}_{L^2(0,1)}(e^{-2\pi ixu},\mathcal P_{<m})^2 .
\]

## 3. Matching lower bound by legal translates

Put \(F(y)=e^{-y/2}\{e^y\}\), so \(|F(y)|\le e^{-|y|/2}\). The exact corrected-atom identity is
\[
 \sqrt d\, v_{g_d}(y)=F(y-\log d)-d^{-1/2}F(y).
\]
Consequently \(\widehat F(t)=-\zeta(1/2+it)/(1/2+it)\) in the angular convention. This follows already by taking \(d=2\) in the atom formula and dividing by \(2^{-it}-2^{-1/2}\ne0\). The first \(m\) moments \(\int v^k F(v)e^{-i\gamma v}dv\), \(0\le k<m\), vanish and the next moment is nonzero.

For \(H\in C_c^\infty((0,1);\mathbb C)\) extended by zero, form
\[
 G_L(y)=L^{m-1/2}\int H(a/L)e^{i\gamma a}F(y-a)\,da .
\]
After substituting \(v=y-a\), expand \(H((y-v)/L)\) to order \(m\). With \(c_m=(-1)^m\int v^m F(v)e^{-i\gamma v}dv/m!\ne0\) this gives
\[
 G_L(y)=c_m L^{-1/2}e^{i\gamma y} H^{(m)}(y/L)+E_L(y),
 \qquad \|E_L\|_p=O_H(L^{1/p-3/2}),\quad p=1,2 .
\]
Indeed the integral Taylor remainder before multiplication by \(L^{m-1/2}\) has \(L^p(dy)\) norm at most \(C_H L^{1/p}(|v|/L)^{m+1}\), and \(F\) has every absolute moment.

To approximate this continuum trial by legal vectors, first note \(\|F(\cdot-h)-F\|_1=O(\sqrt{|h|})\), \(\|F(\cdot-h)-F\|_2=O(|h|^{1/4})\) for \(0<|h|\le1/2\). Indeed truncate at \(Y=\log(1/|h|)\). The variation of the truncated function is \(O(e^{Y/2})\) by integrating the smooth derivative and summing the jumps \(\sum_{n\le e^Y}n^{-1/2}\). Its translation error in \(L^1\) is at most \(|h|\) times that variation, and the tail has \(L^1\)-norm \(O(e^{-Y/2})\). The \(L^2\) estimate follows from boundedness.

Choose \(B=4m+4\). On the support of \(H(a/L)\), choose a nearest divisor logarithm \(\log d(a)\), breaking ties by the smaller divisor. This is a measurable finite partition. Replace \(F(y-a)\) by \(F(y-\log d(a))-d(a)^{-1/2}F(y)\), keeping the coefficient \(H(a/L)e^{i\gamma a}\) exact. The resulting integral is a finite legal sum, say \(V_L\). By the mesh and translation bounds,
\[
 \|G_L-V_L\|_p
 \ll_H L^{m+1/2}(M^{-B/4}+e^{-\eta L/4})=o(1),\qquad p=1,2 ,
\]
where \(\eta>0\) is fixed by the support. The \(L^2\) estimate gives \(\|V_L\|_2\to |c_m|\|H^{(m)}\|_2\). The \(L^1\) estimate controls its normalized Mellin evaluation, which tends to \(c_m\int_0^1 H^{(m)}(u)e^{-2\pi ixu}du\).

For a direct density argument, fix a smooth nonnegative bump \(b\) supported inside \((0,1)\), positive on a subinterval. The moment matrix of \(b(u)u^k\), \(0\le k<m\), is positive definite since a nonzero polynomial cannot vanish throughout that subinterval. Approximate any \(q\in\mathcal P_{<m}^\perp\) in \(L^2\) by compactly supported smooth functions. Subtract linear combinations of these \(m\) bumps to kill the first \(m\) moments exactly. The coefficients tend to zero by invertibility of the fixed moment matrix. Each corrected function is \(H^{(m)}\) for some \(H\in C_c^\infty(0,1)\). Indeed integrate it \(m\) times from zero. Above its support the primitive is the integral against \((u-t)^{m-1}/(m-1)!\), which vanishes by the moment conditions. For the bilinear Fourier pairing, approximate the complex conjugate of the orthogonal residual of \(e^{-2\pi ixu}\) by these derivatives. Taking the supremum over the normalized legal trials gives the matching lower bound. When the residual vanishes the lower bound is positivity.

## 4. Window limits and the remaining arithmetic question

The auxiliary reduced-Palm diagonal tends to \(1-\operatorname{sinc}^2(\pi x)\) and is uniformly bounded on compact windows. It dominates the legal diagonal at every critical zero. Dominated convergence gives the claimed trace formula. For \(m\ge2\), \(P_1(u)=\sqrt{12}(u-1/2)\) contributes exactly
\[
 48\left(\int_0^{1/2} t\sin(2\pi xt)\,dt\right)^2,
\]
by centering, oddness of the cosine integrand and evenness of the sine integrand. This is strictly positive on \(0<x<1\). The Fourier coefficient is entire with nonzero derivative at the origin, so its zero set on the real line is discrete. Its squared modulus has positive integral on every positive-measure window.

The stages on the site have \(M=j+4\), exactly the sequence above. If all critical-line zeros are simple, every fixed-window deficit tends to zero. Detecting a hypothetical off-line zero by a positive limiting deficit would therefore require a link between off-line zeros and multiplicity on the line. A bound on global first-site vacancy alone supplies no such link in this argument.

## 5. From the diagonal to the window operator

The trial argument also gives convergence in trace norm at a fixed anchor. Use the unitary dilation and modulation
\[
 (U_L w)(y)=L^{-1/2}e^{i\gamma y}w(y/L)
\]
on \(L^2(\mathbb R)\). Write \(P_L\) for projection onto the inverse image by \(U_L\) of the finite legal span in log coordinates. Extend functions on \([0,1]\) by zero. The uniform moment bound of §2 gives \(\|P_Lp\|=O_p(L^{-1/2})\) for every \(p\in\mathcal P_{<m}\). For every \(q\perp\mathcal P_{<m}\) supported on the unit interval, §3 first gives \(\|P_Lq-q\|\to0\) on a dense set of such \(q\), then on the whole subspace by contractivity.

Let \(e_x(u)=1_{[0,1]}(u)e^{2\pi ixu}\) and write \(\Pi\) for the orthogonal polynomial projection of degree below \(m\). It follows that \(P_Le_x\to (I-\Pi)e_x\) uniformly for \(x\) in each compact interval. Indeed the vectors \(e_x\) there form a compact set, so it suffices to test a finite norm net and use the uniform bound on both projections. The Riesz vectors of the full normalized evaluation, in these same coordinates, differ from \(P_Le_x\) in norm by \(O(L^{-1/2})\) uniformly, by the zeroth tail bound. The evaluation vectors therefore converge in \(L^2(W;L^2(\mathbb R))\). If \(T_L,T\) denote the synthesis operators of these vectors, this is Hilbert–Schmidt convergence. Consequently
\[
 \|T_L^*T_L-T^*T\|_1
 \le (\|T_L\|_2+\|T\|_2)\|T_L-T\|_2\to0.
\]
In the Fourier convention of §2 the limit kernel is
\[
 \int_0^1e^{-2\pi i(x-y)u}\,du-
 \sum_{k<m}\widehat P_k(x)\overline{\widehat P_k(y)}.
\]
For \(m=1\) this is the reduced sine projection in the residue gauge. The certified first ordinate is one instance with \(m=1\) by [the first-ordinate certificate](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/Analysis/XiFirstOrdinateCertificate.lean). The trial argument and the resulting limit at that anchor are paper results.

## 6. Lean model references

These checks refer to the repository revision inspected before the new estimates. They specify the normalization, the trial space and the auxiliary limit.

| Input | Repository source |
|---|---|
| Period and index | [Composite period](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoCompositeTowerRank.lean#L45) and [index](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoCompositeTowerRank.lean#L86) |
| All divisors in the physical span | [Trial-space identity](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoLegalQuotientPalm.lean#L168) |
| Physical atom and Mellin factors | [Corrected fractional part](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoAtomMellinSignature.lean#L27) and [zeta formula](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoAtomMellinSignature.lean#L97) |
| Norm, complex legal span and evaluation | [Isometry and row pairing](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoLegalCriticalPalmOrder.lean#L20) |
| Angular chart and comparison at critical zeros | [Chart vector and inclusion](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoLegalCriticalPalmOrder.lean#L70) |
| Agreement of the complex projection diagonal with the real quotient | [Diagonal identity](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoLegalCriticalPalmDiagonal.lean#L96) |
| Auxiliary limit and domination | [Pointwise diagonal limit](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoResiduePalmSineLimit.lean#L137) and [uniform error](https://github.com/Cnoack3/RiemannResearch/blob/a4f47b1dff76f6ebfcc7dbb1e82f73cddca9cc10/RiemannResearch/RH/ParetoResiduePalmUniform.lean#L87) |
