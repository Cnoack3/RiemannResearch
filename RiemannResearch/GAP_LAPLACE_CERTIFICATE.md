# Neighboring gaps from a finite table of geometric probabilities

Let $\mu$ be the law of $(-z_{-1},z_1)$ in the two-sided reduced sine-Palm model rooted at zero. This specifies the comparison law only. For $T\ge1$ and $N=N(T)>2$ let $\nu=P_T$ give mass $1/(N-2)$ to each of the $N-2$ pairs $(g_k,g_{k+1})$ of successive gaps, with $g_k=(\log T)/(2\pi)\,(\gamma_{k+1}-\gamma_k)$ and zero-based indices. Multiplicity is allowed. All results below through the finite Gaussian estimate use the nonnegative gap plane. The reference process is specified by the ordered positions and factorial moments in [TwoSidedSinePalm](Analysis/DyadicSinePalmJointGapLaw.lean).

## The exterior and the exact finite certificate

Put $u=e^{-x},\ v=e^{-y}$. For a probability $P$ on the gap plane use

$$
L_P(i,j)=\mathbb E_P u^iv^j,\qquad
M_P(i,j)=\mathbb E_P (1-u)(1-v)u^iv^j.
$$

The table is a probability law on pairs of geometric counts when both gaps are strictly positive. If a gap can vanish, the missing mass is carried by a cemetery state. Let $S_K=\{0,\ldots,K-1\}^2$. The exact formulas are

$$
\begin{aligned}
\sum_{i\ge m,j\ge n} M_\mu(i,j)&=L_\mu(m,n),\\
U_K=\sum_{(i,j)\notin S_K}M_\mu(i,j)&=L_\mu(K,0)+L_\mu(0,K)-L_\mu(K,K),\\
D_K&=\sum_{S_K}[M_\mu-M_\nu]_+,\\
E_K&=D_K+U_K=1-\sum_{S_K}\min(M_\mu,M_\nu).
\end{aligned}
$$

The first line follows by summing both geometric series and using positivity of the target gaps. The second line subtracts the overlap once. The last line is valid even for a competing law with atoms on the axes. Any certified cellwise lower bounds for both tables can replace their entries inside the minimum to give a rigorous upper bound on $E_K$.

For either target marginal $X$, the first factorial moment and the sine bound give

$$
\Pr_\mu(X\le s)\le \int_0^s [1-\operatorname{sinc}^2(\pi x)]\,dx
 \le \frac{\pi^2}{9}s^3.
$$

Here $\operatorname{sinc}(t)=\sin(t)/t$ with its continuous value at zero. For $K\ge1$, Fubini and $\Gamma(4)=6$ yield

$$
L_\mu(K,0)=\int_0^\infty e^{-t}\Pr_\mu(KX<t)\,dt
 \le \frac{2\pi^2}{3K^3}.
$$

Reflection gives the other axis. In particular, for every height, even if the empirical sum is empty and defined to be zero,

$$
\sum_{(i,j)\notin S_K}[M_\mu(i,j)-\mathrm{gapTest}_T(i,j)]_+
 \le U_K\le \frac{4\pi^2}{3K^3}-L_\mu(K,K).
$$

Thus if $M_{P_T}(i,j)\ge M_\mu(i,j)-\epsilon_{ij}$ on $S_K$, with nonnegative $\epsilon_{ij}$, then $E_K\le\sum_{S_K}\epsilon_{ij}+4\pi^2/(3K^3)-L_\mu(K,K)$. A uniform allowance $\epsilon$ costs $K^2\epsilon$. The exterior bound uses only nonnegativity of the actual tests. The [marginal proof](Analysis/SinePalmLaplaceMarginal.lean) uses the sharper [sineGapMass_le_cubic](Analysis/ActualFirstGapMarginal.lean) with [palmWindowMoment_one](Analysis/SignedPrimeTwoGapPalm.lean), avoiding a loss in the series bound. The [exterior proof](Analysis/GapLaplaceCertificate.lean) establishes genuine infinite sums.

By [finite truncation](Analysis/GapLaplaceTruncation.lean), $|L_\nu(m,n)-L_\mu(m,n)|\le E_J$ whenever $J\ge\max(m,n)$. Taking $J=\max(K,m,n)$ and using $E_J\le E_K$ proves

$$
\sup_{m,n\ge0}|L_\nu(m,n)-L_\mu(m,n)|\le E_K.
$$

This also bounds total variation of the geometric laws after adding the cemetery state, by their common mass. On the original gap plane an empirical law and a continuous law can have total variation one. The relevant quantitative conclusion there is a bound on Lipschitz tests.

## Quantitative transfer

Use $d_{\rm BL}$ with $|f|\le1$ and Lipschitz constant at most one for Euclidean distance. The estimates apply also to the larger class using $\ell^1$ distance. For degree $d\ge1$ and $R>0$, set

$$
\begin{aligned}
\tau_P(R)&=P(\mathbb R^2\setminus [0,R]^2),\\
A&=9^d E_K+2\big(\tau_\mu(R)+\tau_\nu(R)\big),\qquad
B=\frac{2e^R}{\sqrt d},\\
c_T&=\frac{T\log T}{2\pi(N-2)},\qquad
\eta_T=(\log 2)\frac{T}{N}+\frac{2}{N}.
\end{aligned}
$$

For the sine-Palm target, $\tau_\mu(R)=1-\mathrm{jointGapCDF}(R,R)$. For the actual law, $\tau_\nu(R)\le 2c_T/R$ by summing each coordinate and telescoping. These large-gap tails are separate from the high-index tail $U_K$, which detects small gaps.

The [Bernstein estimate](Analysis/GapBernsteinTransfer.lean) and [clipped logarithm](Analysis/GapBoundedLipschitz.lean) give

$$
\left|\int f\,d(\nu-\mu)\right|\le A+LB
\quad (|f|\le1,\ \mathrm{Lip}_{\ell^1}f\le L),\qquad
d_{\rm BL}(\nu,\mu)\le\min(2,A+B).
$$

To see the coefficient, apply the degree-$d$ tensor Bernstein polynomial to $f$ evaluated at the two decoded nodes $-\log(\max(i/d,e^{-R}))$ and $-\log(\max(j/d,e^{-R}))$. The decoder has Lipschitz constant $e^R$. Each binomial frequency has mean absolute deviation at most $1/(2\sqrt d)$, giving error $e^R L/\sqrt d$ on the square per law. On its complement both values lie in $[-1,1]$. A factor $1-u$ or $1-v$ costs a factor of two in the uniform moment bound by differencing. The total cost is bounded by

$$
\left(\sum_{i=0}^d {d\choose i}2^{d-i}\right)^2 E_K=9^d E_K.
$$

For the compactified pair $(u,v)$ itself the analogous bound is $9^d E_K+2/\sqrt d$ with no physical tails.

Let $\phi_P(t)=\mathbb E_P e^{\mathrm i\langle t,Z\rangle}$ and write
$\mathcal G(F,\mu)=\int_{\mathbb R^2} e^{-\|t\|^2}|F(t)-\phi_\mu(t)|^2\,dt$.
A real linear functional of norm at most one attaining the norm of $\phi_\nu(t)-\phi_\mu(t)$ gives $|\phi_\nu(t)-\phi_\mu(t)|\le A+B\|t\|$. The [Gaussian certificate](Analysis/GapGaussianCertificate.lean) uses $\max(1,s)\le e^{s^2/4}$ and the planar integral of $e^{-\|t\|^2/2}$ to give

$$
\mathcal G(\phi_\nu,\mu)\le 2\pi(A+B)^2,\qquad
\mathcal G(C_T,\mu)\le 2\pi(A+B+\eta_T)^2 .
$$

Here $C_T$ is the rounded sample for three consecutive primes. The repository's unrounded observed transform is $(N-2)\phi_\nu/N$. Thus the extra error is the [rounding bound](Analysis/ActualThreePrimeAdjacentGaps.lean) plus $2/N$ from the [two omitted starts](Analysis/CriticalThreePrimeLimits.lean). The statement in Lean keeps $|{\rm validFraction}(T,2)-1|$ exactly. The degree and the logarithmic cutoff can be optimized independently of $K$.

## Further estimates on paper

The following improvements are analytic arguments outside the Lean declarations.

**Sharper Gaussian constant.** With $a=A$ or $a=A+\eta_T$, integrate $(a+B\|t\|)^2$ in polar coordinates to obtain
$\mathcal G\le\pi(a^2+\sqrt\pi\,aB+B^2)\le\pi(a+B)^2$.

**Sharp order of the target exterior.** If $N_s$ counts points in one side of length $s$, then
$0\le\mathbb E N_s-\Pr(N_s>0)\le\mathbb E\binom{N_s}{2}\le(\mathbb E N_s)^2/2$ by the two-point determinant. The sine expansion gives $\Pr(X\le s)=\pi^2s^3/9+O(s^5)$. Applying the layer integral above, with the exponential tail beyond any fixed small threshold, yields $L_\mu(K,0)=2\pi^2/(3K^3)+O(K^{-5})$. The same holds on the other side. The [eighth-order corner](Analysis/SinePalmLaplaceTail.lean) then gives $U_K=4\pi^2/(3K^3)+O(K^{-5})$. This concerns the target exterior. A competing law can have much smaller shortfalls.

### A second bound with no large-gap cutoff

The next estimate avoids paying either physical tail in the certificate. It uses a degree-$d$ polynomial weight that is largest when very few binomial successes are observed. Define

$$
w_d(u)=\sum_{k=0}^d {d\choose k}u^k(1-u)^{d-k}(k+1)^{-1/2},\qquad
W_P(d)=\mathbb E_P[w_d(u)+w_d(v)] .
$$

For any two laws on the nonnegative gap plane,

$$
d_{\rm BL}(\nu,\mu)
\le 9^d E_K+\sqrt{13}\,[W_\mu(d)+W_\nu(d)]
\le (9^d+2\sqrt{13}\,3^d)E_K+2\sqrt{13}\,W_\mu(d).
$$

In the argument for a general target, $E_K$ means one minus the common mass of the finite tables. For the sine-Palm target one still has $E_K=D_K+U_K$.

**Proof.** Given $u=e^{-x}>0$, draw $J\sim{\rm Bin}(d,u)$ and decode $J>0$ as $-\log(J/d)$. Set the decoded value at zero to zero. Use independent draws conditional on the two coordinates. For $J>0$ and $z=J/(du)$,

$$
\min(2,|\log z|)\le 3|z-1|.
$$

Indeed, for $z\ge1/3$ this follows by bounding the derivative between $1$ and $z$ and otherwise $3(1-z)\ge2$. At $J=0$ the clipped error is at most two. The conditional mean clipped coordinate error is consequently at most

$$
\min\!\left(2,\frac3{\sqrt{du}}\right)
\le \frac{\sqrt{13}}{\sqrt{1+du}}
\le \sqrt{13}\,w_d(u).
$$

The first estimate uses the binomial variance, the middle one splits at $du=9/4$, and the last one is Jensen's inequality. A bounded Lipschitz test changes by at most the sum of both clipped coordinate errors. The conditional expectation of the decoded test is a tensor Bernstein polynomial with coefficients in $[-1,1]$. This proves the first bound. Each of the two univariate weight polynomials costs at most $3^dE_K$ by the same expansion, which proves the second.

The weight $W_\mu(d)$ is computable from the model's axis moments. It also admits a completely numerical bound. Cauchy–Schwarz and the binomial identity
$\mathbb E(1+J)^{-1}=[1-(1-u)^{d+1}]/[(d+1)u]$ give

$$
W_\mu(d)\le\frac{\mathbb E_\mu[e^{X/2}+e^{Y/2}]}{\sqrt{d+1}}
\le\frac{4e^{1/\pi}}{\sqrt{d+1}}.
$$

For the last step it suffices to prove $\Pr_\mu(X>s)\le\min(1,e^{2/\pi-s})$. The first moment of the count in $(0,s]$ is at least $s-2/\pi$ by integrating $\min(1,1/(\pi x)^2)$ over the positive half-line. The void probability is bounded by the exponential of minus that first moment, as justified below. Integration of the tail, split at $2/\pi$, gives $\mathbb E e^{X/2}\le2e^{1/\pi}$. Reflection handles $Y$.

Here is a finite-dimensional proof of the void bound from the stated model. On an interval of length $m>s$ with integer $m$, take the projection with the $m$ orthonormal modes $m^{-1/2}\exp(2\pi \mathrm i(k-(m-1)/2)x/m)$ for $0\le k<m$, placing $[0,s]$ in that interval. Equivalently use ordinary consecutive modes and multiply all of them by the same phase. Its kernel $P_m$ has diagonal one and converges uniformly on the fixed square to $\operatorname{sinc}(\pi(x-y))$ by the midpoint Riemann sum. Subtract the rank-one projection onto the unit vector $P_m(\cdot,0)$, giving $H_m$. The kernel converges uniformly to the reduced sine kernel. Compression of $H_m$ to $[0,s]$ has eigenvalues $0\le\lambda_j\le1$, hence

$$
\det(I-H_m|_{[0,s]})=\prod_j(1-\lambda_j)
\le\exp\!\left(-\int_0^s H_m(x,x)\,dx\right).
$$

In the determinant on the left the restriction denotes compression. Its order-$k$ term is $(-1)^k/k!$ times the integral of the $k$-point determinant. This follows by expanding in an orthonormal eigenbasis, applying Cauchy–Binet and integrating the two determinants by orthogonality. Each absolute term is bounded by $s^k/k!$ by the Gram determinant inequality. Dominated convergence gives the limiting series from the sine-Palm factorial moments. It equals the void probability by the binomial identity for the count, with the same bound ensuring absolute convergence in expectation. This proves the claimed void estimate without any conjecture on the zeta zeros.

Combining the estimates gives the cutoff-free certificate

$$
H_d=(9^d+2\sqrt{13}\,3^d)E_K+
          \frac{8\sqrt{13}\,e^{1/\pi}}{\sqrt{d+1}},
\qquad d_{\rm BL}\le\min(2,H_d).
$$

The Fourier error is at most $H_d\max(1,\|t\|)$ by scalarization and rescaling. In polar coordinates the integral of $e^{-\|t\|^2}\max(1,\|t\|^2)$ equals $\pi(1+e^{-1})$. Consequently
$\mathcal G(C_T,\mu)\le\pi(1+e^{-1})(H_d+\eta_T)^2$, and the unrounded probability-law transform admits the same bound with $\eta_T=0$.

For example, if $0<E_K<1/81$, take $d=\lfloor\log(1/E_K)/(2\log 9)\rfloor$. Then $9^d E_K\le\sqrt{E_K}$. As $E_K\downarrow0$, the resulting orders are $O(1/\sqrt{\log(1/E_K)})$ for bounded-Lipschitz distance and $O(1/\log(1/E_K)+\eta_T^2)$ for the rounded integrated discrepancy. For numerical use one can take the smaller of these bounds, the clipped estimate, and the trivial bounds. Directly evaluating $W_\mu(d)$ can considerably reduce constants.

## What remains on the arithmetic side

Take RH, GRH, ERH and simplicity as standing hypotheses for this paragraph. Simplicity excludes zero spacings. None of those hypotheses is used to identify the zeta gaps with a sine process. The remaining assertion is, for each fixed $i,j\in\mathbb N_0$,

$$
\liminf_{T\to\infty}\frac{1}{N(T)-2}
\sum_{k=0}^{N(T)-3}
e^{-ig_k-jg_{k+1}}(1-e^{-g_k})(1-e^{-g_{k+1}})
\ \ge\ M_\mu(i,j).
$$

Both indices are integers. There is no imaginary unit in this exponential. This is a lower comparison for a signed mixed difference of four Laplace transforms evaluated on *consecutive* gaps. For instance, even the $(0,0)$ test requires the correct lower comparison for the average of $(1-e^{-g_k})(1-e^{-g_{k+1}})$. In terms of ordinary transforms, the signs are $+,-,-,+$. A Jensen lower bound on each transform loses control of the negative terms. [A positive floor from moderate pairs](Analysis/ModerateGapLaplaceTest.lean) by itself does not give the required target values.

A useful separation is to estimate one-gap sums and the serial covariance of their marks. Set $b_i(x)=e^{-ix}(1-e^{-x})$ and take $k$ uniform among valid starts. The first and second coordinate empirical means of a fixed $b_i$ differ by exactly
$[b_i(g_0)-b_i(g_{N-2})]/(N-2)$, taking the first minus the second. With marginal convergence to the target, the remaining lower estimates are equivalently
$\liminf_T \operatorname{Cov}_T(b_i(g_k),b_j(g_{k+1}))\ge\operatorname{Cov}_\mu(b_i(X),b_j(Y))$.
This decomposition does not require independence. Neither an all-pairs correlation estimate nor a one-gap law supplies the adjacent dependence in this calculation.

[The growing-table equivalence](Analysis/GapTableConvergence.lean) states that for **any** $K(T)\to\infty$ these fixed-order lower comparisons are equivalent to $E_{K(T)}\to0$, and hence to convergence of the rounded Gaussian discrepancy for consecutive primes. Indeed the minima on any fixed finite subset tend to the reference entries. Such a subset can carry target mass arbitrarily close to one. In the reverse direction, the uniform Laplace estimate controls every fixed mixed difference. Since $U_{K(T)}\to0$, one may equally use $D_{K(T)}\to0$. For a finite tolerance it suffices to give a summed shortfall budget on one finite table. There is no additional arithmetic requirement on the exterior. No GUE input is used and the fixed-order estimates for the actual zeros remain open.
