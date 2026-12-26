# Prime cells at a moving Fourier center

This extends [the fixed-window analysis](PrimeCellTransport.md). The proposed scaling and the split into small, central and large primes are due to the user. All new estimates here are unconditional. No zero statistics enter the Fourier argument.

Let $e(t)=\exp(2\pi i t)$, $s(z)=\sin(z)/z$ with $s(0)=1$, and let $p$ run over primes. For $I_p=(1/(p+1),1/p]$ put

$$
 w_p=\frac1{p(p+1)},\qquad c_p=\frac12\left(\frac1p+\frac1{p+1}\right),
 \quad b_p(x)=\int_{I_p}e(xu)\,du,\qquad
 K(x,y)=\sum_p\frac{b_p(x)\overline{b_p(y)}}{w_p}.
$$

Write $X_a=R^2+Ra$, $L=\log R$ and

$$
 m(v)=\mathbf1_{v>0}s(\pi v^2)^2,\qquad F(h)=\int_0^\infty m(v)e(hv)\,dv,
 \qquad C=F(0)=\frac23.
$$

**Moving-center theorem.** Uniformly for $a,b$ in any fixed compact set,

$$
 RL K(X_a,X_b)\longrightarrow F(a-b),\qquad
 1-\frac{|K(X_a,X_b)|^2}{K(X_a,X_a)K(X_b,X_b)}
 \longrightarrow D(a-b)=1-\frac94|F(a-b)|^2.
$$

The PNT suffices. Its classical quantitative version gives a uniform $O(1/L)$ error for both statements even for $|a|,|b|\le L^B$ with any fixed $B>0$. The actual projection process has an empty limit on the $R$ scale and a unit Poisson limit on the $RL/C$ scale. No affine dilation or phase gauge recovers sine.

## 1. Exact formula and uniform estimates

Integrating symmetrically about $c_p$ gives

$$
 b_p(x)=w_p e(xc_p)s(\pi xw_p),\qquad
 |b_p(x)|\le \min\{w_p,1/(\pi |x|)\}
$$

with the second bound used for $x\ne0$. In particular the series for $K$ converges absolutely and uniformly. For $r=p/R$ and $d=1/R$ set

$$
 W_d=\frac1{r(r+d)},\quad V_d=\frac12\left(\frac1r+\frac1{r+d}\right),\quad
 H_d(r;a,b)=W_ds(\pi(1+da)W_d)s(\pi(1+db)W_d)e((a-b)V_d).
$$

The exact identity is $RLK=(L/R)\sum_p H_d(p/R;a,b)$. The single cell converges after multiplication by $R^2$. At $d=0$ the integral of $H_0$ against $dr$ is $F(a-b)$ by $v=1/r$.

Here is an error bound using the qualitative PNT. Take $0<\epsilon\le 1/2$, $M\ge2$, $\epsilon R\ge\sqrt R$, $|a|,|b|\le A\le R/2$, and define

$$
 \Delta_R(\epsilon,M)=\sup_{\epsilon\le r\le M}
 \left|\frac{L}{R}\pi_{\rm pr}(Rr)-r\right|
$$

where $\pi_{\rm pr}$ counts primes. For $R$ sufficiently large,

$$
 \left|RL K(X_a,X_b)-F(a-b)\right|
 \ll \epsilon^3+M^{-1}+
 \frac{M(1+A)}{R\epsilon^5}
 +\left(\epsilon^{-2}+\frac{M(1+A)}{\epsilon^5}\right)\Delta_R(\epsilon,M).
 \tag{1}
$$

Indeed the exact signed decomposition uses both tail differences (sum minus integral), the central sum of $H_d-H_0$, and the integral of $H_0$ against $d[(L/R)\pi_{\rm pr}(Rr)-r]$ on $(\epsilon,M]$. For $p\le\epsilon R$ use $|X_a|,|X_b|\ge R^2/2$ to bound the scaled contribution by

$$
 \frac{4L}{\pi^2 R^3}\sum_{p\le\epsilon R}p(p+1)\ll\epsilon^3.
$$

For $p>MR$, dyadic summation of $RL/p^2$ gives $O(1/M)$. Both estimates use only $\pi_{\rm pr}(x)\ll x/\log x$. The integral tails are bounded by $\epsilon^3/(3\pi^2)$ and $1/M$. On the central range $|s|\le1$, $|s'|\le1/2$ by $s(z)=\int_0^1\cos(uz)\,du$. The two partial derivatives of $W_d$ in $r,d$ are $O(\epsilon^{-3})$ and those of $V_d$ are $O(\epsilon^{-2})$. Consequently $|\partial_d H_d|+|\partial_r H_d|\ll(1+A)\epsilon^{-5}$. The central measure has mass $O(M)$. Stieltjes integration by parts bounds both endpoint terms by $2\epsilon^{-2}\Delta_R$ and the remaining integral by $O(M(1+A)\epsilon^{-5}\Delta_R)$. This proves (1). For fixed cutoffs $\Delta_R\to0$ by the PNT. Send $R$ to infinity first, then remove the cutoffs.

**Quantitative refinement.** For each fixed integer $k\ge1$ and $B>0$ one has, uniformly for $|a|,|b|\le L^B$,

$$
 RL K(X_a,X_b)=
 \sum_{j=0}^{k-1}\frac1{L^j}\int_0^\infty m(v)(\log v)^j e((a-b)v)\,dv+O_{k,B}(L^{-k}).
 \tag{2}
$$

Choose $\epsilon=L^{-k}$ and $M=L^k$. On this range replace the prime counting function by $\operatorname{li}$ in the central sum using the same integration by parts. The classical estimate $\pi_{\rm pr}(x)-\operatorname{li}(x)\ll x\exp(-c\sqrt{\log x})$ absorbs every fixed power of $L$ in the derivative and endpoint bounds. See [Johnston and Yang, Corollary 1.3](https://arxiv.org/abs/2204.01980) for a quantitative version. The new density is $L/(L+\log r)$. After inversion expand $1/(1-\log v/L)$ as a finite geometric series. The remainder is bounded by $2|\log v/L|^k$. Every absolute logarithmic moment of $m$ is finite. Extending each term to the half-line costs $O_k(L^{-k})$ in total since $m(v)\le\min(1,\pi^{-2}v^{-4})$. This proves (2).

**Proof by prime index.** The following route avoids PNT error terms and is useful in Lean. Index the primes from $j=0$, put $N=R/L$, $j=\lfloor Nt\rfloor$, and integrate $H_d(p_j/R;a,b)$ over $t>0$. Each index has length $1/N$, giving exactly $RLK$. For fixed $t>0$, $p_j/R\to t$ by $p_j\sim j\log j$. Uniformly for $t\ge1$ and all large $R$ we have $p_j\ge Rt/4$ since $p_{\lfloor u\rfloor}\sim u\log u$ and $\log N\sim L$. Thus the integrand is bounded by $16/t^2$ for $t\ge1$. For $0<t\le1$ apply the decay bound to just the first cell factor and the mass bound to the second, obtaining $2/\pi$. The majorant $64/(1+t)^2$ works everywhere. Dominated convergence applies to every convergent pair $a_R\to a$, $b_R\to b$. This also proves compact-uniform convergence.

## 2. Normalization and the local obstruction

Let $M_j=\int_0^\infty v^j m(v)\,dv$. For $-1<j<3$ put $\alpha=(3-j)/2$. With $z=2\pi v^2$,

$$
 M_j=\frac{(2\pi)^\alpha}{4\pi^2}
 \int_0^\infty\frac{1-\cos z}{z^{1+\alpha}}\,dz
 =\frac{(2\pi)^\alpha}{4\pi^2}
 \frac{\pi}{2\Gamma(1+\alpha)\sin(\pi\alpha/2)} .
$$

Indeed insert $z^{-1-\alpha}=\Gamma(1+\alpha)^{-1}\int_0^\infty u^\alpha e^{-uz}du$ and use Tonelli. The resulting integral is $\int_0^\infty u^{\alpha-1}/(1+u^2)\,du$, evaluated by the beta integral. In particular

$$
 M_0=2/3,\qquad M_1=1/4,\qquad M_2=1/(2\pi).
$$

Write $d(x)=K(x,x)$. This is strictly positive since sufficiently large primes give a nonzero sinc at every fixed $x$. The unit-diagonal Gram kernel is $G(x,y)=K(x,y)/\sqrt{d(x)d(y)}$. Uniform convergence and $C>0$ give $G(X_a,X_b)\to F(a-b)/C$. The two-point determinant is $1-|G|^2$. For example, if the scaled kernel error including both diagonals is at most $\eta\le C/2$, the square root of the scaled diagonal product lies in $[C-\eta,C+\eta]$. Thus the normalized kernel error is at most $4\eta/C$ and the determinant error at most $8\eta/C$.

For every $h\ne0$, $D(h)>0$ by strictness in the triangle inequality on an interval of positive spectral density. Also $|F(h)/C|^2$ is the characteristic function in the $2\pi$ convention of $V-V'$ for independent draws with density $m/C$. This difference has full real support. The squared sine kernel is the characteristic function of a compactly supported triangular distribution. Fourier uniqueness alone excludes equality on the whole line at any fixed nonzero dilation.

A stronger obstruction holds in every neighborhood of zero. The second moment gives $\Im F(h)=\pi h/2+o(h^2)$. For the real part the exact remainder is

$$
 \Re F(h)-C+\pi h^2
 =4\pi |h|^3\int_0^\infty
 \frac{\cos z-1+z^2/2}{z^4}
 \left(1-\cos\frac{z^2}{2\pi h^2}\right)\,dz .
$$

Here $z=2\pi |h|v$. The fraction belongs to $L^1$ and its integral is $\pi/12$ by two integrations by parts and the formula above at $\alpha=1$. After $z\mapsto z^2$ the oscillatory integral tends to zero by Riemann–Lebesgue. Hence

$$
 \boxed{D(h)=\left(3\pi-\frac{9\pi^2}{16}\right)h^2-\pi^2|h|^3+o(|h|^3).}
$$

By contrast $D_{\sin}(h)=1-s(\pi h)^2=\pi^2 h^2/3+O(h^4)$. No nonzero dilation eliminates the cubic term. A gauge $K(x,y)\mapsto e^{i\theta(x)}K(x,y)e^{-i\theta(y)}$ leaves all principal determinants unchanged.

## 3. Even center-dependent spatial scales fail

For $x_R(a)=R^2+s_Ra$, reflection allows $s_R>0$. Pass to a subsequence with $s_R/R\to\lambda\in[0,\infty]$. A finite limit gives $D(\lambda(a-b))$, including identically zero for $\lambda=0$. If $\lambda=\infty$, the pair $(0,R/s_R)$ approaches the diagonal while its determinant tends to $D(1)>0$. This contradicts locally uniform convergence to sine.

Even pointwise sine convergence at every fixed pair is impossible in the last case. Write $d_R(a,b)=\sqrt{1-|G(x_R(a),x_R(b))|^2}$. This is the operator norm distance between the rank-one orthogonal projections onto the two normalized feature vectors, so it satisfies the triangle inequality. Set $Q_R=\sqrt{R^2+s_R}$ and $\delta_R=Q_R/s_R\to0$. For $a\in[1,2]$ recenter at $\sqrt{R^2+s_Ra}$. The relative offset $\delta_Rs_R/\sqrt{R^2+s_Ra}$ lies in $[1/\sqrt2,1]$. Compact uniformity gives $d_R(a,a+\delta_R)\ge c>0$ eventually. Thus for $0<\eta<1$,

$$
 c\eta\le 2\int_1^{1+\eta}d_R(a,1)\,da+2\delta_R .
$$

Pointwise sine convergence and bounded convergence would give $c\eta\le O(\eta^2)$ for all small $\eta$, a contradiction. The interval can be replaced by any fixed positive subinterval by changing the constants.

There is also a local result for continuous changes of coordinate with $x_R(0)=R^2$. If the determinants converged locally uniformly to sine, choose an interval $J$ about zero with $D_{\sin}(a)<D(1)/2$. A crossing of either $R^2\pm R$ by $x_R$ on $J$ contradicts convergence at the pair with anchor zero. Hence $(x_R(a)-R^2)/R$ stays in $[-1,1]$. Extract a subsequence converging on a countable dense subset of $J$. The limits satisfy $D(g(a)-g(b))=D_{\sin}(a-b)$. Since $D$ is continuous and positive away from zero, compactness of $[-2,2]$ makes $g$ uniformly continuous there on the dense subset, so it extends to $J$. It is injective and monotone. Finite second moment gives $D\in C^2$ with $D''(0)>0$, so $D$ is strictly increasing just to the right of zero. On a smaller interval the absolute increments of $g$ therefore depend only on the difference of the arguments. Monotonicity gives the same for signed increments. Midpoint linearity and continuity force $g$ to be affine, already excluded above.

## 4. Which kernels give determinantal point processes?

Use Lebesgue reference measure in Fourier coordinates. The transforms $b_p/\sqrt{w_p}$ are orthonormal by Plancherel and disjointness of the original cells. Thus $K$ is an orthogonal projection. Restricting the synthesis map to any bounded interval $I$ gives squared Hilbert–Schmidt norm

$$
 \sum_p\int_I |b_p(x)|^2/w_p\,dx=\int_I d(x)\,dx\le |I|\sum_p w_p\le |I|/2.
$$

The compression is therefore trace class. This gives a genuine DPP by [Soshnikov, Theorem 3](https://arxiv.org/abs/math/0002099). Three operations must be kept distinct.

* The stationary kernel $F(a-b)$ by itself has Fourier multiplier $m\in[0,1]$ almost everywhere. It defines a locally trace-class DPP of intensity $C$. Indeed the spectral synthesis with weight $\sqrt m$ is Hilbert–Schmidt on each bounded window. Its unit-intensity coordinate change gives $F((a-b)/C)/C$ with multiplier $m(Cv)$.
* The unit-diagonal Gram limit $F(a-b)/C$ has multiplier $m/C>1$ near $0^+$. It is locally trace class but fails the contraction test on Lebesgue space. In fact the finite-center unit-diagonal Gram normalization also fails globally. For a nonzero Fourier projection vector $\psi$ of norm one, use $g=\sqrt d\,\psi$ truncated to $[-n,n]$. The quadratic form of $G$ on this truncation tends to one, whereas the squared norm is at most $1/2$. All expressions on bounded intervals are legitimate since $d$ is continuous and strictly positive.
* For the spatial change $x=R^2+s_Ra$ of the original process the Lebesgue kernel is $L_R(a,b)=s_R K(R^2+s_Ra,R^2+s_Rb)$. At $s_R=R$ the mean on $I$ is $(C+o(1))|I|/\log R$. The process converges locally to the empty process. Multiplying this kernel by an extra $\log R$ changes the operator.

### Mean spacing gives Poisson

Suppose $s_R/(R\log R)\to\ell<\infty$. For $\ell=0$ the diagonal asymptotic $d(Q^2)\sim C/(Q\log Q)$ applied uniformly at $Q=\sqrt{R^2+s_Ra}\sim R$ gives emptiness. For $\ell>0$, $L_R(a,a)\to C\ell$ locally uniformly. Equation (2) and Riemann–Lebesgue imply $L_R(a,b)\to0$ at each distinct pair. The following argument proves the required integrated claim with the qualitative PNT alone.

Define $\lambda_R=s_R/R$ and the probability measure

$$
 \mu_R=\frac1{d(R^2)}\sum_p w_p s(\pi R^2 w_p)^2\delta_{Rc_p}.
$$

The proof of (1) against bounded continuous test functions gives $\mu_R\Rightarrow m(v)\,dv/C$. For each compact range of $a,b$ one has uniformly

$$
 L_R(a,b)=s_R d(R^2)\int e(\lambda_R(a-b)v)\,d\mu_R(v)+o(1).
$$

Indeed freeze only the sinc factors at $R^2$. On the central prime range their changes are $O_{\epsilon,M,I}(s_R/R^2)=o(1)$. The two tail bounds apply before and after freezing, while the phase remains exact, regardless of how fast it oscillates.

Squaring and integrating the characteristic function on $I^2$ gives exactly

$$
 \iint \left|\int_I e(\lambda_R a(v-w))\,da\right|^2 d\mu_R(v)d\mu_R(w).
$$

On $|v-w|>\delta$ the integrand is at most $(\pi\lambda_R\delta)^{-2}$. On the closed strip $|v-w|\le\delta$ use $|I|^2$ times its probability. By weak convergence of the product measures the upper limit of this probability tends to zero with $\delta$, since the limit is diffuse. Thus the Hilbert–Schmidt norm of each bounded compression tends to zero.

For $f\ge0$ continuous with compact support let $h=\sqrt{1-e^{-f}}$ and $A_R=M_hL_RM_h$. Its trace tends to $C\ell\int h^2$, and $\|A_R\|_{\rm op}\le\|A_R\|_{\rm HS}\to0$. The exact log determinant expansion gives

$$
 0\le-\log\det(1-A_R)-\operatorname{tr}A_R
 \le\frac{\|A_R\|_{\rm HS}^2}{2(1-\|A_R\|_{\rm op})}.
$$

The Laplace functional therefore tends to $\exp[-C\ell\int(1-e^{-f})]$, the Poisson law of intensity $C\ell$. In particular $s_R=3R\log R/2$ gives unit Poisson. There is no local trace-norm convergence to the zero operator at positive intensity, since the trace stays positive.

If $s_R/(R\log R)\to\infty$, the mean on $[1,2]$ is comparable to $s_R/(Q_R\log Q_R)$ with $Q_R=\sqrt{R^2+s_R}$. This tends to infinity, as is seen by splitting at $s_R=R^2$. Count variance is at most the mean, so the counts diverge in probability. This classifies subsequential affine scalings.

Even an increasing homeomorphism $x_R$ anchored at $R^2$ that produced a unit sine limit would have to satisfy $x_R(a)=R^2+(a+o(1))RL/C$ for each fixed $a$. Indeed convergence of interval counts forces bounded means by the variance inequality, then uniform integrability by bounded second moments. So means converge to interval lengths. Bracket each endpoint by $R^2+(a\pm\epsilon)RL/C$ using the known asymptotics for the means there and monotonicity. The sandwich gives the stated endpoint asymptotics. The expected counts in the endpoint discrepancies tend to zero, so finite families of interval counts have the same limits as under the linear Poisson scaling. These differ from sine, whose count variance is strictly smaller than its mean on every nontrivial bounded interval.

## 5. The separate moving Mellin question

The [actual finite Mellin law](PrimeCellMellinLaw.lean) uses ordered Gram–Schmidt in the Pareto space of $g_p(n)=\{n/p\}$, with weights $1/(n(n+1))$. For $s=1/2+it$, the basis functions $\phi_j=\mathcal M q_j$ come from

$$
 \mathcal M g_p(t)=\frac{\zeta(s)}s(p^{-1}-p^{-s}),\qquad
 K_N^{\mathcal M}(t,u)=\sum_{j<N}\phi_j(t)\overline{\phi_j(u)},\qquad d\nu(t)=dt/(2\pi).
$$

The transformed Lebesgue kernel for $t=Y+da$, $d>0$, is $dK_N^{\mathcal M}(Y+da,Y+db)/(2\pi)$. Its spatial multipliers are different from those of the Fourier cell projection. The full Mellin projection is not locally trace class, since the finite traces grow without bound on each fixed interval of positive length. This fixed-window statement does not address a simultaneous limit in $N,Y,d$.

**Random centers.** For $Y$ uniform on $[T,2T]$, a bounded interval $B$ and a deterministic rank $N$, Fubini and total mass $N$ give

$$
 \mathbb E_Y\int_B \frac{d}{2\pi} K_N^{\mathcal M}(Y+da,Y+da)\,da
 \le |B|\frac{dN}{T}.
$$

For $d=o(T)$ the right side improves to $|B|dN/(2T)$ for large $T$. All sampled heights are then positive, and the real Gram–Schmidt modes satisfy $\phi_j(-t)=\overline{\phi_j(t)}$, so exactly half the total trace lies on the positive half-line. Thus $N=o(T\log T)$ gives an empty limit on the zeta spacing $d=2\pi/\log(T/(2\pi))$. Expected local trace-norm convergence to unit sine would require $\liminf dN/T\ge2$.

**Deterministic centers with a prime cutoff.** For the same $R^2+Ra$ window as in the Fourier theorem and $N=\pi_{\rm pr}(P)$ one has the separate bound

$$
 \mathbb E_{\mathcal M} \#\{t\in R^2+R[-A,A]\}
 \ll_A \frac{P^2}{R^2\log P},\qquad P\ge2 .
$$

Here is a proof independent of the Fourier limit. For $f=\sum_{p\le P}c_p g_p$ the exact identity $c_p=f(1)-f(p)+f(p-1)$ gives $\sum |c_p|^2/p^2\ll\|f\|^2$ since the two shifted weight sequences are bounded by constant multiples of the Pareto weights and $\sum p^{-2}<\infty$. Cauchy–Schwarz in the Mellin formula and the squared norm of evaluation give

$$
 K_N^{\mathcal M}(t,t)=\sup_{\|f\|=1}|\mathcal M f(t)|^2
 \ll \left|\frac{\zeta(s)}s\right|^2\sum_{p\le P}p
 \ll \left|\frac{\zeta(s)}s\right|^2\frac{P^2}{\log P},
$$

where the supremum is on the complexified prefix. Put $T=R^2$, $J=[T-A\sqrt T,T+A\sqrt T]$, $M=\lfloor T\rfloor$. Partial summation and analytic continuation give

$$
 \frac{\zeta(s)}s=\frac1s\sum_{n\le M}n^{-s}
 +\frac{M^{1-s}}{s(s-1)}
 -\int_M^\infty \{x\}x^{-s-1}\,dx .
$$

The last term has squared norm in $L^2(dt/(2\pi))$ at most $1/M$ by Plancherel in $\log x$. The middle term is $O(T^{-3/2})$ on $J$. For a dyadic block $U\le n<2U$ truncated at $M$, use the Gaussian majorant $\exp(A^2-(t-T)^2/T)$ of the interval indicator. Expanding the square, its Fourier integral at $\log(n/m)$ has absolute value

$$
 e^{A^2}\sqrt{\pi T}\exp\!\left(-\frac{T\log^2(n/m)}4\right)
 \le e^{A^2}\sqrt{\pi T}\exp\!\left(-\frac{T(n-m)^2}{16U^2}\right).
$$

Summing in the difference with coefficients $(mn)^{-1/2}\le1/U$ bounds the squared block norm by $O_A(\sqrt T+U)$. The sum of block norms is $O_A(T^{1/4}\log T+\sqrt T)=O_A(\sqrt T)$. Since $|s|\gg T$ on $J$, this proves $\int_J|\zeta(s)/s|^2dt\ll_A1/T$, as required. In particular $P=O(R)$ and even $P=o(R\sqrt{\log R})$ give emptiness. This says nothing about the potentially critical larger ranks. The Fourier Poisson law does not provide a Mellin or zeta-zero comparison.

For comparison, [PrimeMellinUnfolding](PrimeMellinUnfolding.lean) addresses the actual zeta spacing $2\pi/\log T$. Its `nuclear_deficit` gives a trace-norm lower bound on a small interval centered at a critical-line zero for a continuous unit phase and a prefix satisfying its logarithmic width bound. Its `moving_deficit` uses RH and a positive probability of hitting a zero to bound an averaged truncated trace deficit away from zero. These results concern comparison with sine in trace norm. They do not identify a limiting moving process.

## Verification scope

[PrimeCellMovingFourier.lean](PrimeCellMovingFourier.lean) works with the original `waveCell`, `sourceKernel` and `intensity`. The main declarations are `waveCell_sinc`, `scaled_cell`, `moving_prime`, `moving_kernel`, `moving_kernel_uniform`, `moving_mass_pos` and `moving_det_uniform`. They use the repository's PNT and retain the normalizer as the positive real part of the integral at zero. The rates, the evaluation $C=2/3$, the cusp, the rescaling obstructions, the probability limits and the moving Mellin estimates above are paper arguments.
