# Mellin rigidity, the cubic cutoff, and the two frequency processes

## What can be tuned in the arithmetic trial?

For $N=m^2$, the old cutoff triple $N,N^2,(N+1)^6$ has exponents $1,2,6$ in $N$, or $2,4,12$ in $m$. It is possible to use $N,N^2,N^3$ instead. The following construction changes the row weights. It makes no assertion about the shorter tail of the old harmonic average.

For $N\ge1$, let $Y$ take integer values from $N$ to $N^2$ with survival probabilities
$$
  s_y=\mathbb P(Y\ge y)=\frac{N(N+1)}{y(y+1)},\qquad N\le y\le N^2 .
$$
Thus a row below the cap has weight $s_y-s_{y+1}$, and the final row has weight $s_{N^2}$. The finite average $v_N=\mathbb E h_Y$ is a deterministic legal vector, where $h_y$ is the [canonical Möbius row](RH/CanonicalMobiusFullEnergy.lean). The two identities that control its tail are
$$
  \mathbb E1=1,\qquad \mathbb E Y=2N-\frac{N(N+1)}{N^2+1}.
$$
In particular $v_N(j)=1$ through $N$. Since $|h_y(j)|\le 2y$, the new weights give $|1-v_N(j)|\le 4N$ at every site. The Pareto mass of $j\ge N^3$ is exactly $N^{-3}$. With $w_j=1/[j(j+1)]$, let
$$
  A_N=\sum_{N<j<N^3}w_j(1-v_N(j))^2,\qquad
  F_N=\sum_{j\ge N^3}w_j(1-v_N(j))^2 .
$$
[BurnolTraceCubicWindow.lean](RH/BurnolTraceCubicWindow.lean) gives
$$
  \|1-v_N\|^2=A_N+F_N,\quad 0\le F_N\le 16/N,\quad
  1-C_K\le A_N+16/N,\quad
  \operatorname{tr} D\le(100/99)(A_N+16/N).
$$
With $N=m^2$ this uses $m^2,m^4,m^6$, and the far error is at most $16/m^2$. The fixed-zero Mellin test survives the retuning. For each zero $s$ with $\Re s>1/2$, $s\ne1$,
$$
 A_N\ge \frac{2\Re s-1}{|s|^2}-\frac{16}{N}.
$$
The multiplicity-sensitive bound is $A_N\ge p_s-16/N$, where $p_s=1-|(1-s)/s|^{2m_s}$. A subsequence on which $A_N\to0$ would give trace zero and hence RH. Such cancellation is open.

There is a stronger obstruction for the natural randomized reading of this trial. Draw one physical site $J$ with probability $w_j$. For **every** deterministic transformation $G_N$, including every centering and scaling,
$$
 \mathbb P\{G_N(v_N(J))\ne G_N(1)\}\le 1/(N+1).
$$
This is its total variation distance to the point mass at $G_N(1)$. It holds because every site through $N$ is fitted exactly. For the error centered at its fitted value, any deterministic rescaling converges to zero in probability. This rules out an unconditioned Tracy–Widom law for the single-site trial. It does not control its second moment, since large residual values may be concentrated on the remaining sites.

In fact the fixed-zero obstruction survives every fixed amplitude cutoff $H\ge0$:
$$
 \sum_{\substack{N<j<N^3\\ |1-v_N(j)|>H}} w_j(1-v_N(j))^2
 \ge p_\rho-16/N-H^2/(N+1).
$$
It survives even for $H=H_N=o(\sqrt N)$. Thus a single right zero would force failure of uniform integrability of the squared residuals along every cofinal sequence. Write $B_N(H)$ for the sum on the left. Lean gives the square-schedule upper bound
$$
 \operatorname{tr}D\le\frac{100}{99}\left(B_{m^2}(\sqrt m)+\frac m{m^2+1}+\frac{16}{m^2}\right).
$$
The two displayed rational errors tend to zero. Proving $B_{m^2}(\sqrt m)\to0$ even along one unbounded subsequence would therefore prove RH.

## The full legal Mellin sampling law before unfolding

The rank-$n$ prefix uses conductors $2,\ldots,n+1$. With $d\mu(t)=dt/(2\pi)$ write $K_n$ for its projection kernel and $I_n(t)=\Re K_n(t,t)$. In [MellinFrequencyRankGrowth.lean](RH/MellinFrequencyRankGrowth.lean), the exact increment and the fixed-frequency dichotomy are
$$
 I_{n+1}(t)-I_n(t)=|\phi_n(t)|^2,\qquad
 \begin{cases}
 I_n(t)=0\text{ for every }n, & \zeta(1/2+it)=0,\\
 I_n(t)\uparrow +\infty, & \zeta(1/2+it)\ne0 .
 \end{cases}
$$
The proof uses the normalized integer dilates of the conductor-two row $g_2$. Dilation moves their physical support past any fixed initial segment, preserves their Hilbert norm, and multiplies their critical-line Mellin value by a unit complex phase. Hence these vectors converge weakly to zero while the modulus of their Mellin value stays $|\mathcal M g_2(1/2+it)|$. If $I_n(t)$ were bounded, the squared mode evaluations would be summable. The real and imaginary parts of evaluation would have Hilbert-space representatives agreeing on every legal prefix. Their values on the dilates would then tend to zero. The conductor-two feature vanishes precisely when the critical-line zeta envelope vanishes.

[MellinFrequencyWindowEscape.lean](RH/MellinFrequencyWindowEscape.lean) gives the corresponding probability statement. For every fixed measurable window $W$ of positive frequency measure and every fixed real $a$,
$$
 \mathbb E X_n(W)\longrightarrow\infty,\qquad
 \mathbb P\{X_n(W)\le a\}\longrightarrow0,\qquad
 \prod_{i=1}^n(1-\lambda_i(B_{n,W}))\longrightarrow0 .
$$
Here $B_{n,W}$ is the finite window compression and the product is its Fredholm gap probability. The critical-line zero set is null. Monotone convergence therefore gives the integrated trace limit. A fixed exponential tilt of the Bernoulli count formula gives the probability bound. In particular there is no locally finite limit in fixed, unscaled coordinates. Vanishing of the canonical kernel at a countable set is a pointwise analytic statement. A window gap requires information on a set of positive measure.

### Quantitative growth on the legal prefix

Put $g=g_2$, $q=2^{-1/2}$, $B=1/2$ and
$C=B^2(1+q)/(1-q)$. Define $a(t)=|\mathcal M g(1/2+it)|^2/C$.
The signed cross-Gram tail starts at the later dilation. Its Pareto mass
is the reciprocal of that dilation. For powers of two this gives
$|G_{ij}|\le B^2q^{|i-j|}$. The absolute row sum is at most $C$
for every prefix. Applying the finite Bessel inequality to both real
evaluation vectors yields the lower bound below.
[Dyadic Gram estimate](RH/ParetoDyadicDilationGram.lean) and
[legal lower bound](RH/MellinFrequencyDyadicGrowth.lean).

$$
 \lfloor\log_2(n+1)\rfloor\, a(t)\ \le\ I_n(t) \le\ 16\log(n+1)+256.
$$

For the upper bound, a legal vector $v$ satisfies
$\sup_j |v(j)|\le 2(2n+1)\sqrt n\,\|v\|_P$.
Cauchy–Schwarz on $[1,X]$ costs $\sqrt{\log X}\,\|v\|_P$.
The remaining Mellin integral has modulus at most
$2\sup_j|v(j)|/\sqrt X$. Taking $X=(n+1)^4$ gives the uniform upper
bound for the two real evaluation vectors. At a fixed frequency with
$a(t)>0$, the reciprocal Lebesgue intensity $2\pi/I_n(t)$ thus has
order $1/\log n$. Determining a leading constant and controlling the
off-diagonal rescaled kernel remain open.
[Legal upper bound](RH/MellinFrequencyLogUpper.lean).

For a fixed measurable window $W$, write $A_W=\int_W a(t)\,dt/(2\pi)$.
This is finite and is strictly positive whenever $W$ has positive measure.
The legal count law and the exact Fredholm identity give
$$
 \mathbb E X_n$W$\ge \lfloor\log_2(n+1)\rfloor A_W,\qquad
 \mathbb P(X_n$W$=0)=\prod_j(1-\lambda_j)
 \le e^{-\lfloor\log_2(n+1)\rfloor A_W}
 \le e^{A_W}(n+1)^{-A_W/\log 2}.
$$
[Legal window and Fredholm bounds](RH/MellinFrequencyWindowRates.lean).

## The auxiliary residue law after unfolding

At period $L$, the auxiliary rank-$(L-1)$ projection uses all nonzero residue classes. Fix $t_0$ and set $x=(t-t_0)\log L/(2\pi)$. Its unfolded kernel tends to $e^{-\pi i(x-y)}S(x-y)$, where $S(z)=\sin(\pi z)/(\pi z)$ and $S(0)=1$. The phase cancels in every finite determinant. The reduced Palm limit is $S(x-y)-S(x)S(y)$. The [finite determinant and Palm theorems](RH/ParetoResiduePalmSineLimit.lean) are formalized. The [process-level deduction](Infinite_DPP_and_Sine_Limits_20261109.md) uses local trace convergence and [Soshnikov's DPP convergence criterion](https://arxiv.org/abs/math/0002099). The limiting bounded-interval gap is the bulk sine Fredholm determinant.

There is also a [moving-center determinant limit](RH/ParetoResidueMovingSineLimit.lean). With period $q^2$, centers $q\le c_q\le2q$, and microscopic unit $2\pi/\log q$, every fixed finite determinant again tends to the sine determinant. The Fourier band is translated from $[0,1]$ to $[1,2]$, changing only a phase. Neither formula asserts a limit for arbitrary joint growth of the center, window width, and rank.

At a fixed critical zero the canonical legal row equals zero for every rank and every multiplicative normalization. The unconditioned unfolded auxiliary diagonal at that same anchor tends to one. Thus their pinned diagonal difference tends to exactly one. This excludes a pointwise transfer at the anchor. It does not compare point-process laws merely from the value of a kernel on a null set. There is also a positive-measure obstruction for the distinct prime-period full-divisor stages. The [prime-period window theorem](PRIME_PERIOD_PALM_WINDOWS.md) gives locally vanishing rank-one legal mass, while the auxiliary reduced Palm trace on $[0,3]$ tends to a number greater than $5/2$.

## Where Tracy–Widom enters

The KPZ exponents describe a random growth model. At growth time $r^3$, transversal offsets have order $r^2$ and centered height fluctuations have order $r$. For point-to-point Brownian last passage, the edge limit at a fixed endpoint has the GUE Tracy–Widom law. Its gap formula is $F_2(s)=\det(I-K_{\mathrm{Ai}})_{L^2(s,\infty)}$. See [Matetski–Quastel–Remenik](https://arxiv.org/abs/1701.00018), [Dauvergne–Ortmann–Virág](https://arxiv.org/abs/1812.00309) and [Tracy–Widom](https://arxiv.org/abs/hep-th/9211141).

In this repository the [prime-phase passage field](RH/PrimePhasePassageAirySheet.md) specifies a sampling law, an ordered path maximum, centering, and edge scaling. The cubic Pareto interior is a deterministic squared residual. A Tracy–Widom conclusion here would require an independently justified random observable and convergence to the passage or edge law. An RH application would also require an estimate that detects each fixed horizontal displacement on the very same sequence. Neither a bulk sine limit nor an edge height marginal supplies that estimate.

A separate possible question concerns the maximum frequency of the finite legal DPP. One sufficient target is to find an edge center $b_n$ and width $a_n>0$ such that, for each fixed $s$, the kernel
$$
 \widehat K_n(x,y)=\frac{a_n}{2\pi}K_n(b_n+a_n x,b_n+a_n y)
$$
converges after gauge conjugation to the Airy kernel in trace norm on $L^2(s,\infty)$. The Jacobian converts the Mellin reference measure to $dx$. The half-line void formula and [continuity of the Fredholm determinant](https://arxiv.org/abs/0804.2543) would then give $\mathbb P((\max X_n-b_n)/a_n\le s)\to F_2(s)$. The fixed-window results neither choose such an edge nor prove this operator estimate.

### A precise comparison for a marked edge

[MellinMarkedEdgeComparison.lean](Analysis/MellinMarkedEdgeComparison.lean) proves the finite inequality
$$
 \mathbb P(Y\le a)-\mathbb P(X\le a-d)\le \mathbb P(Y-X<d)
$$
for arbitrary dependence between $X$ and $Y$. In particular, if both edge marginals tend to a common CDF $F$ with $F(a)>F(a-d)$, failures of a proposed shift $Y-X\ge d$ cannot have vanishing probability.

The repository's [unnormalized marked determinant](Analysis/MellinMarkedFredholm.lean) gives a concrete application. For a fixed actual zero $\rho$ already in the cutoff and fixed $t,L>0$, the excess of the marked determinant over one at later heights is at least $t(L|\Re\rho-1/2|)^2$. Suppose the marked and unmarked observations share a limiting CDF that separates every fixed positive shift, and their difference dominates this determinant excess up to each fixed tolerance with failure probability tending to zero. Then $\Re\rho=1/2$. The comparison uses the same sampled configuration for each pair of observations. This theorem leaves both the edge limits for the proposed observations and the arithmetic coupling to the actual determinant as explicit inputs.
