# Discrepancy of zeta ordinates at a prescribed circle scale

For fixed $\alpha>0$ write $L=\log T$, $x_\rho=\{\alpha\gamma\}$ and

$$
 M_T(y)=T^{-1}\left(\sum_{0<\gamma\le T}1_{[0,y)}(x_\rho)-yN(T)\right),
 \qquad D^*=\frac T{N(T)}\sup_{0\le y\le1}|M_T(y)|.
$$

All occurrences are counted with analytic multiplicity. The numerator of the signed measure uses the same inclusive height cut. For $\alpha=a\log p/(2\pi q)$ in lowest terms put $r=p^{-a/2}$ and

$$
 G(y)=\frac{\log p}{2\pi^2 q}\Im\log(1-r e^{2\pi i qy}).
$$

Set $G=0$ if no positive harmonic meets a prime power. Put $g=G'$. With this sign $g(0)<0$ at resonance. Write $F=M_T-G$.

## What is proved in Lean

The namespace is `RiemannResearch.Analysis.FZInterval`. The catalog lists the files and declarations. The results use the repository's unconditional fixed-frequency limit and zero-count normalization.

1. The signed reading of each complex periodic absolutely continuous $h$ tends to $\int_0^1 h g$ given $D^*\ll1/L$. Integration by parts gives exactly $-\int_0^1 M_T h'$. Centering eliminates the constant mode because $\int h'=0$. First use Fourier approximation for continuous tests against the centered difference, then $L^1$ approximation of the derivative with the uniform primitive bound.
2. Unconditionally, at every prime resonance $\liminf\|M_T\|_s\ge\|G\|_s$ for $1\le s<\infty$. For $s=\infty$ one obtains the supremum bound, in particular

$$
 \liminf_{T\to\infty} L D^*(T)
 \ \ge\ \frac{\log p}{\pi q}\arcsin r.
$$

The formal statements use every strict lower threshold eventually, avoiding any boundedness assumption on the sequence. On a hypothetical low-moment subsequence the first moment is bounded. Antisymmetric continuous tests cancel the constant mode. The tests $G|G|^{s-1}/(|G|+\delta)$ retain the $s=1$ endpoint. The maximum of $|G|$ is attained at $\arccos(r)/(2\pi q)$. Under uniform convergence both the resonant equality and the flat zero limit follow.

3. For $0\le x\le y\le1$, monotonicity gives $F(x)-F(y)\le B(y-x)$ with $B=N(T)/T+\operatorname{Lip}(G)$. Both endpoints vanish. Two quantitative ways to use this are given below. No arithmetic upper estimate is hidden in the definition of the slope.

### Length of bad endpoints

Write $E_T(u)=|\{y\in[0,1]:|F(y)|>u\}|$ for Lebesgue length. The exact finite upper bound is

$$
 |F(y)-F(x)|\le 2u+B E_T(u)\qquad(u\ge0).
$$

A positive excess $F(y)-u$ fills at least $(F(y)-u)/B$ to the right. A negative excess $-F(x)-u$ fills at least $(-F(x)-u)/B$ to the left. Those two sets are disjoint. This accounts for the single coefficient of $B$. For a wrapping arc the same difference works because the total mass is zero.

If eventually $E_T(u)\le C/L$, the all-arc limsup is at most $2u+C/(2\pi)$. In particular $u=\alpha/8$ and $C=\pi\alpha/2$ suffice for the Ford–Soundararajan–Zaharescu $\alpha/2$ bound. This single-threshold condition permits positive error. Uniform convergence is equivalent to the family $E_T(u)\le u/L$ eventually for every fixed $u>0$. The threshold in height may depend on $u$.

### Two one-sided comparisons of averages

Put $d=c/L$, $c>0$ fixed, and $V(x)=d^{-1}\int_x^{x+d}F(t)\,dt$. It suffices to bound

$$
 V(x)-V(1-d),\qquad V(0)-V(x)
$$

from above by $A+o(1)$ simultaneously for $0\le x\le1-d$. The two slope triangles cost $Bd/2$ each. Thus $\limsup\sup|F|\le A+c/(2\pi)$. Twice this bound applies to arcs. One bounded comparison at a single width with $G=0$ suffices for all AC tests. A sequence of costs tending to zero for the correct $G$ implies Conjecture A. Neither condition assumes RH.

## A proposed non-RH bound at each prescribed scale

**Research argument for review.** The following derivation aims at $D^*\ll_\alpha 1/L$ and hence the AC conclusion. It gives bounded $T$-normalized discrepancies. It does not give $o(T)$ arc errors or the constant $\alpha/2$. The arithmetic and analytic estimates in this section are paper arguments. Lean checks the general shift transfer and the final implication from the two endpoint estimates. The intermediate steps need independent review and formalization.

### 1. Moving the sampling shift

Fix $\lambda=1/\alpha$, $b=1/64$, $\theta\in\{b,2b\}$ and $\ell=\log X$. Use a sequence of large $X$ with successive ratio $4/3$. Write

$$
 M_\theta(s)=\sum_{k\le X^\theta}\mu(k)(1-\log k/(\theta\ell))k^{-s},
 \quad Z(t)=|(\zeta M_\theta)(1/2+i\lambda t)|^2.
$$

Choose $\phi\ge0$ smooth compactly supported inside $(1,2)$ and at least 1 on $[1.1,1.9]$. Set

$$
 J_X(v)=X^{-1}\sum_{j\in\mathbb Z} Z(j+v)\phi((j+v)/X),
 \quad I_X=X^{-1}\int Z(t)\phi(t/X)\,dt.
$$

The continuous mollified second moment gives $I_X=O_\lambda(1)$, also with a slightly larger cutoff (see Li–Radziwiłł, proof of Theorem 4, using Balasubramanian–Conrey–Heath-Brown). For each fixed $v\in[0,1]$, Li–Radziwiłł Theorem 3 with progression step $\lambda$ and shift $\lambda v$ gives

$$
 F_X(v):=J_X(v)-I_X=O_v(\ell^{-3/4}).
$$

Their weight on the sum is $\phi(j/X)$. The shift of this weight costs $O_v(1/X)$ in the normalized expression, by the mean value theorem and their result with the larger cutoff. The analogous integral replacement uses the continuous bound. Pointwise asymptotics alone would leave a gap for a moving $v$.

**Fourier tail.** We claim $F_X$ differs uniformly by $O(\ell^{-2})$ from a real trigonometric polynomial of degree at most $K=\lceil C_\lambda\log\ell\rceil$. Here is a direct high-frequency estimate, avoiding any cancellation in the mollifier coefficients.

Use the smooth approximate functional equation in Li–Radziwiłł Lemma 3 and §6, with $mn\le X^{1+1/32}$, on the support where $\lambda t\asymp X$. A fixed change of cutoff inside the rapid-decay range has negligible cost. Take the real part if necessary. The pointwise $O_\lambda(X^{-2/3})$ error in $|\zeta|^2$ times $|M_\theta|^2\ll X^\theta$ gives uniform $O(X^{-2/3+\theta})$ after normalized lattice summation. We estimate the Fourier series of the smooth finite approximant **before** restoring this remainder.

Unfolding its periodization, integrating by parts in $t$, and writing $u=mh$, $w=nk$ for the two products, bounds the absolute contribution to frequency $j>0$ by a constant times

$$
 \sum_{uw\le P}\frac{\tau(u)\tau(w)}{\sqrt{uw}}
 \left(1+X\left|\frac{\lambda}{2\pi}\log(u/w)-j\right|\right)^{-A},
 \qquad P=X^{35/32}.
$$

The factor $\tau$ bounds the number of product decompositions. The $s$th derivative of the smooth weight is $O_{s,\lambda}(X^{-s})$ uniformly in $m,n$, from the Mellin kernel $W(2\pi mn/(\lambda t))$ and the compact cutoff. The elementary bounds $h,k\le X^{1/32}$ give the displayed $P$. For $j\gg_\lambda\ell$ the frequency mismatch is $\gg j$, so the sum of those terms is negligible. For the remaining $O_\lambda(\ell)$ frequencies discard mismatches larger than $X^{-15/16}$ at negligible cost, taking $A$ large.

Reduce $u/w=a'/b'$ to lowest terms, with $u=a'd,w=b'd$. For one reduced fraction its total absolute contribution is

$$
 \ll \frac{\tau(a')\tau(b')}{\sqrt{a'b'}}
       \sum_{d\le \sqrt P}\frac{\tau(d)^2}{d}
 \ll \ell^4 (a'b')^{-7/16}.
$$

Here $\tau(d)^2\le d_4(d)$ and $\tau(n)\ll n^{1/16}$. Put $R=\exp(2\pi j/\lambda)$. The fractions lie within $O_\lambda(RX^{-15/16})$ of $R$. In $D\le a'b'<2D$ their denominators are $O(\sqrt{D/R})$, so distinct fractions differ by at least a constant times $R/D$. There are $O_\lambda(1+D X^{-15/16})$ of them and $D\gg R$. The dyadic sum is therefore

$$
 \ll_\lambda\ell^4\left(R^{-7/16}+X^{-15/16}P^{9/16}\right).
$$

The exponent of $X$ in the second term is $-165/512$. Sum this over $K<j\ll_\lambda\ell$ and use conjugation for negative frequencies. The first term has a geometric tail. Taking $C_\lambda$ large proves the claim.

**Remez transfer.** Write $P_X$ for the polynomial approximant to $F_X$, including the constant adjustment. For $\delta>0$ small enough the Tikhonov–Yuditskii inequality (Theorem 1.1) bounds the sup norm by at most

$$
 T_{2K}(\sec(\pi\delta/2))\le
 \exp(2K\,\operatorname{arcosh}(\sec(\pi\delta/2)))\le \ell^{1/4}
$$

times the sup on any measurable subset of length $>1-\delta$ in period-one coordinates. Choose $\delta$ after $C_\lambda$. The measurable sets on which $|P_X|\le 2\ell^{-1/2}$ for **all** sequence indices beyond $n$ increase to the whole period by the fixed-shift bound. For some finite $n$ their length exceeds $1-\delta$. Thus $\sup_v |F_X(v)|\le 3\ell^{-1/4}$ eventually. This last abstract implication is `fixed_to_uniform` with $r_n=\ell^{1/4}$. Periodicity supplies all real shifts. In particular $J_X(v)=O_\lambda(1)$ uniformly.

### 2. A local estimate that retains multiplicities

Use the shell $1.2X\le \alpha\gamma<1.6X$. These shells abut along the chosen sequence. Define
$$
 M^\flat=2M_{2b}-M_b,\qquad
 P(s)=M^\flat(s)\sum_{n\le X^{5/4}} n^{-s}-1,\qquad Q(s)=\zeta(s)M^\flat(s).
$$

The coefficients of $M^\flat$ equal $\mu(k)$ up to $X^b$. Hence the constant term cancels and the frequencies $\log n/\ell$ of $P$ lie in $[b,2]$. On $t\asymp_\lambda X$, $1/2-1/32\le\sigma\le3/2$, we have $Q(\sigma+it)=1+P(\sigma+it)+O_\lambda(X^{-1/4})$. Indeed Euler–Maclaurin at $N=\lfloor X^{5/4}\rfloor$ gives the pole term of size $O(N^{1-\sigma}/X)$ and a remainder $O(N^{-\sigma})$ (take enough derivatives, since $X/N\ll X^{-1/4}$). Multiply by $|M^\flat|\ll X^{(1/32)(1/2+1/32)}$. This proves the stated margin.

For every lattice center $t=\lambda(j+v)$ with $1.15X\le j+v\le1.85X$, put
$$
 A_t=1+\ell\int_{\mathbb R}|P(1/2+i(t+u))|^2(1+\ell |u|)^{-8}\,du.
$$
Then $\sum_t A_t\ll_\lambda X$ uniformly in $v$. For $|u|\le 0.04\lambda X$ apply step 1 at $v+u/\lambda$ and the preceding truncation, using positivity and the cutoff plateau. For larger $|u|$ use the global bound $|P(1/2+i\tau)|\ll X^{5/8+1/64}$ from absolute values. The tail of the integral kernel is $O_\lambda((X\ell)^{-7})$.

For real $v',w$ a local reproducing bound gives
$$
 |P(1/2+v'/\ell+i(t+w/\ell))|
 \ll_b A_t^{1/2}(1+|w|)^4
 \begin{cases} e^{-bv'/4},&v'\ge0,\\ e^{4|v'|},&v'<0.\end{cases}
$$
To see this, express the function of $w$ as a sum of $e^{-i\xi w}$, $\xi\in[b,2]$. Convolve with the inverse transform (using the matching negative-exponential convention) of $\chi(\xi)e^{-v'\xi}$ where $\chi$ is smooth, supported in $[b/2,3]$ and one on $[b,2]$. Ten integrations by parts bound the kernel by $(1+|w|)^{-10}$ times the displayed exponential factor. The exponential slack absorbs derivatives in $\xi$. Weighted Cauchy–Schwarz at the original center gives the power four.

Set $R=C_b(1+\log A_t)$ with $C_b$ large. If $R\le\ell/128$, the bound with $|w|\le1$ makes $|Q-1|\le 1/2$ throughout $R\le v'\le\ell/2$. Thus every zero in $|\gamma-t|\le1/\ell$ on or to the right of the line satisfies $0\le\ell(\beta-1/2)\le R$. At the center $1/2+R/\ell+it$ we have $|Q|\ge1/2$. On the disk of radius $4R/\ell$ the left edge stays in the truncation strip and $|Q|\le\exp(O_b(R))$. All of these right-hand zeros lie within radius $2R/\ell$. Jensen's inequality for zero counts, applied to $Q$, bounds their number with multiplicity by $O_b(R)$. Any extra zeros of the mollifier are harmless. Reflect across the line at the same ordinate.

If $R>\ell/128$, the unit-interval zero count $O_\lambda(\ell)$ and $\ell|\beta-1/2|\le\ell/2$ already give both conclusions with enlarged constants. In either case, for some fixed $c_0>0$ small enough,
$$
 \sum_{|\gamma-t|\le 1/\ell}\exp(c_0\ell|\beta-1/2|)\ll_\lambda A_t .
$$
Indeed the count costs $O(1+\log A_t)$ and the exponential can be made $O(A_t^{1/2})$.

Summing over $t$ bounds the weighted mass in any circle arc of radius $\alpha/\ell$ by $O_\alpha(X)$ in the shell. For the closest lattice index, the enlarged center range contains the entire shell with a fixed margin. For $X\gg_\alpha\sqrt T$ use $\ell\ge L/3$ eventually and $c< c_0/3$. Cover each distance band $m/L\le\|x_\rho-z\|_{\mathbb R/\mathbb Z}<(m+1)/L$ by $O_\alpha(1)$ such arcs. Sum the convergent weights $(1+m)^{-2}$ and then sum the geometric shells. The early heights cost $O_\alpha(\sqrt T L T^{c/2})$ using the crude count, so reduce $c$ below $1/2$ if needed. We obtain the exact analytic target `LocalMass`
$$
 \sup_z\sum_{0<\gamma\le T}
 \frac{e^{cL|\beta-1/2|}}{(1+L\|x_\rho-z\|_{\mathbb R/\mathbb Z})^2}
 \ll_\alpha T. \tag{1}
$$

### 3. The smoothed count and the two endpoints

Choose an even nonnegative Schwartz function $K$ of integral one with smooth Fourier transform supported on $[-1,1]$ (square an even real inverse transform supported in frequency on $[-1/2,1/2]$ and normalize). Periodize $HK(Hx)$ for $H=\eta L$, with $\eta>0$ fixed sufficiently small depending on $\alpha,c$. Denote the resulting trigonometric polynomial by $K_H$. Write
$$
 S_y(z)=\int_0^y K_H(z-t)\,dt,\qquad
 z_\rho=\alpha\gamma-i\alpha(\beta-1/2).
$$
Its constant coefficient is $y$ and the nonconstant coefficients are $O(1/|k|)$ uniformly in $y$. For a positive mode $e^{2\pi ikz_\rho}=X_k^{\rho-1/2}$ with $X_k=e^{2\pi k\alpha}$. For negative modes use conjugation and reflection in the critical line, with multiplicities. By Ford–Soundararajan–Zaharescu (1.6), for $1\le k\le H$,
$$
 \frac1T\left|\sum_{0<\gamma\le T}X_k^{\rho-1/2}\right|
 \ll_\alpha k e^{-\pi\alpha k}+T^{-1}e^{\pi\alpha k}L^2.
$$
This uses the bound $T$ on the oscillatory quotient even at a near hit. Take $\pi\alpha\eta<1/2$. After coefficient weighting the first majorant is summable and the errors are uniformly negligible. Therefore
$$
 \left|\sum_\rho\Re S_y(z_\rho)-yN(T)\right|\ll_\alpha T.
$$
In fact after division by $T$ the smoothed centered expression converges uniformly to $G(y)$ by fixed-mode Landau and the geometric tail.

For $x$ real write $W_e(x)=(1+H\|x-e\|_{\mathbb R/\mathbb Z})^{-2}$. Real smoothing changes $1_{[0,y)}(\{x\})$ by at most $O(W_0(x)+W_y(x))$, from the two kernel tails, including at a jump. The derivative is exactly $K_H(z)-K_H(z-y)$. Fourier inversion and integration by parts, followed by periodization, give
$$
 |K_H(x+iv-e)|\ll H e^{C H|v|}W_e(x).
$$
Indeed one can take the inverse transform on $[-1,1]$ with the multiplier $e^{-2\pi Hv\xi}$, differentiate in $\xi$ four times and absorb $(1+H|v|)^4$ in the exponential. Summing the real translates preserves the indicated decay. Integrate along the vertical segment. Taking $\eta$ smaller so that $(C+1)\alpha\eta<c$ absorbs the segment length as well. Since $\eta$ is fixed, switching from $H$ to $L$ in the denominator costs only a constant. This gives the per-occurrence majorization in `SmoothMajorant`.

The exact sharp remainder is
$$
 T M_T(y)=\left(\sum_\rho\Re S_y(z_\rho)-yN(T)\right)
   +\sum_\rho\big(1_{[0,y)}(x_\rho)-\Re S_y(z_\rho)\big).
$$
Use (1) at $0$ and $y$. The second sum is $O_\alpha(T)$ in absolute value. This is the finite step behind `hlawka_of_endpoints` and `ac_of_endpoints`. The proposed proof of the weakened upper bound therefore uses no assumption on the location of all zeros.

### 4. What remains for the sharp estimate

Taking absolute values in the final endpoint sum uses up an entire order $T$. To go further, retain its sign. Write $R_T(y)$ for that last sum divided by $T$. The smoothed term minus $G$ tends uniformly to zero for this one fixed bandwidth. Thus for any $0<u'<u$, eventually
$$
 E_T(u)\le|\{y\in[0,1]:|R_T(y)|>u'\}|.
$$
At a prescribed scale, proving this last length is at most $\pi\alpha/(2L)$ for $u'=\alpha/9$ would give the FSZ constant by taking $u=\alpha/8$. There is no need to prove uniform vanishing of all endpoint remainders to get that constant. The stronger collection of bounds needed for Conjecture A remains open here. Metric results with exceptional scales cannot decide a particular prime resonance.

**Review priorities.** Independently check the high-mode tail and its normalization, the compact-shift step, and the Jensen estimate before citing an unconditional improvement. The Lean proofs do not discharge the analytic premises of (1) or the smoothed majorant. No claim about RH follows from this discrepancy calculation.

## Sources

- [Ford and Zaharescu, Theorem 4, Corollaries 3, 5, 6 and Conjecture A](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=5) for the target and comparison.
- [Ford, Soundararajan and Zaharescu, Theorem 1 and (1.6)](https://arxiv.org/pdf/0805.2745#page=3) for the uniform-in-interval target and complex Landau formula.
- [Li and Radziwiłł, Theorem 3, the proof of Theorem 4, Lemma 3 and §6](https://arxiv.org/pdf/1208.2684) for the discrete mollified moment, the continuous comparison and the smooth approximate functional equation. [Published version](https://academic.oup.com/imrn/article-abstract/2015/2/325/654444).
- [Tikhonov and Yuditskii, Theorem 1.1](https://arxiv.org/pdf/1809.09726#page=2) for the trigonometric restriction inequality.
