# Paired signs of the Hardy function and sine correlations

The target is condition (i) of [Arias de Reyna and Rodgers, Theorem 2](https://arxiv.org/abs/2311.13441).
Write $L_T=\log T/(2\pi)$ and take **one** uniform $t$ in $(T,2T)$ throughout.
All counts include multiplicities. Write $S(x)=\sin(\pi x)/(\pi x)$ with $S(0)=1$,
$D_d(x)=\det(S(x_i-x_j))$, and $A_T(f)$ for the expected ordered
factorial test of $f$ on the positions $L_T(\gamma-t)$.

## Lean results

All declarations in the first two rows are in
`RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy`.

| Module | Entry points | Scope |
| --- | --- | --- |
| [PairedHardySigns](Analysis/PairedHardySigns.lean) | `signs_eq`, `eventually_witness`, `mass_integral`, `density_integral`, `pointwise_lower`, `lower_of_signs`, `conditionI_of_signs` | Sign parity, occurrence labels, exact averaging, conditional transfer by two applications of Fatou |
| [HardySignPairBudget](Analysis/HardySignPairBudget.lean) | `charge_bounds`, `detection_loss`, `paired_sign`, `paired_mean`, `countAt_mean`, `countAt_integrable`, `hardy_pair_lower`, `paired_budget`, `simultaneous_of_moments`, `paired_subdivision`, `triangle_certificate`, `tail_product`, `sin_bound`, `majorizes_overlap`, `fourier_budget` | Finite detection error, two-interval probability bound given moments, Euler product majorant and rational cost estimates |
| [OneSidedSineTests](Analysis/OneSidedSineTests.lean) | `label_summable`, `sine_integrable` | Existing summability and integrability facts made reusable |

The main arithmetic obligation is `SignLower` below. `UpperSineCovers` also
remains an explicit Lean hypothesis. Neither the analytic comparison with
band-limited statistics nor convergence in law is asserted as a Lean result.

## The transfer

For $d=k+1\ge 2$ and $\delta=2^{-m}$, let $I_m(x_i)$ be the unique
cell $((j-1)\delta,j\delta]$ containing $x_i$. Denote by $P_T(m,x)$ the
probability that the Hardy function $Z$ has opposite signs at the two
endpoints of $t+I_m(x_i)/L_T$ for **every** $i$. Endpoints at zeros are
null. The contour identity, including the even off-line contribution,
gives
$$
 \frac{Z(a)}{|Z(a)|}\frac{Z(b)}{|Z(b)|}=(-1)^{N(a,b]}
$$
at good heights $1\le a<b$. No simplicity assumption is needed.
In distinct cells every simultaneous flip supplies an ordered tuple of
distinct labels. One can choose the first label after each left endpoint.

`SignLower` means that for each $d$ and almost every distinct tuple,
$$
 \liminf_{m\to\infty}\liminf_{T\to\infty}\delta^{-d}P_T(m,x)\ge D_d(x).
$$
Lean uses every strict threshold $0<a<D_d(x)$, eventually in $m$, then
eventually in $T$. A negative threshold is automatic.

For nonnegative continuous compactly supported $f$, distribute the expected
factorial mass in each product cell uniformly over that cell. The density
$H_{m,T}(x)$ has integral exactly $A_T(f)$ by Tonelli, even for cells
with repeated indices. For distinct cells and $b$ a nonnegative lower
bound for $f$ on the cell, $H_{m,T}(x)\ge b\delta^{-d}P_T(m,x)$ eventually
in $T$. At each tuple with $D_d(x)>0$ the coordinates are distinct. The
mesh diameter in sup norm is at most $\delta$, so $b$ may approach $f(x)$.
For any sequence $T_n\to\infty$ the sign hypothesis gives
$$
 (f(x)D_d(x))_+ \le \liminf_m\liminf_n H_{m,T_n}(x)
$$
almost everywhere. Fatou first in $m$ and then in $n$ yields
$\int f D_d\le\liminf_n A_{T_n}(f)$. Taking a sequence of violations proves
`LowerSineTests`. Subtraction from a dominating probe satisfying
`UpperSineCovers` gives `ConditionI`. The published restricted-support
theorem under RH provides such covers on paper, as described in the
[earlier reduction](https://github.com/Cnoack3/RiemannResearch/commit/b8020d04055d8366dabcabebed100a6e0c9a11af).
Theorem 2 of Arias de Reyna and Rodgers gives the process interpretation.

Conversely, under convergence in law to the sine process, the parity
probabilities converge for each fixed mesh because the limit misses the
endpoints almost surely. For counts $n_i$ and $q(n)=(1-(-1)^n)/2$,
$$
 0\le\prod_i n_i-\prod_i q(n_i)
 \le \sum_i n_i(n_i-1)\prod_{j\ne i} n_j .
$$
This is `detection_loss`. For disjoint cells in the sine process the last
expectation is at most $d\delta^{d+1}$ by the unit Gram bound at order
$d+1$. The first product has expectation $\int_{\prod_i I_m(x_i)}D_d$.
Dividing by $\delta^d$ and shrinking the mesh proves equality in the
sign criterion. This converse uses external point-process arguments.

## A lower bound for two prescribed intervals under RH

The following fixed-length result uses [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123).
The Fourier argument and the comparison with the restricted-support pair theorem are on paper. The indicated
inequalities and their constants are proved separately in Lean.

For fixed $a,b\in\mathbb R$ put $\lambda=7/8$ and
$$
 B_T(a)=\{Z(t+a/L_T)Z(t+(a+\lambda)/L_T)<0\}.
$$
Then
$$
 \liminf_{T\to\infty}\mathbb P_T(B_T(a)\cap B_T(b))\ge 191/1440 .
$$
Lean derives the first moment and integrability for the actual zeta counts. In `hardy_pair_lower` the only remaining inputs are the two marginal upper bounds `SecondMoment a` and `SecondMoment b`, established below on paper.

No separation condition is needed. The joint estimate uses two marginal
second factorial moments and allows arbitrary dependence.

### The majorant

Use Fourier phase $2\pi iux$. Put
$h(u)=(1+\cos(2\pi u)/3)\mathbf 1_{[-1/2,1/2]}(u)$, $g=\check h$,
$\Phi=g^2$. For $|x|<1$,
$$
 g(x)=S(x)+\tfrac16(S(x-1)+S(x+1))
     =S(x)\frac{1-2x^2/3}{1-x^2}.
$$
For $s=|x|<1$, Euler's sine product gives
$$
 g(x)=(1-2s^2/3)\prod_{j=2}^\infty(1-s^2/j^2)
 \ge (1-2s^2/3)^2.
$$
Indeed $j^{-2}\le 2/(2j-1)-2/(2j+1)$, and the product of the factors
is at least one minus the sum of their deficits. The Lean proof uses
the finite bound with final correction $2/(2n+3)$ and
`Real.tendsto_euler_sin_prod`. To see that $\Phi(x)$ dominates
$(1-|x|/\lambda)_+$ it suffices to check $0\le s\le 7/8$.
The polynomial difference $(1-2s^2/3)^4-(1-8s/7)$ equals
$$
 s\left(\frac87-\frac{1059527}{937500}-\frac{34457s}{5062500}
      +\frac{(s-7/10)^2 Q(s)}{253125}\right)
$$
where $Q(s)=583821+294025s-351400s^2-226500s^3+70000s^4+50000s^5$.
On $[0,1]$ the affine part is positive and $Q(s)\ge 5921$.

Plancherel and $\widehat{S^2}=(1-|u|)_+$ give the exact cost
$$
 C=\int_{\mathbb R}\Phi(x)(1-S(x)^2)\,dx
  =\int h^2-1+\iint h(u)h(v)|u-v|\,du\,dv
  =\frac7{18}-\frac{13}{36\pi^2}<\frac{127}{360}.
$$
For the computation, $\int h=1$ and $\int h^2=19/18$. On $[-1/2,1/2]$, integration against $|u-v|$ sends $1$ to
$u^2+1/4$ and $\cos(2\pi v)$ to $-(1+\cos(2\pi u))/(2\pi^2)$.
The double integral thus has constant, cross and quadratic terms
$1/3,-1/(3\pi^2),-1/(36\pi^2)$ respectively. For strict Fourier support,
approximate $h$ by real even smooth functions supported compactly inside
$(-1/2,1/2)$ in both $L^1$ and $L^2$. Their inverse transforms converge
uniformly and in $L^2$. Since $g$ is uniformly positive on
$[-\lambda,\lambda]$, multiplying by factors tending to one from above
makes the approximants at least $g$ there. Squaring gives nonnegative
Schwartz majorants $\Phi_r$ with Fourier support compactly in $(-1,1)$,
positive minimum on the overlap interval and costs $C_r\to C$.

### The physical count moment

Write $n_a=N(t+a/L_T,t+(a+\lambda)/L_T]$. Riemann–von Mangoldt gives
$\mathbb E_T n_a\to\lambda$ by integrating over the common center. Each
interior zero contributes $\lambda/(T L_T)$ and the bounded end regions
contain only $O_a(\log T)$ zeros. We claim
$$
 \limsup_T\mathbb E_T[n_a(n_a-1)]\le \lambda C .
$$
Here are the details ensuring that the normalized-coordinate theorem
applies. Put $\theta(y)=y\log|y|/(2\pi)$ and fix $r$. Choose a
nonnegative Schwartz $\psi$ of integral one with Fourier support near
zero by squaring a real band-limited Schwartz function. Then
$\eta(x,y)=\psi(x)\Phi_r(x-y)$ has Fourier support in
$|\xi_1|+|\xi_2|<2$ if the support of $\widehat\psi$ is small enough.
Let $F_r(u)$ be its sum over ordered distinct labels with coordinates
$\theta(\gamma)-u,\theta(\gamma')-u$. The restricted-support theorem
gives $\int_Y^{2Y} F_r=Y(C_r+o(1))$ under RH. Dyadic summation gives
$\int_0^Y F_r=Y(C_r+o(1))$ by local integrability (Schwartz decay and
zero counting). Thus, for
$J_T=[\theta(T)-\sqrt T,\theta(2T)+\sqrt T]$,
$$
 \int_{J_T}F_r(u)\,du=T L_T(C_r+o(1)).
$$
For a pair contributing to $n_a(n_a-1)$ let $z=L_T(\gamma-\gamma')$.
The length of the intersection of the two admissible height intervals
with $(T,2T)$ is at most $\lambda(1-|z|/\lambda)_+/L_T$. Such a pair
lies in $[T-1,2T+1]$ eventually and $|z|\le\lambda$. Uniformly there,
$\theta(\gamma)-\theta(\gamma')=z+O(1/\log T)$ and
$\int_{J_T}\psi(\theta(\gamma)-u)\,du=1-o(1)$.
The positive minimum of $\Phi_r$ on $[-\lambda,\lambda]$ absorbs the
coordinate error multiplicatively. Summing the overlap bound therefore
gives $\mathbb E_T[n_a(n_a-1)]\le (1+o(1))\lambda\int_{J_T}F_r/(T L_T)$.
Take $T$ to infinity at fixed $r$ and then $r$ to infinity.

### What this gives on finer grids

The parity identity and $q(n)\ge n-n(n-1)$ give
$\liminf_T\mathbb P_T(B_T(a))\ge\lambda(1-C)>1631/2880$.
Apply $q(n)q(m)\ge q(n)+q(m)-1$ for the stated paired bound.
In fact the exact lower constant yielded by the proof is $2\lambda(1-C)-1=5/72+91/(144\pi^2)$.

For disjoint parents of length $7/8$ starting at multiples of $1/8$,
partition both into dyadic cells of mesh $2^{-m}$ for any $m\ge3$.
An odd parent count forces an odd child count (`paired_subdivision`). Hence the liminf in $T$
of the **sum** of joint flip probabilities over all cross-parent child
pairs is at least $191/1440$ for each $m$. This gives no such lower
bound on a prescribed child pair. In particular there is no interchange
of the liminf with that sum.

This limitation is substantial. The simple half-lattice example in
Lagarias and Rodgers, Theorem 3.1, passes the restricted-support tests.
At any separation outside $\tfrac12\mathbb Z$, sufficiently small cells
cannot both contain a point of any translate of that example. Its paired
odd-count probability there vanishes while $1-S(x_1-x_2)^2>0$.
It illustrates what the restricted-support information omits. It is
not a counterexample about actual zeta zeros or the additional hypotheses.
