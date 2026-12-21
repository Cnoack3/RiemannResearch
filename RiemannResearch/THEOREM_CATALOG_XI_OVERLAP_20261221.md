# Poisson overlap at the endpoint

Assume RH. No simplicity, pair correlation, GRH or ERH hypothesis enters the proofs.
For $s=1/2+h+it$, put $A_h(t)=\Re(\xi'/\xi)(s)$ and
$B_h(t)=\Re(\xi''/\xi')(s)$. Use $K_a(t)=a/(a^2+t^2)$ and $w(y)=1/(1+4y^2)$.
Both signs of the ordinates occur once. Write $m_y$ for the multiplicity and $r_y=m_y-1$.
For $0<h<1/2$ set

$$
O(h)=\frac1{2\pi}\int_{\mathbb R}K_{1/2-h}(t)\min(A_h(t),B_h(t))\,dt .
$$

Let $O_C(h)$ additionally cap the pointwise minimum at $C(h)\ge0$.

## The half-scale limit

[XiOverlapPositivity](Analysis/XiOverlapPositivity.lean) proves positivity of the first
field and nonnegativity of the second. Put $L=\xi'/\xi$, $v=1/L(s)$.
For $u=s-\rho$, the one-atom bound $\Re(1/u)\le\Re L(s)$ gives
$h|v|^2\le\Re(v)|u|^2$. Hence for $b\ge0$,

$$
|u+bv|^2\le(1+b)(|u|^2+b|v|^2),\qquad
\Re L(s)\le (1+b)\Re L(s+bv).
$$

The latter follows by summation over the actual zeros. Taking the right derivative
at zero gives $\Re(L+L'/L)=B_h(t)\ge0$. This avoids a separate Hadamard product
for the derivative.

[XiOverlapProfiles](Analysis/XiOverlapProfiles.lean) shows that at $t=y+hu$
the ratio $\min(A_h,B_h)/A_h$ tends to $r_y/m_y$. The local analytic orders
of $\xi,\xi'$ are $m_y,r_y$. The first field is exactly
$\sum_y m_y K_h(t-y)$. Splitting it into rows and using
[XiOverlapKernel](Analysis/XiOverlapKernel.lean) allows dominated convergence
on each row and then across the series. Indeed for $a=1/2-h$,

$$
 K_a(t)K_h(t-y)\le 8w(y)\big(hK_a(t)+aK_h(t-y)\big).
$$

The right side integrates to $4\pi w(y)$. The row bound with multiplicity
is summable by the full logarithmic derivative expansion. No uniform
minimum gap is required.

[XiPoissonOverlap](Analysis/XiPoissonOverlap.lean) gives the following statements.

* `overlap_limit` and `vanishing_iff` identify
$\lim_{h\downarrow0}O(h)=\sum_y r_y w(y)=\mathrm{deficit}/4$,
which vanishes exactly when all nontrivial zeros are simple.
* `capped_vanishes` gives $O_C(h)\to0$ for every nonnegative cap satisfying
$hC(h)\to0$. This includes diverging caps. In the rescaled variable the
additional ratio is at most $hC(h)/(hA_h(y+hu))\to0$.
* `half_upper` bounds $O(h)$ eventually by
$(2+\gamma_E-\log(4\pi))/4-43444975/12611068517$, about $0.00810287$.
* `eventually_small` gives $O(h)<689423/10^{18}$ for sufficiently small $h$
with the two external hypotheses of [CompanionCountBound](Analysis/CompanionCountBound.lean).
[Platt and Trudgian](https://doi.org/10.1112/blms.12460) supply simplicity through
$3\cdot10^{12}$, and [Bellotti and Wong](https://arxiv.org/pdf/2412.15470#page=1)
supply the stated counting estimate. These two inputs are not proved here.
The bound does not exclude a single double pair at $10^{13}$, which would
cost $2/(1+4\cdot10^{26})$.

## The sharp fixed-cap rate on paper

The following refinement is an analytic argument separate from the Lean statements above.
For the constant cap one,

$$
\boxed{\displaystyle
\lim_{h\downarrow0}\frac{O_1(h)}{\sqrt h}
   =\frac4\pi\sum_y w(y)\sqrt{r_y}.}
$$

To prove it, put $d=\sqrt h$, $a=1/2-h$, $U_h=\min(1,A_h,B_h)$.
Assign to ordinate $y$ the fraction $p_{y,h}(t)=m_yK_h(t-y)/A_h(t)$.
These fractions are nonnegative and sum to one. At $t=y+du$ with fixed
$u\ne0$, the local log derivatives give

$$
A_h(t)=m_y/(h+u^2)+o(1),\qquad B_h(t)=r_y/(h+u^2)+o(1).
$$

Indeed, removing the pole at $1/2+iy$ leaves a holomorphic remainder whose
real part vanishes there by reflection in the critical line. This holds for
the derivative as well, including when $r_y=0$. Thus $p_{y,h}(y+du)\to1$.
After the substitution $dt=d\,du$ the row for $O_1(h)/d$ converges
pointwise almost everywhere to

$$
\frac{K_{1/2}(y)}{2\pi}\min(1,r_y/u^2).
$$

For $d<1/4$ the row is dominated by $(2/\pi)\min(1,m_y/u^2)$, integrable
for each fixed $y$. The integral of $\min(1,r/u^2)$ is $4\sqrt r$ by
splitting at $|u|=\sqrt r$ (and is zero for $r=0$).

For domination over ordinates, $U_hp_{y,h}\le \min(1,m_yK_h(t-y))\le
2m_y d K_d(t-y)$. The last inequality follows by splitting at $|t-y|=d$.
Also $K_a(t)\le2K_{1/2-d}(t)$ since $1/2-d>1/4$ and $1/2-d\le a\le1/2$.
The product bound above, now with width $d$, bounds each integrated
normalized row by $8m_y w(y)$. Summation and passage to the limit are justified.

The same coefficient holds with $O_C(h)/\sqrt{hC(h)}$ whenever $C(h)>0$,
$hC(h)\to0$ and $h/C(h)\to0$. Take $d=\sqrt{h/C(h)}$ and divide the
two fields by $C(h)$ before capping at one. Their pole terms become
$m_y/(hC(h)+u^2)$ and $r_y/(hC(h)+u^2)$. The regular real parts are
$O_y(h)$ uniformly in a fixed neighborhood since they vanish on the
critical line and have bounded derivative there. This gives $o(1)$
after division by $C(h)$. The same majorants apply to the rescaled rows,
using $\min(1,m_y K_h(t-y)/C(h))\le2m_y d K_d(t-y)$ and $K_a\le2K_{1/2-d}$
for small $h$ (eventually $d\ge h$).

Wolfram checked the scalar kernel integrals and constants independently.
The vanishing of the square-root coefficient is open. The estimate $O_1(h)=O(\sqrt h)$ cannot on its
own exclude an exceptional zero. An estimate $O_1(h)=o(\sqrt h)$ along
any sequence tending to zero suffices.
