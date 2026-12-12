# Critical-line sign correlations and occupied windows

For the dyadic block $(T,2T]$, let $D=N(T,2T)$, $L=\log T/(2\pi)$,
$h=q/L$, $m=2^n$, $d=h/m$. Integrals over starts carry the factor
$L/D$. The finite identities keep the exact factor even near the edges.
Write $U$ for the normalized mass of occupied starts and $P(T,q,n)$
for the corresponding mass of starts with at least one odd cell.
Use $D>0$ and $T>1$ for comparisons with the first moment.

## Even products and clipping

Let $N_0(0,t)$ count critical-line zeros with multiplicities and put
$s(t)=(-1)^{N_0(0,t)}$.
Freeze its argument at the nearer endpoint outside the block. Write
$s_j=s(t+jd)$ for this clipped version. A reflected pair contributes
an even number to every prefix, so the event that cell $j$ has odd
population is exactly $s_{j-1}\ne s_j$. The event of no detection is
that every endpoint sign agrees with the initial one. Thus

$$
 G=1-2^{-m}\prod_{j=1}^m(1+s_0s_j)
  =2^{-m}\sum_{A\subseteq [m]}(1-\chi_A),\qquad
 \chi_A=s_0^{|A|}\prod_{j\in A}s_j .
$$

This is a bijection onto the even endpoint subsets. Include the initial
endpoint precisely for odd $|A|$. Lean indexes the selected right
endpoints from zero. The exact signed-contour expression is
$\chi_A=\cos(\pi\sum_{j\in A} C_T(t,jd))$ for the clipped count $C_T$.
Integrate the **defect** $1-\chi_A$ as a unit. Both terms separately
have a constant background on the real line.

At good heights $1\le a<b$, exponentiation of the integral of
$\Lambda'/\Lambda$ along the right half-contour gives
$\Lambda(1/2+ib)/\Lambda(1/2+ia)$. Its argument is $\pi N(a,b)$
modulo $2\pi$. Dividing by the positive archimedean moduli gives

$$
 \frac{Z(a)}{|Z(a)|}\frac{Z(b)}{|Z(b)|}=s(a)s(b)
$$

for the **unclipped** prefix signs. No simple-zero assumption enters.
Consequently, with $J_A=(L/D)\int_{\mathbb R}(1-\chi_A)\,dt$, replacing
the full integral by the normalized Hardy sign defect on $(T,2T-h]$
loses between zero and $4q/D$. There are two strips of length at most
$h$, and the defect is at most two. This bound survives averaging over
all characters.

For two cells precisely two of the three endpoint pairs disagree when
there is a hit. Translation invariance on the whole line gives
$P(T,q,1)=P(T,q/2,0)+P(T,q,0)/2$. At four cells nontrivial four-point
terms occur. Pairwise moments alone do not determine the all-equal
probability in general. For example, four independent fair signs and a
uniform sign vector conditioned on product $+1$ have identical two-point
moments but all-equal probabilities $1/8$ and $1/4$, respectively.

## Sine reference

Use the unit-intensity kernel $K(x,y)=\operatorname{sinc}(\pi(x-y))$,
where $\operatorname{sinc}(z)=\sin(z)/z$ with continuous value one.
It is the Fourier projection on $[-1/2,1/2]$. Restricting to a bounded
window gives a positive trace-class contraction by factoring through
the Hilbert–Schmidt truncated Fourier transform. Hence a sine process
exists by [Soshnikov, Theorem 3](https://arxiv.org/abs/math/0002099).
Lean takes a finite-window realization with the defining binomial
moments on Borel subsets as its model input. It proves the following
identities and the error estimate from those moments.

Set $E_A=\triangle_{j\in A}(0,jq/m]$, where the triangle denotes
symmetric difference. Each point contributes the product of the
prefix multipliers. It contributes $-1$ precisely on $E_A$.
For $N_B=\#(X\cap B)$, $B\subseteq(0,q]$, write

$$
 c_k(B)=\mathbb E\binom{N_B}{k}
   =\frac1{k!}\int_{B^k}\det[K(x_i,x_j)]\,dx .
$$

The Gram bound gives $0\le c_k(B)\le q^k/k!$, so the absolute sum for
a multiplier $1+z$ is at most $e^{|z|q}$. The finite binomial
identity under expectation proves
$$
 \mathbb E\chi_A
 =\mathbb E(-1)^{N_{E_A}}
 =\sum_{k\ge0}(-2)^k c_k(E_A)
 =\det(I-2K_{E_A}).
$$
This is the Fredholm series with multiplier $-2\mathbf1_{E_A}$
in the perturbation of the identity. Compare the positive-parameter
setup in [Charlier, (1.1)](https://arxiv.org/abs/1906.11079).
Absolute summability justifies the negative parameter directly.

Write $G_m=2^{-m}\sum_A(1-\det(I-2K_{E_A}))$ and
$F=1-\det(I-K_{(0,q]})$. For the link to the repository's Palm
normalization, partition the stationary $(k+1)$-cube by its least
coordinate $u$. Ties have zero determinant. The $k+1$ contributions
are equal. Subtract $u$ from the remaining coordinates and apply the
Schur complement at the least point. Thus
$$
 c_{k+1}((0,q])=\int_0^q c_k^{!0}((0,v])\,dv .
$$
Summation yields $F=\int_0^q\det(I-K^{!0}_{(0,v]})\,dv=q-b_1(q)$.
This coefficient proof in Lean is independent of any realization.

A missed nonempty configuration contributes at least one unordered pair
inside one cell. With $w=q/m$ and
$1-\operatorname{sinc}^2 x\le x^2/3$, the expected number of pairs in a cell is at most
$\frac{\pi^2}{6}\int_0^w\int_0^w(x-y)^2\,dx\,dy=\pi^2w^4/36$.
It follows that
$$
 0\le R_s=F-G_m\le\pi^2 q^4/(36m^3).
$$

## Direct limit of the averaged determinant

The realization above is useful for the sharp finite mesh estimate. It
can be removed from the limiting comparison. Here is the proof of
[gridMass_tendsto](Analysis/SineParityLimit.lean).

For a tuple $x\in(0,q]^k$ put $w_A(x_i)=1-2\mathbf1_{E_A}(x_i)$.
The integrand of the averaged $k$th Fredholm term, before division by
$k!$, is
$$
 (-1)^k\det K[x]\;
 2^{-m}\sum_A\prod_{i=1}^k(1-w_A(x_i)).
$$
Expand the last product over coordinate subsets $S$. After summing in
$A$, the character attached to $S$ contributes the factor
$$
 \prod_{j=1}^m\left(1+\prod_{i\in S}
 (1-2\mathbf1_{(0,jq/m]}(x_i))\right).
$$
If the coordinates are distinct, for each nonempty $S$ take the first
grid endpoint weakly to the right of its smallest coordinate. Once the
mesh is finer than the minimum separation, this prefix contains exactly
one coordinate of $S$, so that factor vanishes. Singletons need no
separation. The empty subset contributes $2^m$. When coordinates
coincide, the determinant is zero. Thus each integrand eventually equals
the stationary void integrand. It is bounded by $2^k$ on the cube.
Dominated convergence first on the cube and then in the series, using
$(2q)^k/k!$, gives $G_m\to F$ for each fixed $q>0$.

The terms of orders zero and one are already exact on every grid.
For $0<q\le1$, the remaining absolute series is bounded by
$4e^2 q^2$ by shifting the index down by two. Hence
$|G_m-q|\le4e^2q^2$ uniformly in depth. This coarse estimate
works even if the depth is specified before the width.

## Which comparison remains?

Let $R_T=U-P$ and $E_m=2^{-m}\sum_A(1-\det(I-2K_{E_A})-J_A)$.
Exactly $F-U=E_m+R_s-R_T$. In particular
$$
 E_m-m B(1,T,q/m)\le F-U
       \le E_m+\frac{\pi^2 q^4}{36m^3}.
$$
A uniform per-character bound incurs no exponential factor. Cancellations
in the signed average are allowed. Only the reference discretization
error enters the right-hand inequality. No arithmetic stop-loss estimate
is required for that direction.

For each positive rational $q$, ask that for every $\epsilon>0$
and every depth threshold there be a fixed depth beyond that threshold
with $E_m\le\epsilon$ eventually in $T$. This is `SignUpper`.
The displayed upper bound proves the occupied lower comparison. Conversely,
the full rational occupied family gives it by bounding $R_T$ at $q/m$
using the small-width Palm loss. This equivalence uses the family of widths.
Neither it nor the finite error formula supplies the missing estimate.

## The small-width arithmetic consequence

Write $g_j=L(\gamma_{j+1}-\gamma_j)$ for the internal gaps of the
dyadic block, counting multiplicities, and let
$$
 A_T(r)=D^{-1}\#\{j:g_j\le r\},\qquad
 B_T(q)=D^{-1}\sum_j(q-g_j)_+.
$$
These are `inclusive T 1 r` and `potential 1 T 1 q`. In particular
$A_T$ includes ties. The exact identity
$$
 E_m=G_m-q+B_T(q)+(U-P)
$$
has two nonnegative arithmetic losses. The bounds
$(q-r)A_T(r)\le B_T(q)\le q A_T(q)$ for $0\le r<q$ and
$m B_T(q/m)\le q A_T(q)$ give, **for every depth** and $0<q\le1$,
$$
 (q-r)A_T(r)-4e^2 q^2\le E_m\le 2q A_T(q)+4e^2q^2.
$$
Consequently the following are equivalent in
[OccupiedWindowShortGaps](Analysis/OccupiedWindowShortGaps.lean).

* For every $\epsilon>0$ there are $0<q<\epsilon$ and a single fixed
  $n\ge0$ such that eventually $E_{2^n}(T,q)\le\epsilon q$.
* For every $\epsilon>0$ there is $r>0$ such that eventually
  $A_T(r)\le\epsilon$.

For the forward direction use $r=q/2$ with tolerance small enough
to absorb the quadratic term. For the converse use $q$ sufficiently
small below $r$. In fact the bound then holds simultaneously at every
depth. The latter condition implies density one of simple critical-line
zeros by the signed coverage criterion, since $B_T(r)/r\le A_T(r)$.
All fixed parameters are chosen before the height limit.

The full comparison imposes a rate. At any positive width where
`SignUpper` holds, the analytic grid limit forces
$\limsup_T B_T(q)\le b_1(q)$. Near zero
$b_1(q)=\pi^2 q^4/36+O(q^6)$. In the preceding inequality choose
$q=4r/3$, the minimizer of $q^4/(q-r)$ for $q>r$. Thus
$$
 \limsup_T A_T(r)\le
 \frac{64\pi^2}{243} r^3+
 \frac12(4/3)^6 C_{\rm Palm}\,r^5,
 \qquad 0<4r/3\le \min(1,1/\pi).
$$
Here $C_{\rm Palm}$ is `palmCoverageErrorConst` and one needs
the sign estimate at $4r/3$ alone. If only rational widths are
available, first take rational $r$ and then approximate an arbitrary
$r$ from above within the open range using monotonicity of $A_T$.

The weak condition cannot replace the full comparison as a matter of
point configuration geometry. Take a uniformly shifted period-two
array with points at $0,a$ in each period and $0<a<1/2$. All points
are simple and the weak condition holds. At $q=2a$ the stop-loss is
$a/2$, whereas $b_1(2a)=O(a^4)$. Fix any sufficiently small $a$.
No refinement can correct that deficit. This example concerns the
logical strength of these bounds only.

## A numerical partial upper bound from isolated zeros

**Finite transfer in Lean, analytic input on paper.**
Let $I_T(q)$ count the occurrences in the block separated from all
other occurrences in the block by at least $q/L$. Each such occurrence
$\gamma$ supplies the interval of starts $[\gamma-q/L,\gamma)$ on
which exactly that occurrence is present. These intervals are disjoint.
A singleton produces a parity detection at every depth. Thus
[signError_isolated](Analysis/OccupiedWindowIsolation.lean) gives
$$
 P(T,q,n)\ge q I_T(q)/D,\qquad E_m(T,q)\le G_m(q)-q I_T(q)/D .
$$

Use [Lamzouri, Theorem 1.1](https://arxiv.org/abs/2610.26841) as an
external input. For some fixed $c>0$, at least a lower proportion
$13/20$ of all occurrences through $X$ have both adjacent gaps
greater than $2\pi c/\log X$ (the local $\log\gamma$ convention also
suffices). Apply this with $X=2T$. For $0<q\le c/2$ and $T\ge2$ we have
$q/L\le 2\pi c/\log(2T)$. At worst $N(T)$ of those occurrences lie
outside the block. The Riemann–von Mangoldt asymptotic gives
$N(T)/D\to1$ and $N(2T)/D\to2$. It follows that
$$
 \liminf_{T\to\infty}\inf_{0<q\le c/2}\inf_{n\ge0}P(T,q,n)/q
 \ \ge\ 2(13/20)-1=3/10 .
$$
In particular at each such fixed width,
$$
 \limsup_{n\to\infty}\limsup_{T\to\infty} E_{2^n}(T,q)
 \le F(q)-3q/10=7q/10-b_1(q).
$$
This is a one-sided arithmetic bound. Its right side is positive for
all sufficiently small $q$. The comparison requires a nonpositive
upper limit along a cofinal sequence of depths. A cumulative proportion
of $13/20$ alone cannot be used unaltered on a dyadic block.

## A positive unconditional two-point bound at all sufficiently small lags

**Written proof using classical estimates.** There exist absolute
$q_0,\eta>0$ such that, for every sufficiently large $T$, simultaneously
for every real $0<q\le q_0$,
$$
  \eta q\le P(T,q,0)\le U(T,q)\le q .
$$
The constants below are unspecified. In particular this argument gives
no leading coefficient one. The lower bound controls the normalized mass of starts with odd population,
a subset of the occupied starts.

Fix $0<\theta<1/100$, $X=T^\theta$, and the linearly tapered
reciprocal-square-root mollifier
$$
 B_X(s)=\sum_{\nu\le X}\alpha_\nu
 (1-\log\nu/\log X)\nu^{-s},\qquad
 \sum \alpha_\nu\nu^{-s}=\zeta(s)^{-1/2}\quad(\Re s>1).
$$
Take
$$
 F_T(t)=-T^{1/4}\frac{\Xi(t)}{t^2+1/4}
 e^{(\pi/4-1/(2T))t}\,|B_X(1/2+it)|^2 .
$$
Here $\Xi(t)=\xi(1/2+it)$. On $[T,2T]$ the multiplier of
$Z(t)|B_X(1/2+it)|^2$ is positive and bounded above and below by
absolute constants by Stirling. The following are external analytic inputs.

* [Gonek and Ivić, Lemmas 2 and 3](https://arxiv.org/abs/1604.00517)
  give $\int_T^{2T}|F_T|\ge cT$ and $\int_T^{2T}|F_T|^2\le BT$
  for some $c,B>0$ and all large $T$.
* Selberg's short-integral estimate, Titchmarsh, *The Theory of the
  Riemann Zeta-Function*, Lemma 10.17, gives
  $\int_{\mathbb R}|\int_t^{t+H} F_T(v)\,dv|^2 dt
  \ll H T/\log X$. See the [three estimates in Siu's notes](https://people.math.harvard.edu/archive/213b_spring_05/selberg_theorem.pdf)
  and [Heath-Brown, equation (1)](https://www.researchgate.net/profile/Roger-Heath-Brown/publication/225775523_Zeros_of_the_Riemann_Zeta-function_on_the_critical_line/links/54db679c0cf233119bc61e58/Zeros-of-the-Riemann-Zeta-function-on-the-critical-line.pdf).
  Use the original linear taper, $\delta=1/T$, and multiply the
  unscaled mean square by $T^{1/2}$. For $H=C/\log T$ the parameter
  $a=1/(\theta C)$ in $H=1/(a\log X)$ satisfies
  $(a+2)\theta<1/4$ for large $C$. The bound is uniform as $a$
  decreases. We do not switch to Heath-Brown's modified taper.

Put $I=[T,2T-H]$ and $\sigma(t)=\operatorname{sgn}Z(t)$.
For $0\le v\le H$, shifting the integration domain by $v$ loses
at most $\sqrt{BTH}$ in the absolute first moment. Meanwhile
$$
 \left|\frac1H\int_I\sigma(t)\int_0^H F_T(t+v)\,dv\,dt\right|
 \ll\frac{T}{\sqrt{H\log X}}=\frac{T}{\sqrt{C\theta}} .
$$
Choose $C$ sufficiently large, then $T$ sufficiently large.
Averaging the difference shows that some $0<v\le H$ satisfies
$$
 \frac c2 T\le \int_I (|F_T(t+v)|-\sigma(t)F_T(t+v))\,dt
  =2\int_I |F_T(t+v)|\,\mathbf1_{\sigma(t)\ne\sigma(t+v)}\,dt .
$$
Zeros at the endpoints form null sets. By Cauchy–Schwarz the disagreement
set has measure at least $c^2T/(16B)$. No division by the mollifier is
needed. Throughout $I$ this is the single-cell parity event almost
everywhere. Since $LT/D\to 1$, for all sufficiently large $T$ there
is a lag $u=Lv\in(0,Q]$, $Q=C/(2\pi)$, with
$P(T,u,0)\ge a_0=c^2/(32B)$.

The last step removes the unspecified lag. Write $p(x)=P(T,x,0)$.
The clipped sign function is defined on the entire real line. Its
translation disagreement is subadditive by the triangle inequality
and translation invariance. Thus $p(x+y)\le p(x)+p(y)$ for $x,y\ge0$.
Write $u=kq+r$, $k=\lfloor u/q\rfloor$, $0\le r<q$.
The first moment gives $p(r)\le r$, hence
$$
 q(p(u)-q)\le Qp(q).
$$
Taking $q_0=a_0/2$, $\eta=a_0/(2Q)$ proves the claim. The estimate
also applies to arbitrarily fast shrinking positive lags. For the
unclipped interior sign correlation this gives a deficit from one
between constant multiples of $q$ by the edge estimate and $LT/D\to1$.
At any larger fixed width, monotonicity of occupation gives at least
$\eta\min(q,q_0)$.

Lean verifies the finite contour identities, the Hardy endpoint and
edge formulas, the weighted disagreement inequality, and the transfer
between lags. In `all_lags_of_weighted_mean` choose the weights
$w_v(t)=\mathbf1_I(t)|F_T(t+v)|$, energy bound $BT$, and
any threshold slightly below $cT/2$ to have strict mean excess. The
mollified moments and short-integral estimate remain external to Lean. The scalar gap between a positive
coefficient and one remains. For comparison, the target is
$F(q)=q-\pi^2q^4/36+O(q^6)$ at small $q$, and the existing moving-width
density criterion requires $P(T,q(T),0)/q(T)\to1$.

As a check on the strength of the lower bound, uniformly translate a
period-four configuration with one simple point at 0 and a triple
point at 2 in each period. It has unit intensity. For $0<q<2$ every
occupied interval meets exactly one location of odd multiplicity, so
$P=U=q/2$ at every depth, and only one quarter of the occurrences are
simple. This example tests the logical strength of a positive linear
bound alone. It makes no assertion about the zeta zeros.
