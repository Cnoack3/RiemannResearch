# Counting zeros and testing alternating pairs

The core finite identities below have Lean declarations. The estimates at growing
height and the comparison with the sine process are paper arguments.
Throughout the application to zeta assume RH and that every nontrivial zero
has multiplicity one. The final GUE assertion remains open.

## The signed measure on a block

Write $s$ for a finite set of real sites. Start the path at $+1$ and set

$$
p(t)=(-1)^{\#\{x\in s:x\le t\}},\qquad
m_x=-(-1)^{\#\{y\in s:y<x\}},\qquad
J=\sum_{x\in s}m_x\delta_x.
$$

[ParityJump](Analysis/ParityJump.lean) gives the interval characterization
and the Jordan decomposition

$$
p(b)-p(a)=2J((a,b]),\qquad |J|=\sum_{x\in s}\delta_x .
$$

The convention at a site is the right limit. The mixed rectangular
increment of $p(u)p(v)$ on $I\times B$ is $4J(I)J(B)$ for half-open
intervals. For $x<y$ in $s$ the mark product is
$-(-1)^{\#(s\cap(x,y))}$. In particular the mixed increment has the
opposite sign from the positive-first alternating gap convention below.

Use $s=\{\gamma:L<\gamma\le U\}$. In
[ParetoCounting](RH/ParetoCounting.lean), for $1\le L<t\le U$ with good
endpoints the path equals the normalized modulo-two Gram entry
$\sigma(L,t)$. The variation on every $(a,b]\subseteq(L,U]$ is the
actual zero count, including when an endpoint is a zero. Integrating
$f\overline g$ against this variation gives the unweighted sampled Gram.
[ParetoJumpSlope](RH/ParetoJumpSlope.lean) proves, for good $L,U$ and
$L\ge1$, the identity of signed measures on measurable sets

$$
J=\operatorname{sgn}Z(L)\sum_{\gamma\in s}
\operatorname{sgn} Z'(\gamma)\,\delta_\gamma.
$$

Here $Z$ is Hardy's real function. Its derivative is nonzero at these
sites by simplicity. The proof computes the right sign using the limit of
the difference quotient. Using the value zero of $Z$ at the site in
place of the right sign would give an incorrect increment.

## A single interval and disconnected tests

Let $C_x$ be the set of parameters $t$ at which the test selects $x$,
write $X_x=1_{C_x}$, and set $M=\sum X_x$. The
[endpoint identity](Analysis/AlternatingGaps.lean) for arbitrary
scalar factors gives, with $w_x=1-2X_x$,

$$
(-1)^M-1=-2M+4Q,\qquad
Q=\sum_{x<y} X_x X_y\!\!\prod_{x<z<y}\!\!(1-2X_z)
 =\lfloor M/2\rfloor .
$$

[RankedParity](Analysis/RankedParity.lean) integrates each signed
term when each $C_x$ is measurable with finite measure. The theorem
`actual_test` in ParetoCounting specializes this to the product of
modulo-two entries on any finite family of disjoint measurable moving
intervals with good endpoints almost everywhere, inside a common block
and with left endpoints at least one. For the union the interior sign
uses only selected sites. With three sites and just the two outer ones
selected, the unique pair contributes $+1$ even though their original
index difference is two.

For $s=\{x_1<\dots<x_n\}$ and $(t,t+h]$, $h\ge0$, put

$$
A_s(h)=\sum_{i<j}(-1)^{j-i-1}(h-x_j+x_i)_+ .
$$

The admissible parameters for both sites form $[x_j-h,x_i)$.
Every site between the endpoints is then selected. Thus

$$
\int_{\mathbb R}\big((-1)^{M(t)}-1\big)\,dt=-2nh+4A_s(h).
$$

The exact second difference, for $r\ge0$, is

$$
A_s(h+r)-2A_s(h)+A_s(h-r)=
\sum_{i<j}(-1)^{j-i-1}\big(r-|h-(x_j-x_i)|\big)_+.
$$

This tests the alternating pair measure with a triangle, retaining
coincident gap lengths. Equivalently, in distributions on $h>0$,
$A_s''=\sum_{i<j}(-1)^{j-i-1}\delta_{x_j-x_i}$. The Lean statements
are the integral and finite difference formulas.

## Truncation and a positive lower bound

At each parameter, number just the selected sites in order. There are
$(M-k)_+$ pairs with index difference $k$. For $K\ge1$ set

$$
R_K(M)=\sum_{k=1}^K(-1)^{k-1}(M-k)_+,\qquad
D_K(M)=\left\lfloor (M-K)_+/2\right\rfloor.
$$

[AlternatingRanks](Analysis/AlternatingRanks.lean) and
[GapTransfer](Analysis/GapTransfer.lean) give

$$
Q=R_K(M)+(-1)^K D_K(M),\qquad
4(2K-1)D_K(M)\le M(M-1).
$$

For $K=1$ the stronger bound is $6D_1(M)\le M(M-1)$, sharp at $M=3$.
For $K\ge2$ the displayed constant is sharp.
Take $M=2K$ for even $K$ and $M=2K-1$ for odd $K>1$.
The signs give lower bounds at even ranks and upper bounds at odd ranks.

Suppose $d$ distinct sites $x$ have some later partner $f(x)$ in the
block with $f(x)-x\le a$. No injectivity of $f$ is needed. Each such pair
is visible for $(h-(f(x)-x))_+$ units of time. At each position with
$M>0$ the last active site cannot be a left partner, hence at most
$M-1\le2\lfloor M/2\rfloor$ such pairs are visible. Integration gives
the Lean bound `partner_floor`

$$
d(h-a)\le 2A_s(h).
$$

## What follows for actual zeros on a dyadic block

This section and the rest of the note are analytic arguments outside
Lean. Use $\ell=\log T/(2\pi)$, $V=T\ell$ and
$s_T=\{\ell(\gamma-T):T<\gamma\le2T\}$. Write $n_T=\#s_T$. For a
bounded finite union $E$ of disjoint half-open intervals inside
$[-H,H]$, put $C_x=x-E$ and

$$
A_T(E)=\int_{\mathbb R} Q(t)\,dt .
$$

Let $P_s(u)$ be parity for $s_T$ in $u+E$ and $P(u)$ that for the
full unfolded zeta configuration. Bad endpoints have measure zero. The
mean of the actual Gram products over the dyadic block is exactly

$$
\frac1V\int_0^V P(u)\,du =
1-2\frac{n_T}{V}|E|+4\frac{A_T(E)}V+\frac{B_T(E)}V ,
$$

$$
B_T(E)=\int_0^V(P-P_s)\,du-
\int_{\mathbb R\setminus[0,V]}(P_s-1)\,du .
$$

The two integrands vanish away from the inside and outside edge strips,
respectively. Each has absolute value at most two. Thus $|B_T(E)|\le8H$
and $|B_T((0,h])|\le4h$. No bound on the number of points in either
strip is needed.

The Riemann–von Mangoldt formula gives $n_T/V\to1$. Let
$S(x)=\sin(\pi x)/(\pi x)$, $S(0)=1$, and let $S_E$ be the integral
operator on $E$ with kernel $S(x-y)$. The remaining target is

$$
\boxed{\quad \frac{A_T(E)}{V}\ \longrightarrow a(E):=\frac{\det(I-2S_E)-1+2|E|}{4}\quad}
$$

for all rational finite unions. For the sine process $a(E)$ equals the
mean of $\lfloor M(E)/2\rfloor$ by the Fredholm generating function.
The [bounded parity argument](PARETO_MODULO_PALM.md) explains the
two-sided criterion. Below we reduce it to a one-sided bound.

The rank truncation costs $O_H(1/K)$ in normalized mean for the zeta
block. Indeed $\int M(M-1)$ is bounded by $2H$ times the number of
ordered pairs within $2H$ in unfolded distance. Under RH these are
$O_H(V)$ by the nonnegative sinc-squared test in
[Montgomery, Corollary 1, (6)](https://public.websites.umich.edu/~hlm/paircor1.pdf)
at height $2T$, with bandwidth sufficiently small depending on $H$
that the test is bounded below there. Alternatively the microscopic
bounds below give $O_{H,p}(K^{-p})$ for any fixed positive integer $p$,
using $D_K\le M^{p+1}/(2K^p)$ and covering both edge strips with the
same enlarged dyadic estimate.

## A one-sided criterion for GUE

**Paper proposition.** Under RH and simplicity it suffices to prove

$$
\limsup_{T\to\infty} A_T(E)/V\le a(E).
\tag{1}
$$

Only unions of individual cells in finite dyadic grids are required.
For correlation orders through $k$, only unions of at most $k$ cells
at a time are needed, at arbitrarily fine common mesh in every bounded
box. At a fixed grid first take the height limit. No simultaneous limit
in mesh and height is required. Necessity follows from convergence in
law and the displayed edge identity.

### Inputs from the literature

Use [Lagarias and Rodgers, Theorems 2.3 and 2.4](https://arxiv.org/pdf/1905.12123)
for the intensity and the restricted factorial correlation formula under
RH. We will use just translates of a single nonnegative Schwartz test
at each order $j$, with Fourier support in $\sum|\xi_i|<2$. Use the
Fujii bounds as formulated by
[Arias de Reyna and Rodgers, Corollaries 35–36](https://arxiv.org/pdf/2311.13441)
for every fixed count moment.

To match normalizations let $\Phi(t)=t\log|t|/(2\pi)$ and take the
origin uniformly in $[R,2R]$ with $R=\Phi(T)$ among the points
$\Phi(\gamma)$. Replacing this origin by $\Phi(t)$ for uniform
$t\in[T,2T]$ costs $O(1/\log T)$ in total variation, by the derivative
and the displacement of the right endpoint. Locally
$\Phi(\gamma)-\Phi(t)=\ell(\gamma-t)+O_H(1/\log T)$ for bounded
unfolded differences. The probability of crossing any fixed test
boundary is $O_H(1/\log T)$ by integrating that strip over the origin
and using the zero-counting formula. Thus (1) transfers as the same
upper bound on mean parity relative to sine in this normalization.

Take a subsequential limit of the centered point processes. Local
tightness follows from bounded mean counts, and higher moments pass
local factorial moments by uniform integrability. More explicitly,
factorial sums for continuous compact tests are continuous on counting
measures by inclusion-exclusion on the labels, also when points merge.
The limiting intensity is Lebesgue measure, so fixed grid boundaries
are null. Counts and their parities on every grid therefore pass to
the limit. Write $\alpha_j$ for its ordered factorial moment measures
and $\beta_j$ for those of sine. Restricted tests still agree in the
limit. To control Schwartz tails, the $j$th moment of the count in
$[m,m+1]$ is $\ll_j 1+|m|$ uniformly for $R\ge1$, by Corollary 36
up to $2R+|m|+2$ and reflection for negative centers. Hölder bounds
products of $j$ such counts by a polynomial in the cell indices, which
is summable against the Schwartz envelope.

### The sign of each factorial measure difference

Induct on $j$, starting with $\alpha_1=\beta_1$. In a fixed bounded
region let $E$ be a union of $j$ distinct cells of length $\delta$,
let $M$ count points there and write $B$ for the event that $M\ge j$
and some cell holds at least two points. In either process,

$$
\Pr(B)\ll_j \delta^{j+1}.
\tag{2}
$$

For $j=2$, (1) on a single cell $I$ and the known intensity give

$$
\Pr(M_I\ge2)\le {\mathbb E}\lfloor M_I/2\rfloor
 \le a(I)\le\int_0^\delta(\delta-u)(1-S(u)^2)\,du
 \le \pi^2\delta^4/36.
$$

This also excludes coincident points in the limiting process by a
union bound over finer grids. For $j\ge3$, on $B$ select two labels in
the repeated cell and $j-3$ more labels anywhere in $E$. By induction
the expected number of these ordered tuples is computed with
$\beta_{j-1}$. Its density is a Gram determinant of unit vectors,
bounded by the two-point minor $1-S(x-y)^2\ll\delta^2$ for the first
two sites by Gram–Schmidt. The volume is at most
$j\delta^2(j\delta)^{j-3}$. This proves (2).

Write $M_I$ for the number of points in cell $I$.
Off $B$ the exact identity

$$
(-1)^M=\sum_{i=0}^{j-1}(-2)^i {M\choose i}
       +(-2)^j \prod_{I\subset E}M_I
$$

holds, with the product over the $j$ chosen cells. Indeed $M<j$ or
there is one point per cell. On $B$ the error is bounded by
$C_j(1+M)^j$. Using Hölder with exponent $2(j+1)$ for this polynomial,
(2) bounds the expected error by $O(\delta^{j+1/2})$, uniformly in
the cells. Lower terms match by induction. Since mean parity in the
limit is at most sine parity, on $Q=I_1\times\cdots\times I_j$,

$$
(-1)^j(\alpha_j-\beta_j)(Q)\le C\delta^{j+1/2}.
$$

Sum against any nonnegative continuous function of compact support off
the diagonals using grid step approximations. There are $O(\delta^{-j})$
cells and the error tends to zero. Both processes are simple, so the
diagonals are null. Hence the signed difference satisfies

$$
(-1)^j(\alpha_j-\beta_j)\le0
$$

as a measure on all of $\mathbb R^j$. This step uses the joint
observations. The single-interval comparison alone does not give this
measure inequality.

### Removing the remaining sign

Take $g$ with smooth nonnegative nonzero Fourier transform supported
in $\sum|\xi_i|<1/2$ and use $|g|^2$ and its translates. These tests
are admissible and strictly positive near their respective centers.
The nonnegative measure $(-1)^{j+1}(\alpha_j-\beta_j)$ integrates each
to zero by the restricted correlation theorem. It must vanish on every
such neighborhood. This completes the induction.

For a bounded region $W$, the common factorial moments of its count
are bounded by $|W|^j$, since the Gram determinants are at most one.
The exponential series of factorial moments thus converges absolutely,
and the joint count generating functions agree on every finite
partition. This identifies the sine process in every subsequential
limit. The normalization change above preserves local convergence in
law, and the fixed-order microscopic moment bounds transfer the local
correlations as well. This proves sufficiency of (1).

The same proof allows, at order $j\ge2$ on distinct cells, an upper
error $o(\delta^j)$ uniform on a fixed bounded grid region after taking
the limsup in height. On individual cells it is enough to have
$O(\delta^{2+\eta})$ for some $\eta>0$, taking a sufficiently large
Hölder exponent in the base case. The exact upper bound (1) need
never be checked on an interval of macroscopic unfolded length if
the needed small-cell estimates are available.

### A summed version without a separate single-cell hypothesis

One can weaken the upper test further. For each bounded dyadic box,
partition it into cells of mesh $\delta$. Write $\mathcal U_j$ for
the unions of exactly $j$ distinct cells. For each fixed $j\ge2$ require

$$
\lim_{\delta\downarrow0}\limsup_{T\to\infty}
\sum_{E\in\mathcal U_j}
\left(\frac{A_T(E)}V-a(E)\right)_+=0 .
\tag{3}
$$

The outer limit is along dyadic refinements. This allows exceptional
tuples of cells. Necessity follows at each finite grid. For sufficiency
use the same subsequential limit and let $b(E)=\mathbb E\lfloor M(E)/2\rfloor$
in that limit. At fixed mesh the signed edge formula and intensity
identify $b(E)$ as the corresponding subsequential score limit.

For two cells $I,J$ set $O_I=1_{\{M_I\ {\rm odd}\}}$.
The finite identity `two_cell` gives

$$
b(I\cup J)=b(I)+b(J)+\mathbb E[O_I O_J].
$$

For $m$ cells the sum of the left side over unordered pairs is at
least $(m-1)\sum_I b(I)$. Its sine counterpart is bounded uniformly
because $a(I\cup J)\le\mathbb E_{\rm sine}\binom{M(I\cup J)}2
\le2\delta^2$. By (3), $\sum_I b(I)=O(1/m)$, which excludes coincident
points in the limit. Now test the inequality
$\mathbb E[O_I O_J]\le b(I\cup J)$ with a nonnegative continuous
weight on ordered pairs of distinct cells. By (3) the summed right
side is bounded above by the corresponding sine sum up to $o(1)$.
The single-cell terms on the sine side total
$O(m^2\delta^4)=o(1)$. In each simple configuration on the box the
odd-cell representatives recover every site as the mesh tends to zero.
The pair sums are dominated by a constant times the squared total count.
Dominated convergence gives $\alpha_2\le\beta_2$, and the restricted
test argument gives equality.

For $j\ge3$, (2) now follows using the preceding exact order alone.
In the grid summation the additional positive errors are bounded by a
constant times $j!$ times the sum in (3). This tends to zero, giving
the same induction. Thus (3) at orders $2,\ldots,k$ suffices through
order $k$. In particular only the two-cell sum is needed for the full
second factorial correlation. The need for a new arithmetic estimate
persists already at that order.

## An explicit upper bound for actual intervals

Without (1) or (3), there is a quantitative partial estimate in the
required direction. With

$
C=\frac{1}{\sqrt2}\cot\!\left(\frac1{\sqrt2}\right)-\frac12,\qquad
h_*=\frac{1}{2\pi\sqrt{C-1/4}}=0.571704\ldots ,
$

we obtain

$
\limsup_{T\to\infty}\frac{A_T((0,h])}{V}
\le \frac{C}{2}\,h\qquad (0<h\le h_*).
\tag{4}
$

Here $C=0.327499\ldots$ is the Montgomery–Taylor constant, see
[Carneiro, Chandee, Littmann and Milinovich, Corollary 14](https://arxiv.org/pdf/1406.5462).
The extra step is to majorize a whole triangular weight by their
one-point extremizer.

Indeed any subsequential limit in the normalization used above is
stationary, since shifting a uniform origin by a bounded amount changes
its law by $o(1)$ in total variation. In coordinates $(x,u)=(x,y-x)$
its second factorial measure has the form $dx\,\nu(du)$ by translation
invariance in $x$ (apply uniqueness of Lebesgue measure up to scale
to rectangles). This allows even a mass at $u=0$. Its score mean for
$(0,h]$ is at most the mean unordered pair count, namely
$\frac12\int(h-|u|)_+\,d\nu(u)$.

On $[-1/2,1/2]$ set
$g(v)=\cos(\sqrt2 v)/(\sqrt2\sin(1/\sqrt2))$, zero elsewhere, and
$K(u)=\int g(v)e^{2\pi iuv}\,dv$. This is the transform of an even
probability density. Integration gives
$\int v^2g(v)\,dv=C-1/4$. With independent draws $X,Y$ from $g$,

$
1-K(u)^2=\mathbb E(1-\cos(2\pi u(X-Y)))
\le 4\pi^2(C-1/4)u^2 .
$

Consequently $(1-|u|/h)_+\le K(u)^2$ throughout the asserted range.

The restricted two-point formula gives

$
\int K^2\,d\nu\le \int K(u)^2(1-S(u)^2)\,du=C.
$

For the first step approximate $g$ in $L^2$ by real even smooth
functions compactly supported inside $(-1/2,1/2)$. Their transforms
$K_n$ converge pointwise and in $L^2$. Test with
$\phi_n(x)K_n(y-x)^2$, where $\phi_n$ is Schwartz with integral one
and sufficiently narrow Fourier support that $|\xi_1|+|\xi_2|<2$.
The integral in $x$ is one. Pass to the limit by Fatou on the left and
$L^1$ convergence of squares on the right. For the value of the integral
apply Parseval and $\widehat{S^2}(v)=(1-|v|)_+$. The result is

$
\int g(v)\left[g(v)+\int |v-w|g(w)\,dw\right]dv-1 .
$

The bracket is even and has second derivative $g''+2g=0$ in the
interior of the band, hence is constant. At the right endpoint its
one-sided value is $C+1$. This proves (4) along every subsequence,
using the edge formula to recover the original block normalization.
The estimate is linear in $h$ and falls short of the fourth-order
small-window prediction below.

## A range of positivity, and what remains open

Apply [Durkan and Pearce-Crump, preprint, Theorem 2](https://arxiv.org/pdf/2610.28527)
under RH. For each $\varepsilon>0$, at least $c_\varepsilon T\log T$
consecutive gaps in $[T,2T]$ have length times $\log\gamma_i/(2\pi)$
less than $a=1/2+\varepsilon$. Under simplicity these are distinct
left sites, up to deleting at most one at $T$. Replacing
$\log\gamma_i$ by $\log T$ preserves the upper bound. The finite
partner inequality therefore yields, whenever $h>a$,

$$
\liminf_{T\to\infty}\frac{A_T((0,h])}{V}
 \ge\pi c_\varepsilon(h-a)>0 .
$$

This uses the cited preprint as an external input. It gives positivity
for every fixed $h>1/2$. It does not prove (1).

Together with (4) this gives both a positive lower and a finite explicit
upper bound on the normalized score for $1/2<h\le h_*$.

For $0<h<1$ the sine target satisfies

$$
(1-h)J(h)\le a((0,h])\le J(h),\qquad
J(h)=\int_0^h(h-u)(1-S(u)^2)\,du .
$$

Indeed $\binom M2-3\binom M3\le 1_{\{M=2\}}\le\lfloor M/2\rfloor
\le\binom M2$, and the three-point Gram minor is bounded by the
two-point one, giving $3\mathbb E\binom M3\le hJ(h)$. Hence the sine
target is asymptotic to $\pi^2 h^4/36$ as $h\downarrow0$. In contrast
the [randomly translated discrete sine process of Lagarias and Rodgers,
Theorem 4.7](https://arxiv.org/pdf/1905.12123) has zero score on every
single interval of length at most $1/2$, while sharing the restricted
correlation identities. It fails the upper bound on some disconnected
tests. For example take two cells with centers
differing by exactly $1/2$ and common width $\delta<1/2$. Their joint
occupation probability in the discrete model is
$2\delta(1/4-1/\pi^2)$ by the two-site determinant. This equals the
mean score there, whereas the sine score is $O(\delta^2)$.

The outstanding arithmetic step is to bound the normalized joint
score from above on these fine grids, including separated cells.
Simplicity identifies every individual sign change. It supplies no
quantitative control of near alignments between cells.
