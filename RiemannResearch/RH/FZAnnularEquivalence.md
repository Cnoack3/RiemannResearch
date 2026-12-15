# Annular comparison and local weighted mass

For fixed $\alpha>0$ and $0\le c<1$, the following five assertions are
equivalent. All bounds are uniform in $z\in[0,1]$ at sufficiently large
real heights. Constants may depend on $\alpha,c$.

1. There is an $A$ with `LocalMass α c A`.
2. The sum of the **full**, untruncated annular rows is $O(T)$.
3. The sum after capping, with no shifted subtraction, is $O(T)$.
4. The excess is $O(T)$ simultaneously for all nonnegative stack lengths,
   with one constant and one starting height. Equivalently, length zero
   alone suffices.
5. The original `AnnularComparison` holds, with its cofinal choice of $H$.

The equivalence is unconditional. Whether any of the five bounds holds
for a given positive $\alpha$ and tilt in that range remains open here.
For $c>0$ the existing smoothing transfer would then give logarithmic
star discrepancy. No zero simplicity, spacing or statistical law enters.

The range matters. For $c\ge1$ the Lean definition of the cap is at
most one eventually, including $c=1$ where division by zero is defined
to be zero. In this range the empty-stack excess vanishes and the
comparison is automatic. This yields no local mass conclusion.

## The reverse inequality

This proves the proposed outer-disk bound for the exact
definitions in [the original comparison](FZShiftedComparison.md). Write
$L=\log T$, $\delta=\log L/((1-c)L)$, $R=(1+1/(2\alpha))/L$, and put

$$
K=2RL=2+1/\alpha,\quad
F=(\lfloor 2K\rfloor+1)e^{c(K+1)},\quad W=2\alpha K,\quad U=T+2.
$$

For a zero $u=\beta+i\gamma$ write $d=|\beta-1/2|$ and let
$\|x\|_{\mathbb R/\mathbb Z}$ denote distance to the nearest integer.
All sums over zeros include analytic multiplicity. Let $A_j$ denote the
full row and $b_\alpha$ the multiplicity count in $(-1/\alpha-2,0]$. For all sufficiently large $T$,

$$
\sum_j A_j\le F\left[
 b_\alpha+\sum_{0<\gamma\le U}
 e^{c(\log U)d}\,
 \mathbf 1_{\{(\log U)\|\alpha\gamma-z\|_{\mathbb R/\mathbb Z}\le W\}}
 \right].
$$

* The exact two-circle Jensen difference assigns weight $\log 2$ inside
  the closed inner disk, $\log(2R/r)$ at distance $R<r\le2R$ and zero
  elsewhere. The outer boundary has weight zero. A center zero has its
  full multiplicity. Division by $\log 2$ costs at most one per copy.
* A contributing disk has $|L(\beta-1/2)-n|\le K$. The integer interval
  has at most $\lfloor 2K\rfloor+1$ members and $|n|+1\le Ld+K+1$.
  Also $|\alpha\gamma-z-j|\le\alpha K/L<1/2$, giving **one** possible
  lattice index for this copy. These statements restrict grid indices
  only. Coincident zero copies are counted separately.
* The lower grid edge uses a floor. Every disk satisfies
  $d\le\delta+(K+1)/L$, so eventually all disks lie strictly in the
  critical strip and avoid the pole. The node filter gives
  $t_j\le T+1$ and $j\ge-1$ gives $t_j\ge-1/\alpha$.
  For $K/L<1$ this puts every ordinate in $(-1/\alpha-2,U]$.
  In the fixed nonpositive interval there are finitely many zeros.
  The shrinking strip eventually excludes all of these with $d>0$.
  Each remaining copy has tilt one. This also handles a possible real
  zero without using a low-height zero-free computation.
* For positive ordinates $L\le\log U\le2L$ since $T+2\le T^2$ for $T\ge2$.
  The tilt therefore increases and the phase threshold becomes $W$.
  In particular zeros above $T$ are retained.

For an explicit arc cover use $\lceil2W\rceil=\lceil8\alpha+4\rceil$
ordinary arcs of half-width $1/(2\log U)$ with centers
$z+(k+1/2-W)/\log U$, $0\le k<\lceil2W\rceil$. Reduce centers modulo one.
At the right endpoint use the last arc. Each ordinary arc costs at most
$9/4$ times the soft mass. Alternatively each term of the widened sum
costs at most $(1+W)^2$ times the soft weight at $z$. Thus if the mass
constant is $A$, an explicit eventual coefficient of $T$ is

$$
F\left(b_\alpha+2|A|\min\left\{(1+W)^2,\tfrac94\lceil2W\rceil\right\}\right).
$$

[The grid proof](../Analysis/FZAnnularOuter.lean) and
[the endpoint and arc proof](../Analysis/FZAnnularWindow.lean)
give the finite inequalities. [The explicit Lean bound](../Analysis/FZAnnularEquivalence.lean)
takes the smaller of the two costs before passing from $U$ to $T$.

## What the shifted product contributes

Put $P_j=\min(A_j,\exp(\log L/(1-c)))$ and $S_j$ equal to the actual
nonnegative dyadic shifted stack. The squared level is $1+S_j$ for an
admissible stack. Write $X_j(m)=[P_j-1-S_j]_+$. The exact identities are

$$
P_j=X_j(m)+\min(P_j,1+S_j),\qquad
X_j(0)-X_j(m)=\min(X_j(0),S_j).
$$

The first difference costs at most $O(T)$ after summing by the existing
shifted square bound. Conversely $X_j(m)\le P_j\le A_j$ eventually, for
every $m$, even without admissibility, because the row is nonnegative
and the subtracted exponential is positive. At $m=0$ the cost of replacing
the excess by $P_j$ is at most the number of nodes, at most $(\alpha+3)T$.
For any $H>1$ a full stack exists. This proves the stack equivalences
without exchanging an existential quantifier with a supremum.
The direction from the original comparison to local mass uses the
[existing transfer](../Analysis/FZAnnularTransfer.lean), including the
unit-interval cap and slope-one exterior estimates.

By divisor additivity the difference $J_{\zeta M}-J_M$ is exactly
$J_\zeta$. The extra zeros of $M$ cancel even at shared multiple zeros.
The actual moment estimate has separate content. For a common admissible
stack down to a sufficiently large fixed height, any $D\ge1$ and mesh
$z_l=l/N$, $1\le N\le D L$, the second identity and
[the mesh energy estimate](../Analysis/FZMeshEnergy.lean) give

$$
0\le\sum_{l<N}\sum_{j\in J_l}
[X_j(0;z_l)-X_j(m;z_l)]\le C D^2 T
$$

for arbitrary finite $J_l$. In particular the mean saving is $O(T/L)$
when $N\asymp L$ and $D$ is fixed. An upper bound on this saving cannot
supply the missing upper bound on the residual. See
[the equivalence and savings](../Analysis/FZAnnularEquivalence.lean).

## Unconditional estimates

Let $\ell=\log L$. The uniform result proved here is

$$
\sup_{z\in[0,1],\,m\ge0}\sum_j X_j(m)
\le \sup_{z\in[0,1]}\sum_j A_j
\ll_{\alpha,c} T L^c \ell^{1-c}.
$$

This saves a factor $(L/\ell)^{1-c}$ over the global tilted count.
There is also a single nonnegative integrable majorant for all the
stacks, with integral $O_{\alpha,c}(T)$ in phase. These are distinct
quantifiers. The second estimate permits exceptional phases.

### A short-arc bound from one-sided modes

Here use $T$ for the height of the phase window and $W\ge0$ for any
fixed scaled half-width. For context,
[Ford and Zaharescu, p. 2](https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf)
report Fujii's $O(\log\log T/\log T)$ unweighted discrepancy bound.
The Lean proof below only needs a local upper estimate and derives
it directly, without taking that discrepancy theorem as input.

Put $p=2\pi\alpha$, $H=1+4p+2\pi W$, $n=\lfloor L/H\rfloor$,
$a=2H\ell/L$, and write $x=\{\alpha\gamma\}$ and $v=p(\beta-1/2)$.
Use the finite one-sided sum

$$
q=\exp(v-2a+2\pi i(x-z)),\qquad
S_n(q)=\sum_{k=0}^{n-1}q^k,\qquad
S_n(q)+\frac{q^n}{1-q}=\frac1{1-q}\quad(q\ne1).
$$

For $d\le 2\ell/L$, $|v|\le a$. Eventually $0<a\le1/4$,
$na\ge\ell\ge1$, $|q|\le e^{-a}\le 1-a/2$ and
$|q|^n\le e^{-na}\le1/L\le a/2$. Thus

$$
(\Re S_n(q)+1)|1-q|^2\ge 1-\Re q\ge a/2 .
$$

On $L\|x-z\|_{\mathbb R/\mathbb Z}\le W$ the centered complex
exponent of $q$ has norm at most $4a\le1$, so $|1-q|\le8a$.
In the exterior use $pn\le L/4$ and $|S_n(q)|\le n e^{Ld/2}$.
Consequently each copy satisfies

$$
\mathbf1_{\{L\|x-z\|\le W\}}\le
128a\left(1+\Re S_n(q)+
 2n e^{Ld/2}\mathbf1_{\{d>2\ell/L\}}\right).
$$

The zeroth mode contributes $N(T)$. By the checked centered Landau
bound each remaining mode costs $O_\alpha(T)$ after summing over
the zeros, uniformly in $z$ and $k<n$. The slope-one Selberg exterior
estimate with tilt $1/2$ gives
$\sum_{d>2\ell/L}e^{Ld/2}\ll T$. The right side therefore sums to
$O_{\alpha,W}(aTL)=O_{\alpha,W}(T\ell)$. This uses one inequality
for each copy and permits arbitrary clusters. See
[the damped kernel](../Analysis/FZDampedModes.lean) and
[the window estimates](../Analysis/FZPhaseWindow.lean).

### Exponential tilt and phase mean

Split at $Ld=r$ with $r=\log(L/\ell)$. The inner part costs at most
$O(T\ell e^{cr})$. Integration of the slope-one density tail, with
the strict threshold including its lower boundary term in the
layer-cake identity, gives $O_c(TL e^{-(1-c)r})$ outside.
Both factors equal $T L^c\ell^{1-c}$ up to constants. At $U=T+2$
the loss factor grows by at most two eventually.
[The uniform transfer](../Analysis/FZAnnularUniform.lean) retains all
the annular rows.

For the average, the total tilted mass is $O_c(TL)$ by the same tail
bound at threshold zero and the total count. With $x,z\in[0,1]$ a
point in the phase window satisfies $|x-z-k|\le W/L$ for some
$k\in\{-1,0,1\}$. The sum of the three real interval indicators
integrates over the whole line to $6W/L$. Multiply by the tilt and sum.
At $U$ include the additional term $b_\alpha\mathbf1_{[0,1]}$ and
multiply by $F$. This gives the [common majorant](../Analysis/FZAnnularAverage.lean).
In particular, for any $\lambda>0$ a measurable exceptional set of
length $O_{\alpha,c}(1/\lambda)$ suffices to obtain a bound $\lambda T$
elsewhere, for every stack at once.

### Remaining arithmetic question

At a fixed phase let $N_z(s)$ count copies in its widened arc with
$Ld>s$, and let $M_z$ be the total unweighted count there. Exactly,

$$
\sum_{\text{arc}}e^{cLd}= M_z+c\int_0^{L/2}e^{cs}N_z(s)\,ds.
$$

The uniform proof bounds $N_z(s)$ by the smaller of two separate
estimates, $O(T\ell)$ and $O(TL e^{-s})$. A phase-local estimate
$M_z\ll T$ and $N_z(s)\ll T e^{-b s}$ for any fixed $b>c$ would
suffice. This is a sufficient stronger condition. The exact open target
is a uniform linear bound for the displayed moment, equivalently the
annular test. The shifted-square upper bound controls how much is
subtracted and by itself gives no such phase-local tail bound.
