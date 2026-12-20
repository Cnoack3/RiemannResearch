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

The equivalence is unconditional. For Lebesgue-almost every positive
$\alpha$ all five assertions hold simultaneously for every $0\le c<1$.
The positive-tilt transfer gives logarithmic star discrepancy on the
same full-measure set. No zero simplicity, spacing or statistical law
enters. Under RH the bounds below hold at every prescribed positive
frequency. Removing the exceptional set unconditionally is still open in Lean.

The range matters. For $c\ge1$ the Lean definition of the cap is at
most one eventually, including $c=1$ where division by zero is defined
to be zero. In this range the empty-stack excess vanishes and the
comparison is automatic. This yields no local mass conclusion.

## Every prescribed frequency under RH

Fix $\alpha>0$. Assume only Mathlib's `RiemannHypothesis`.
The [fixed-frequency proof](../Analysis/FZAnnularRH.lean) keeps every
zero occurrence. It uses no pointwise shifted comparison, pair law,
simplicity or metric exceptional set.

Write $L=\log T$, $P_n(x)=\sum_{j=0}^{n-1}e^{2\pi i jx}$, and
$S_k(z)=\sum_{0<\gamma\le T}e^{2\pi i k(\alpha\gamma-z)}$.
For each occurrence RH gives `heightTilt` equal to zero. The actual
Landau modes in `centeredRow` therefore coincide with these modes
after removing the diagonal. In `fejer_center_identity_of_RH` the
complete signed identity is

$$
\sum_{0<\gamma\le T}|P_n(\alpha\gamma-z)|^2-nN(T)
=\sum_{j,k<n}\Re\big(S_{j-k}(z)-\mathbf1_{j=k}N(T)\big).
$$

For $2\pi\alpha n\le L/4$, [centered_decay](../Analysis/FZKernelSum.lean)
bounds the norm of a centered mode of index $r$ by
$C_\alpha T e^{-\pi\alpha |r|/2}$. For each $j$, the indices $j-k$
are distinct. The sum of this geometric envelope over all integers
is finite, giving the bound $D_\alpha nT$ for the absolute value of
the displayed difference, uniformly in $z$. This is
`fejer_center_bound_of_RH`. Near and exact prime-power resonances
are included in the [Landau estimate](../Analysis/FZLandauDecay.lean).

Take the auxiliary parameter $2\pi\alpha$ in
[smoothing_band](../Analysis/FZActualSmoothing.lean). For all large
$T$ this supplies $n\ge1$ with $L\le H_\alpha n$, $6n\le L$ and
$2\pi\alpha(3n)\le L/4$. On $L\|\alpha\gamma-z\|\le1/2$ each
summand in $P_n$ has real part at least $1/2$. Hence the count in
the closed cell satisfies

$$
\#\{\gamma:0<\gamma\le T,\ L\|\alpha\gamma-z\|\le1/2\}
\le \frac4n(N(T)+D_\alpha T)\le 8H_\alpha T
$$

eventually, since $N(T)\le TL$ and $D_\alpha\le L$. A translated-cell
majorant costs a further factor four. Under RH the tilt in `softWeight`
is exactly one for every real $c$. Thus `uniform_soft_mass_of_RH` gives
one threshold and one constant for all $c,z\in\mathbb R$ simultaneously.

Applying the upper bound below at $U=T+2$ gives the full annular
sum $O_{\alpha,c}(T)$, retaining the nonpositive endpoint correction.
Every clipped excess is between zero and its full row eventually.
This proves `annular_bounds_of_RH` at every stack depth and hence
`annularComparison_of_RH`. The annular constants and thresholds can
depend on $\alpha,c$. The conclusion holds for $c\ge0$ with the
cap convention above. The meaningful subcritical interval includes
$c=0$. No uniformity as $\alpha\downarrow0$ is asserted.

At $c=1/2$, `logarithmic_discrepancy_of_RH` and `ac_reading_of_RH`
apply the smoothing transfer. The discrepancy order is classical under RH
(Hlawka, as reported by [Ford, Soundararajan and Zaharescu, p. 3](https://www.ford126.web.illinois.edu/wwwpapers/fsz.pdf#page=3)).
The Lean proof derives it here from the local estimate. The test limit retains the specified Fourier
profile, absolute continuity and endpoint conditions. The argument
gives no minimum spacing, simplicity or pair correlation theorem.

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

## A uniform linear bound for almost every frequency

Write $U_n=e^{8n}$ and, at an arbitrary height $U$, let

$$
S_{U,c}(k,\alpha)=\sum_{0<\gamma\le U}
  e^{c\log U\,|\beta-1/2|} e^{2\pi i k\alpha\gamma}.
$$

Every term runs over an occurrence of a zero. Coincident ordinates are
retained. For $k\ne0$ the Cauchy kernel $4/(4+x^2)$ decreases when its
argument is multiplied by $2\pi k$. Consequently the existing row bound
for actual ordinates applies to the frequencies $2\pi k\gamma$. The
[weighted Gram estimate](../Analysis/FZWeightedSignal.lean) gives

$$
\int_{\mathbb R} e^{-2|\alpha|}|S_{U,c}(k,\alpha)|^2\,d\alpha
\ll U^{1+c}(\log U)^2.
$$

Indeed the squared tilt is at most $U^c$ and the number of occurrences
is $O(U\log U)$. The remaining logarithm comes from the row bound.
At $U_n$ sum the normalized energies, divided by $U_n^2$, over
$0\le j,k<n$ with $j\ne k$, using the mode $j-k$. The integral of this
sum is $O(n^4 e^{-8(1-c)n})$. For each $0\le c<1$, Tonelli gives
[summability](../Analysis/FZMetricBand.lean) for almost every $\alpha$.
Since $e^{-2|\alpha|}>0$, eventually every one of these nonconstant
modes has absolute value at most $U_n$.

Here is how the pointwise bound in $\alpha$ supplies uniformity in $z$.
For $3n\le L$ and circular distance at most $1/(2L)$ from $z$, each
summand of $P_n(x-z)=\sum_{j<n} e^{2\pi i j(x-z)}$ has real part at
least $1/2$. On the cell $|P_n|^2\ge n^2/4$. In the
[weighted square](../Analysis/FZFejerWindow.lean) there are $n$ diagonal
terms, each $O_c(U_n\log U_n)$ by the slope-one tilt estimate.
The other $n(n-1)$ terms cost at most $U_n$ each. Thus the cell mass is
$O_c(U_n)$ for every center simultaneously.

Given a sufficiently large real $T$, take $L=\log T$ and
$n=\lceil L/8\rceil$. Then $3n\le L$ and $T\le U_n\le e^8T$.
Enlarge only the height cutoff and tilt. Keep the cell width $1/L$.
All summands are nonnegative, and the inclusion of cutoffs preserves
the multiplicity of every zero through the upper boundary $T$.
The existing soft-window lemma costs a factor of four. Finally intersect
the full-measure sets for rational tilts below one and use monotonicity
in $c$ at $T>1$.

[The resulting statements](../Analysis/FZMetricAnnular.lean) hold off
one Lebesgue-null set of frequencies. They give local mass, the full
row bound and the clipped estimate for all stack depths, together with
logarithmic star discrepancy. The threshold in $T$ can depend on both
$\alpha$ and $c$. The earlier equivalence accounts for the lower and
upper height corrections in the annular sums. For a prescribed $\alpha$,
eventual control of the indicated modes is sufficient. The integral
estimate alone does not certify a particular frequency.

There is also an exponential tail estimate inside each arc. By
`phaseTiltTail_ae`, for $0\le b<1$, all sufficiently large $T$,
all $z\in[0,1]$, $W\ge0$, $s\in\mathbb R$ and all $c\le b$,

$$
\sum_{\substack{L\|x_\rho-z\|_{\mathbb R/\mathbb Z}\le W\\
                 L|\beta-1/2|\ge s}} e^{cL|\beta-1/2|}
\le H_{\alpha,b} T (1+W)^2 e^{-(b-c)s}.
$$

The proof compares each surviving tilt to the one at $b$, then uses
the soft-window bound at $b$. In particular $c=0$ gives an occurrence
count with any fixed exponential rate below one.

## Remaining arithmetic question without RH

At a fixed phase let $N_z(s)$ count copies in its widened arc with
$Ld>s$, and let $M_z$ be the total unweighted count there. Exactly,

$$
\sum_{\text{arc}}e^{cLd}= M_z+c\int_0^{L/2}e^{cs}N_z(s)\,ds.
$$

The uniform proof bounds $N_z(s)$ by the smaller of two separate
estimates, $O(T\ell)$ and $O(TL e^{-s})$. A phase-local estimate
$M_z\ll T$ and $N_z(s)\ll T e^{-b s}$ for any fixed $b>c$ would
suffice. This is a sufficient stronger condition. The open target for every
prescribed frequency is a uniform linear bound for the displayed moment, equivalently the
annular test. The shifted-square upper bound controls how much is
subtracted and by itself gives no such phase-local tail bound.

The [phase-local argument](FZPhaseSelberg.md) develops the arithmetic
estimate separately using a flat taper and interpolation. It also
derives the localization from adaptive Jensen centers. This is a paper
argument. The [formal transfer](../Analysis/FZPhaseSelberg.lean)
proves the equivalence for the full families of exponents below one.
The unconditional analytic phase-local input remains to be proved in Lean.
