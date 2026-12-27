# Adjacent spectral blocks and the one-pair crossing

[Lean proofs](PrimorialAdjacent.lean) in
`RiemannResearch.Analysis.PrimorialProjection.Adjacent`.

**What remains open.** Prove that the raw spectral jump $J_3(X)$ is
unbounded above on the screened indices. This would give infinitely
many twin primes. Equivalently, prove that for some fixed $c>1$,
$J_1(X)>c\log X$ at arbitrarily large screened indices. Every fixed
$c<1$ already gives
infinitely many crossings with both candidates composite. The results
below do not decide the test at $c=1$.

## Two observables

Write $I_X=(X,2X]\cap\mathbb N$, $f(n)=\Lambda(n)$ and
$g(n)=\Lambda(n+2)$. Let $P_{X,q}$ take means on the **actual**
residue classes of $I_X$ modulo $q$, with empty mean zero. Let $r_X(q)$
be the mean product of the two residuals after this projection, for the
two rows $b_X(n),b_X(n+2)$ of the repository's band. Each row has
uniform error $O(1/X)$ relative to $1-\Lambda$ at its argument. The
band and empirical means are recomputed for every block.

The corrected observable of [PrimorialParseval](PrimorialParseval.md) is

$$
C_X(q)=r_X(q)+\frac{1}{X}\sum_{n\in I_X}P_{X,q}f(n)P_{X,q}g(n)
       -\frac{\operatorname{leakage}(X)}{X}.
$$

Leakage is the exact contribution to the raw Mangoldt product from
starts that are not twins. By `twins_iff_band` the corrected
one-pair test is $C_X(V(X))>\log^2 X/(2X)$ cofinally, for an arbitrary
positive schedule $V$.

Define a second observable directly from the uncorrected band residuals,

$$
J_q(X)=(X+1)r_{X+1}(q)-Xr_X(q).
$$

Hold $q$ fixed across the two terms of each difference, even if $q=Q(X)$
changes with $X$. No projected Mangoldt product or leakage calculation
is needed to evaluate $J_q$.

## The boundary identity

Put $a=P_{X+1,q} f$, $b=P_{X,q} g$ and
$T(n)=(f(n)-a(n))(g(n)-b(n))$. On $I_X$ the second factor has
sum zero on every class, so changing the first mean to $a$ costs
nothing. On $I_{X+1}$ the first factor has sum zero on every class,
so one can use $b$ for the second mean. This uses only orthogonality
to class-constant functions. It works across incomplete periods.

Define $D_Y(q)$ as $Yr_Y(q)$ minus the sum over $I_Y$ of
$fg-(P_{Y,q} f)(P_{Y,q} g)$. Applying the interval difference from
[MellinAdjacent](MellinAdjacent.lean) to this single function $T$ gives

$$
J_q(X)=T(2X+1)+T(2X+2)-T(X+1)+D_{X+1}(q)-D_X(q).
$$

This is `jump_exact`. For $Y\ge16$, `bounded_deviation` gives
$|D_Y(q)|\le K$ uniformly in all $q\ge1$. Indeed each Mangoldt row
has total mass at most $24Y$ by Chebyshev. With uniform row error $A/Y$,
the earlier `corrected_error` bound gives $K=2A(48+A)$ after multiplying
by $Y$. No sign or independence of the two band errors is used.

## A moving modulus

Assume $X\equiv2\bmod 3$. The even incoming start is divisible by two,
and the departing start is divisible by three. Each has Mangoldt
weight at most three. If both means are bounded above by $d$, expanding
the three products proves `jump_bound`,

$$
|J_q(X)-\Lambda(2X+1)\Lambda(2X+3)|
 \le 3\{2d(\log X+4)+d^2\}+6(\log X+4)+2K .
$$

Eventually $1000d\le\log X$ suffices to make this at most
$\log^2 X/8$. A proper prime power $n$ has weight at most
$\tfrac12\log n$. Consequently, for these indices and all sufficiently
large $X$, `eventual_test` gives the pointwise equivalence

$$
J_q(X)>\tfrac34\log^2 X
\quad\Longleftrightarrow\quad 2X+1,\ 2X+3\text{ are both prime}.
$$

Every twin start larger than three is of this form. Using
`MellinTwinResidual.adjacent_iff` and `twins_iff_band`,
`corrected_iff_jump` equates cofinality of this test with cofinality
of the corrected one-pair test for any $V$. The two tests need not
cross at the same index.

* `fixed_admissible` works unconditionally for each fixed $q$, using
  $d=48q$ once $2q\le X$.
* `admissible_of_GRH` uses `both_AP_of_GRH`. For some absolute $A>0$
  and $2q\le X$, one can take the larger of the following bounds for
  $Y=X,X+1$, including translated nonunit classes,

$$
d_Y=2q/\varphi(q)+\frac{2q}{Y}
\left(4A\sqrt Y\log^2(6qY)+\log(3Y)\right).
$$

**Schedule consequence on paper.** Under Dirichlet GRH,
$q=o(\sqrt X/\log X)$ suffices for this adjacent test. Indeed the
second term is $o(\log X)$. The product formula gives
$q/\varphi(q)\le\zeta(2)\sum_{m\mid q}1/m
\le\zeta(2)(1+\log\tau(q))$. For any $\epsilon>0$,
$\tau(q)\le C_\epsilon q^\epsilon$ since $k+1\le 2^k\le p^{k\epsilon}$
for all sufficiently large primes and $\sup_k(k+1)/p^{k\epsilon}$
is finite at each smaller prime. This proves the required little-oh
uniformly for $q\le X$. The same conclusion holds for primorials with
$\vartheta(y)-\tfrac12\log X+\log\log X\to-\infty$.
This is a sufficient schedule for the adjacent estimate, separate from
the wider range for vanishing mean-square approximation in
[PrimorialParseval](PrimorialParseval.md). A vanishing normalized
error alone can dwarf a single pair of weight $\asymp\log^2 X/X$.

## Sharp logarithmic coefficient for screened misses

Take $q=1$. The screen asks for $X\equiv2\bmod 3$ and excludes
integer powers $a^k$ with $k\ge2$ at $2X+1,2X+3$. This is an
integer condition and every twin start above three passes. Define

$$
A_X=\frac{\psi(2X+2)-\psi(X+1)}{X+1},\qquad
L_X=\log(X+3)\frac{1}{X+1}\sum_{n\in I_{X+1}}(1-b_{X+1}(n)).
$$

By `base_limit` and `level_offset`, $A_X\to1$ and
$L_X=A_X\log X+O(1)$. The first limit uses the prime number theorem.
The second bound uses the row estimate and $0\le A_X\le48$.

On a screened miss the odd incoming product has at least one zero
Mangoldt factor, so its centered value is at most $48^2$. The centered
even product is bounded in absolute value by $48^2$. The subtracted
departing product contributes at most $A_X\log(X+3)+144$, by
$3\mid X+1$. Thus `miss_ceiling` gives an absolute upper bound on
$J_1(X)-L_X$ for all screened misses with $X\ge16$. At true hits the
quadratic lower bound above makes the excess tend to infinity.

The leading coefficient is attained on misses. Take

$$
M=30\cdot29^2\cdot31^2=24\,246\,030,\qquad
p=Mj+17,\qquad X=p-3,\qquad j\ge1 .
$$

By Dirichlet's theorem there are arbitrarily large such primes $p$.
Now $2X+1=2Mj+29$ and $2X+3=2Mj+31$ are composite, with the
indicated prime factors to exponent exactly one. Both pass the
screen and have weight zero. Also $3,5\mid X+1$ so its weight is
zero, whereas $\Lambda(X+3)=\log p$. The negative departing term
contributes $A_X\log p+O(1)$ and both incoming terms are bounded.
Thus `boundary_frequent` and `boundary_error` give arbitrarily large
such misses with $|J_1(X)-L_X|$ uniformly bounded. Along this family
$J_1(X)/\log X\to1$.

In particular `false_crossings` holds for every fixed $c<1$.
For every fixed $c>1$, `miss_upper` excludes all sufficiently large
screened misses and `corrected_iff_log` proves

$$
\begin{aligned}
& C_X(V(X))>\log^2 X/(2X)\ \text{cofinally}\\
&\quad\Longleftrightarrow\quad
J_1(X)>c\log X\ \text{cofinally on the screen}\\
&\quad\Longleftrightarrow\quad\text{infinitely many twin primes}.
\end{aligned}
$$

Two further equivalent tests are unbounded positive excess
$J_1(X)-L_X$ (`twins_iff_excess`) and unbounded
$|J_1(X)|/\log X$ (`twins_iff_unsigned`) along screened indices.
For the latter, on misses the diagonal vanishes and `jump_bound`
bounds the absolute jump by $O(\log X)$.

## Modulus three absorbs the departing prime

There is a shorter target than the corrected excess. Keep the integer
screen above and use the raw jump at modulus three.

Put $Y=X+1$. Since $3\mid Y$, the left mean at the lost start is
a nonunit mean. The estimate
[nonunit_shift_bound](PrimorialProjectionGRH.lean) is unconditional.
The class has at least $Y/6$ elements once $X\ge6$, so

$
0\le P_{Y,3}f(Y)g(Y)\le \frac{6\log^2(2Y)}{Y}\le 48.
$

Here $Y+2\le 2Y$, and $\log^2 z\le4z$ for $z\ge1$ follows by
applying $\log u\le u-1$ to $u=\sqrt z$. This is `departing_nonunit`.
All means are bounded by $144$ and $f(Y)\le3$. Thus $-T(Y)\le
3\cdot144+48=480$. On a screened miss the odd incoming term is at
most $144^2$ and the absolute even term is at most $144^2$.
By `three_miss_ceiling`,

$
J_3(X)\le 2\cdot144^2+480+2K
$

on every screened miss with $X\ge16$. At true hits the raw jump
eventually exceeds $\tfrac34\log^2 X$. Hence `corrected_iff_three`
and `twins_iff_three` identify the corrected cofinal one-pair crossing,
for every positive modulus schedule, with

$
\forall H\in\mathbb R,\quad
\exists\text{ arbitrarily large screened } X\text{ with }J_3(X)>H .
$

Under RH, `reversible_iff_three` also equates this statement to
divergence of the cumulative reversible mass. The outstanding step is
unbounded positive growth of this specific signed jump. No prescribed
rate or logarithmic correction is needed.

## What the other criteria supply

Under RH, `reversible_iff_excess` identifies unbounded positive excess
with divergence of the cumulative reversible mass from
[PrimeShiftTupleSeries](PrimeShiftTupleSeries.lean). Its summable
recovery error is consistent with finite total mass if only finitely
many twins exist. The Mellin identity above evaluates jumps, and
Dirichlet GRH controls the two projection means. Character Parseval
bounds a sum of squares. None of these estimates supplies lower growth
of the signed observable above the attained coefficient one. In
particular the constructed crossings cannot certify TP-06. No
Hardy–Littlewood or GUE hypothesis is used.
