# The actual primorial projection at shift two

This note accompanies [PrimorialProjection.lean](PrimorialProjection.lean).
It continues [TwinPrimorialResidual.md](TwinPrimorialResidual.md). All zero sums
use occurrences, so repeated ordinates are counted with multiplicity.

## What the finite estimate uses

Fix integers $2q\le X$, $q>0$. On $I=(X,2X]\cap\mathbb Z$ let $P$ take the
mean on each residue class modulo $q$, using its actual size. Use the inner
product $X^{-1}\sum_{n\in I}u(n)v(n)$ and set
$r_X=\langle (1-P)b(n),(1-P)b(n+2)\rangle$.
Put $F(a)=q\,1_{(a,q)=1}/\varphi(q)$ and
$S(q)=q^{-1}\sum_{a\bmod q}F(a)F(a+2)$.
The two one-point inputs are

$$
|b(n)-(1-\Lambda(n))|\le e\quad(X<n\le2X+2),
\quad
\left|\sum_{\substack{n\in I\\n\equiv a\bmod q}}\Lambda(n+h)
-\frac Xq F(a+h)\right|\le G\quad(h=0,2).
$$

Take $d=2q(G+q)/X$. If $e,d\ge0$ and $e+d\le1$, the estimate is

$$
|r_X-(W_X-S(q))|
\le 12e+5d+\frac{q S(q)}X+\frac{|\mathcal L_X|}X .
$$

Here $W_X$ counts just prime pairs with weight $\log p\log(p+2)/X$.
The unnormalized proper-power error $\mathcal L_X$ is bounded by
$O(\sqrt X\log X)$ in `TwinPowerTransfer.leakage_bound`.
One can insert that estimate without any additional hypothesis.
The class-size error is at most one. Thus the error in each projected
Mangoldt row is at most $d$. Centering $1-b$ instead of $b$ leaves the
residual product unchanged. Comparing the two raw products costs at most
$7e$ and comparing the two projected products costs at most $5(e+d)$.
Nonnegativity and a complete period bound the last incomplete period.
For $q=2\prod_{p\in A}p$ with $A$ any finite set of odd primes, CRT gives

$$
S(q)=2\prod_{p\in A}\left(1-\frac1{(p-1)^2}\right).
$$

## Analytic inputs on paper

For the original FMZ row of *FMZ Multi-Prime Limits*, §25, take
$H=2X+3$, $u=1-n/H$, $\lambda=\log n+u/H$, $T=H^2$ and
$b(n)=2n^{-1/2}\sum_{0<\gamma\le T}\operatorname{sinc}^2(\gamma/(2H))\cos(\gamma\lambda)$.
The convention is $\operatorname{sinc}(v)=\sin(v)/v$, with value one at zero.
The kernel $K(v)=H(1-|H(v-\lambda)|)_+$ integrates to one and is supported
in $|v-\log n|\le 2/H$. Its cosine transform is exactly the test above.
Under RH, [Guinand–Weil, Lemma 4](https://arxiv.org/pdf/2403.17803#page=5)
in the positive-frequency form used in [FMZShiftTwoLabels.md](FMZShiftTwoLabels.md)
gives, with both poles and the archimedean term combined,

$$
b(n)+\sum_{k\ge1}\frac{K(\log k)\Lambda(k)}{\sqrt{nk}}
=\frac1{\sqrt n}\int K(v)
\left(e^{v/2}-\frac{e^{-5v/2}}{1-e^{-2v}}\right)\,dv
-\frac2{\sqrt n}\sum_{\gamma>T}\operatorname{sinc}^2(\gamma/(2H))\cos(\gamma\lambda).
$$

The test is entire with quadratic decay on fixed horizontal strips.
The first integral is $1+O(H^{-1}+n^{-3})$ by its support.
Using $N(t)\ll t\log t$ on successive dyadic intervals, the absolute
tail is at most a constant times $H^2\log T/(T\sqrt n)$.
The arithmetic sum is exactly $\Lambda(n)$ plus a nonnegative term
at $n+1$ of size at most $\log(n+1)/n$. This gives
$e\ll X^{-1/2}\log X$ uniformly. The formal arithmetic localization
does not establish the explicit formula or its zero tail for this test.
The smooth localized detector in the Lean module uses a different test.

For reduced classes apply [Ernvall-Hytönen and Palojärvi, Theorem 3](https://arxiv.org/pdf/2003.01925#page=3)
at both endpoints of the translated interval and use the nonunit estimate
below. Under Dirichlet GRH one can take
$G\ll\sqrt X\log^2 X$ uniformly for $3\le q\le X^{1/4}$.
The finite bound therefore has error $O(q X^{-1/2}\log^2 X)$.

A Lean proof from the zero-line hypothesis is now available in
[GRHProgressions](../NumberTheory/GRHProgressions/Progression.lean).
It adapts the [Open Conjecture Platform proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/43)
of the uniform reduced-class estimate. The hypothesis quantifies over all
Dirichlet characters of all positive moduli. The kernel averages cutoffs
over an interval of length $\sqrt N$. Its Mellin transform at the principal
pole is $N+\sqrt N/2$. The proof estimates the residues of the remaining
zeros with multiplicity before removing this averaging.

[PrimorialProjectionGRH](PrimorialProjectionGRH.lean) subtracts the class sums
at $2X+h$ and $X+h$ for the translated residue $a+h$. For a nonunit residue,
choose a prime dividing both that residue and $q$. Every nonzero Mangoldt
weight in the translated class is at a power of this prime. Two distinct
powers have ratio at least two, which is impossible in $(X+h,2X+h]$.
Thus for $X\ge2$ the same budget works for every $0\le h\le X$,

$$
G=4C\sqrt X\log^2(6qX)+\log(3X).
$$

## Formal scope

The namespace `RiemannResearch.Analysis.PrimorialProjection` contains
`projected_split`, `exact_error`, `wheel_period`, `wheel_limit`,
`analytic_approximation` and `sign_iff`. The first-order inputs of
`analytic_approximation` are `RowError` and two instances of `AP`.
The bound on proper powers comes from the existing
[TwinPowerTransfer](TwinPowerTransfer.lean) module.
For the sinc-squared detector, `FMZShiftTwo.tent_sum_exact` and
`FMZShiftTwo.tent_sum_bound` evaluate the arithmetic side, while
`sinc_row_error` still takes the spectral comparison as a hypothesis.
For a different detector, `band_error` and `band_residual` use
[LocalizedTwins](LocalizedTwins.lean) on a smooth band at height $X^2$.
The former proves a uniform $C/X$ row error, with no input on primes in
progressions. The latter takes the progression estimates as hypotheses. The new theorem
`band_residual_of_GRH` supplies both from Dirichlet GRH.

[PrimorialProjectionRate](PrimorialProjectionRate.lean) proves the uniform
asymptotic estimate under the row hypothesis and Dirichlet GRH. Write
$E_k(X)=(\log X)^k/\sqrt X$. For $q^4\le X$,
$(q E_k(X))^2\le E_{2k}(X)\to0$. This supplies the smallness condition
simultaneously for all such $q$. For $k\ge2$, if $A$ bounds each row in
units of $E_k$, $C$ is the progression constant above, and $D$ bounds
proper-power leakage in units of $\sqrt X\log X$, the proof takes
$K=12A+5(72C+8)+1+D$. Then
$|r_X-(W_X-S(q))|\le KqE_k(X)$ eventually. The smooth band has $k=2$
under Dirichlet GRH alone. The sinc-squared version has $k=3$ under
Dirichlet GRH and the pointwise FMZ hypothesis of the original statement.

The refined rate and comparison model below are paper arguments.

## A sharper projection error on paper

There is a way to remove the power of $q$ from the last estimate.
Keep the same empirical projection and put $L_h(n)=\Lambda(n+h)$,
$F_h(n)=F(n+h)$ and $D_h=PL_h-F_h$. The exact expansion is

$$
\langle PL_0,PL_2\rangle =
 \langle L_0,F_2\rangle +\langle F_0,L_2\rangle
 -\langle F_0,F_2\rangle +\langle D_0,D_2\rangle .
$$

Both $F_h$ are class functions. The finite class bound gives
$|\langle D_0,D_2\rangle|\ll q^2 X^{-1}\log^4 X$.
For $q=2m$ squarefree put $A=q/\varphi(q)$. Apart from the even powers
of two, with total cost $O(A\log X/X)$, inclusion-exclusion gives

$$
\langle L_0,F_2\rangle =
\frac A X\sum_{d\mid m}\mu(d)
\sum_{\substack{X<n\le2X\\ n\equiv-2\bmod d}}\Lambda(n)
+O(A\log X/X).
$$

For the other term use the translated interval and $+2$.
Every odd divisor gives a reduced class. The main term in either case is
$A\prod_{p\mid m}(1-1/(p-1))=S(q)$ and the error is
$O(A\,2^{\omega(m)}X^{-1/2}\log^2 X)$, using RH for $d=1$.
The incomplete-period error for $F_0F_2$ is $O(q/X)$.
The raw and projected perturbations of size $e$ cost $O(e)$ by
the same product estimate as above, using the bounded first moments of
$L_h$ and $PL_h$. Since $A\,2^{\omega(m)}\le 4^{\omega(q)}\ll_\epsilon q^\epsilon$
(absorb each sufficiently large prime separately), for $q\le X^{1/4}$ we get

$$
r_X=W_X-S(q)+O_\epsilon(X^{-1/2+\epsilon}).
$$

## Character Parseval extension

[Translated Parseval and the shift-two threshold](PrimorialParseval.md)
replaces the worst-class quadratic bound above by a finite GRH estimate
of order $q\log^4(6qX)/X$. The sharper power rate thus extends to
$q\le\sqrt X$. The continuation treats larger primorial schedules,
a smooth positive comparison, and the precision needed for a single pair.

## What is missing from the strict inequality

The [Alpöge and Sernau arguments](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/index.html)
supply single-prime information. A one-point consequence at GRH precision
cannot alone force the sign, even if one keeps the support on prime powers.
Here is a comparison for the progression bounds.

Twin edges with start $p>3$ are disjoint, since one of any three odd
integers at spacing two is divisible by three. Independently on each
edge toss a fair coin. Give one endpoint twice its Mangoldt weight and
the other endpoint zero. Leave every other value, including all higher
prime powers, unchanged. For each $N,q,a$, the change in the sum up to
$N$ in the class $a\bmod q$ is a sum of at most $N$ independent random
signs times numbers of absolute value at most $\log N$. This includes
an edge crossing the endpoint. The exponential moment bound
$\cosh u\le \exp(u^2/2)$ gives probability at most $2N^{-8}$ of
absolute error above $4\sqrt N\log^{3/2} N$. There are at most $N^2$
classes with $q\le N$. Summing these probabilities over $N\ge2$ proves
that a single choice obeys the displayed error simultaneously for all
large $N$ and every such class. Yet every sufficiently large prime-pair
product is zero. This comparison changes the weights. It gives no
counterexample to a theorem about the actual zeta zeros or exact $\Lambda$.

The [Dedekind-zeta argument, Theorem 3.1](https://4unitmaths.com/erh-openai.pdf#page=19)
tests an excess for a common set over an interval of fixed positive
logarithmic length in the dilation. At dilation one the union of intervals
$((p+3/2)/X,(p+5/2)/X)$ selects precisely $p+2$ among integers.
Even to retain an individual center requires $|s-1|<1/(2(p+2))$.
That range shrinks as $X$ grows. No persistent excess follows from a
deficit of pairs at just one dilation by this substitution.

Finally $S(q)\to 2C_2$. Along the block, both logarithms are uniformly
$\log X+O(1)$. A strict limsup therefore requires a fixed $c>0$ and
arbitrarily large $X$ with at least $cX/\log^2 X$ genuine twin starts.
The one-point estimates above leave precisely this lower bound unresolved.
