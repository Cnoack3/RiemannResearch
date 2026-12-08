# Row correlations in the cubic Möbius trial

The question is whether the physical interior energy
$A_N=\sum_{N<j<N^3}(1-v_N(j))^2/[j(j+1)]$ tends to zero along one
unbounded sequence. This remains open. The results below apply to the
original weights, including the terminal atom at $N^2$. They use the
[unconditional prime number theorem](UNCONDITIONAL_PRIME_NUMBER_THEOREM.md) in its
reciprocal Möbius form and do not assume RH, GUE or PCC.

## What the prime number theorem removes

Write $e_y=\mathbf 1-h_y$ for the canonical physical Möbius residual.
Let $a_{N,y}$ be the mass assigned to the cutoff $y$ in the cubic trial
and $x_y=a_{N,y}e_y$. The squared error is the sum of all *ordered* real
inner products $\langle x_y,x_z\rangle$. More precisely, for every $N\ge1$
and every integer width $h\ge0$,
$$
 A_N+F_N=
 \sum_{|y-z|\le h}\langle x_y,x_z\rangle+
 \sum_{|y-z|>h}\langle x_y,x_z\rangle,
 \qquad 0\le F_N\le16/N.
$$
All cutoff sums range over $N\le y,z\le N^2$. The far physical energy
$F_N$ is the original contribution from sites $j\ge N^3$.

The single-row theorem [canonicalMobiusHilbert_error_sublinear](RH/CanonicalMobiusErrorEnergy.lean)
gives $\|e_y\|^2/y\to0$. The actual cutoff distribution satisfies
$a_{N,y}y\le2$ and $\sum_y a_{N,y}=1$. Thus its diagonal energy satisfies
$$
 D_N=\sum_y a_{N,y}^2\|e_y\|^2
 \le 2\sup_{y\ge N}\frac{\|e_y\|^2}{y}\longrightarrow0.
$$
A symmetric finite relation of maximum degree $d$ has absolute Gram sum
at most $dD_N$, by Cauchy–Schwarz and $2ab\le a^2+b^2$. In particular,
there are at most $2h+1$ neighbors of each cutoff in the band above.

Take $h_N$ to be the largest $h\le N$ with
$(2h+1)D_N\le1/(h+1)$, taking zero if none qualifies. For every fixed
$h$ this inequality eventually holds, so $h_N\to\infty$. The absolute
sum over $|y-z|\le h_N$ tends to zero along the full sequence.
If $S_N$ is the signed sum over $|y-z|>h_N$, then $A_N-S_N\to0$.
The [Lean equivalence](RH/BurnolCubicRowCorrelations.lean) gives the exact
remaining arithmetic obligation
$$
 \forall k\in\mathbb N\quad\exists N\ge k\quad S_N\le\frac1{k+1}.
$$
Given these witnesses, the recursion requests the next one at
$m=\max(k+1,N_k+1)$. This yields $N_{k+1}>N_k$ and the bound at step
$k+1$. Existence of the arithmetic witnesses for the widely separated pairs
remains open. [Strict schedule theorem](RH/BurnolCubicRowCorrelations.lean).

The width $h_N$ measures a difference of cutoff indices. No uniform bound
at separations proportional to $N$ is asserted.

## Which large cutoffs can be discarded

For $N\le R\le N^2$, the first moment of the cutoffs at or above $R$ is
$$
 \sum_{y\ge R} a_{N,y}y
 =\frac{2N(N+1)}{R+1}-\frac{N(N+1)}{N^2+1}.
$$
If $N^4\le R^3$ and $\|e_y\|\le\varepsilon\sqrt y$ on these rows,
then the norm of their whole weighted sum is at most $4\varepsilon$.
Indeed, multiply that norm by $\sqrt R$ and use the first moment.
The single-row PNT estimate now makes the upper vector tend to zero along
every schedule $N\to\infty$ satisfying these cutoff inequalities eventually.

Applying the same first-moment estimate from $R=N$ gives an unconditional
bound $A_N/N\to0$ for the original entire interior. The signed sum also
satisfies $S_N/N\to0$, since $A_N-S_N\to0$. The factor $N$ is
essential to what this argument proves. Indeed, a row envelope
$\|e_y\|^2\le a^2 y$ on $[N,N^2]$ yields $A_N\le4a^2N$, and PNT lets $a$
tend to zero. This leaves open decay of $A_N$ itself.

For example, take $N=m^3,\ R=m^4$. Only rows $m^3\le y<m^4$ must still
be controlled to settle convergence on this schedule. Every row norm here
uses all physical sites. The [norm equivalence](RH/BurnolCubicRowTruncation.lean)
does not replace a small vector error by an additive small *squared-energy*
error when the retained vectors may be unbounded. The cube schedule is not
known to make the retained vector small.

## Removing large cutoffs from the signed pair sum

Let $R$ be the least integer at least $N$ with $R^3\ge N^5$. Retain the
ordered separated pairs with both cutoffs in $[N,R)$. Write $S_N^{<R}$
for their signed sum at the original width $h_N$. Then
$
 A_N-S_N^{<R}\longrightarrow 0 .
$
Indeed, if $\|e_y\|\le a\sqrt y$ for all $y\ge N$, the sum of weighted row
norms is at most $2a\sqrt N$ on all rows and at most $4a/\sqrt N$ on the
upper rows. The mixed and upper blocks together change the signed sum by
at most $16a^2$, uniformly in the separation width. The single-row prime
number theorem allows arbitrarily small fixed $a$ for all sufficiently large $N$.

**Open.** For every $k$, find $N\ge k$ with $S_N^{<R}\le1/(k+1)$.
The resulting criterion is equivalent to the original cubic subsequence
condition. A fixed upper bound on the retained sum at arbitrarily large cutoffs
would already imply RH. [Pair partition, tail bound and cofinal criterion](RH/BurnolCubicSeparatedTruncation.lean).

## A quantitative obstruction from a single actual zero

The [localized Mellin bound](RH/BurnolCubicMellinObstruction.lean) uses the
entire fitted head. For any zeta zero $s\ne1$ with $\sigma=\Re s>1/2$
and every $N\ge1$,
$$
 A_N\ \ge\ \frac{2\sigma-1}{|s|^2}(N+1)^{2\sigma-1}-\frac{16}{N}.
$$
Indeed, the physical residual is zero through site $N$, and its Mellin
value at $s$ is $1/s$. Apply the repository's [tail Mellin
inequality](RH/LocalizedMellinObstruction.lean) starting at $N+1$, then
use the exact physical energy split. Such a zero would force both $A_N$
and the separated signed sum $S_N$ to tend to infinity. In particular,
it would suffice for RH to prove
$$
 \forall a>0\quad \forall K\quad \exists N\ge K\quad A_N\le(N+1)^a .
$$
This upper bound is open. Neither this implication nor the row truncation
establishes that RH would suffice for these particular cubic trials to
converge.
