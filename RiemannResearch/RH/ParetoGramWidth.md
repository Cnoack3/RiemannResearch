# The precise width of a failure of horizontal doubling

[ParetoGramWidth.lean](ParetoGramWidth.lean) proves the factor-three
limit, including both sides of the interval cover and the upper endpoint.
The proof below gives the extension to arbitrary fixed factors between
two and four. The earlier [grid criterion](ParetoGramDoubling.lean)
and the [finite-height bound](ParetoGramHeight.lean) use the same
factor-three test.

## A sharp scale for detecting one multiple zero

Fix $T>0$ and $2<c<4$. Write $s_h(t)=1/2+h+it$ and let

$$
 B_h=\{0\le t\le T:|\zeta(s_{2h}(t))|>c|\zeta(s_h(t))|\}.
$$

For each distinct positive critical-line zero at height $\gamma$ let $m_\gamma$
be its analytic multiplicity. Give a zero at $T$ weight $w_T=1/2$ and each
interior zero weight $w_\gamma=1$. Then

$$
 \lim_{h\downarrow0}\frac{|B_h|}{h} =
 2\sum_{\substack{0<\gamma\le T\\m_\gamma\ge2}}w_\gamma
 \sqrt{\frac{4-c^{2/m_\gamma}}{c^{2/m_\gamma}-1}} .
$$

The identity on the critical line follows from local analyticity. RH lets
it test every nontrivial zero using conjugation.

## Proof

Choose disjoint small disks about the finitely many critical-line zeros
in the segment. At each such zero $\rho$ write
$\zeta(s)=(s-\rho)^m g(s)$, where $g$ is analytic and nonvanishing on a
slightly smaller closed disk. Work in smaller height intervals so both
shifted points belong to that disk for all sufficiently small $h$. On
the complementary compact set the ratio tends uniformly to one. There
is no zero at the lower endpoint.

In a chosen interval, put $u=(t-\gamma)/h$. Uniformly for those $t$,

$$
 \frac{|\zeta(s_{2h}(t))|}{|\zeta(s_h(t))|}
 =\left(\frac{4+u^2}{1+u^2}\right)^{m/2}
 \frac{|g(s_{2h}(t))|}{|g(s_h(t))|}.
$$

The last factor tends uniformly to one by uniform continuity and a
positive lower bound on $|g|$. For $m=1$ the first factor is at most two.
For $m\ge2$ it is strictly decreasing in $|u|$, tends to one at infinity
and equals $c$ at the radius in the formula. All rescaled failure sets
therefore lie in a fixed bounded interval for small $h$. Their indicators
converge pointwise except at the two boundary points. Integration in $u$
and summation over the finitely many disks prove the claim. A zero at $T$
retains only the left half of its interval.

## Consequence for the Gram test

At $c=3$ an interior double root contributes exactly $\sqrt 2$ to the
limit. Higher multiplicities contribute more. Thus under RH, simplicity
of all nontrivial zeros is equivalent to this limit being strictly below
$\sqrt 2$ for arbitrarily large cutoffs. Any fixed exceptional zero
eventually lies in the interior. In particular, proving only
$|B_h|=O_T(h)$ already follows from analyticity and cannot decide
uniqueness. A bound with a strict constant below $\sqrt 2$, or the
stronger $o_T(h)$, would decide it.

The Gram projection has trace contribution $m-1$ at that same root.
An averaged trace tending to zero and an exceptional set of vanishing
unscaled length both lose the information needed to exclude one double
zero.

## The sharp trace upper bound

Use $U$ for the top of the measured interval. Thus the original question
uses $U=T+1$. Write $W(U)$ for the limiting coefficient at factor three,
$N$ for the number of occurrences, and $D$ for the number of distinct roots.
The projection formula under RH gives

$$
 W(U)\le \sqrt2\,(N(U)-D(U))=\sqrt2\,\mathrm{tr}\,\Pi_U .
$$

In fact the first inequality holds for the centering map even without
RH. If $m\ge2$, evaluate the decreasing function
$(1+3/(1+x^2))^m$ at $x=(m-1)/\sqrt2$. Its value is at most nine.
For $m=2,3,4$ this follows by direct arithmetic. For $m\ge5$ the bound
$\exp(6m/((m-1)^2+2))\le e^2<9$ suffices. Thus each width is at most
$\sqrt2(m-1)$, with equality for an interior double. This estimate is
sharp for the individual contribution. RH alone has not supplied the
absolute trace saving required to eliminate a single double.

For any $0<c<\sqrt2$, it suffices to find for every $A$ and $\delta>0$
one $T\ge A$ and $0<h<\delta$ with $|B_h(T)|\le ch$. A fixed exceptional
root would eventually be in the interior of a fixed smaller interval.
The exact limit there contradicts this estimate by inclusion. This
argument needs no uniformity in the order of convergence as $T$ grows.

## A finite upper estimate verified from prime readings

Under RH the exceptional set is empty on every $[0,U]$ with
$U\le22.4961$ for all sufficiently small positive offsets, uniformly
over that range of cutoffs. The proof starts from the previously
certified interval up to $L=22.467$. Put $G=14.128$ and $V=22.4961$.
If any absolute ordinate is below $G$, the existing 28-node count,
with the exact on-line denominator, allows at most two positive
occurrences up to $V$. The first zero is already known to be simple.

Otherwise apply the existing signed residual for the 56 nodes
$q_j=37.5+2j$, $0\le j<56$. Put $D(y)=\prod_j(q_j^2+y^2)$.
The charge for a zero of positive height $y$ per occurrence is

$$
 \frac{y^2-G^2}{D(y)}.
$$

The lower estimate throughout $L\le y\le V$ retains the full numerator.
Indeed

$$
 \frac{D(V)}{D(y)}
 \ge 1+(V^2-y^2)\sum_j\frac{1}{q_j^2+V^2},
 \qquad (L^2-G^2)\sum_j\frac{1}{q_j^2+V^2}\ge 1.
$$

Multiplication gives a charge at least $(V^2-G^2)/D(V)$. The residual
budget is strictly below four times that amount by exact rational
comparison. A repeated zero together with its negative-height partner
costs at least four charges. This gives the contradiction used in
`simple_through_224961`. The method does not yield the
same saving at unbounded heights with these fixed readings.
