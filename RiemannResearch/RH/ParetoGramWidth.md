# The precise width of a failure of horizontal doubling

This paper argument extends the interval estimate in [ParetoGramDoubling.lean](ParetoGramDoubling.lean).
The exact width limit below is an analytic derivation. The Lean module proves
the factor-three obstruction on a full grid cell and the resulting finite-grid
criterion.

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
