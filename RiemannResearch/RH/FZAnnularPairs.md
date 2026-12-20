# Positive gaps after cutting the height axis

The Lean declarations are in `RiemannResearch.Analysis.AnnularPairs`.
The three modules cover [phase cuts](../Analysis/FZAnnularPairCuts.lean),
[local histograms](../Analysis/FZAnnularHistogram.lean) and
[bounded counts](../Analysis/FZAnnularCapped.lean).
The target is Montgomery's positive-gap law for the full occurrence list.
Write $L=\log T/(2\pi)$, $D=TL$ and
$$
 P_T(q)=D^{-1}\sum_{i,j} {\bf1}_{0<L(\gamma_j-\gamma_i)\le q},
 \qquad G(q)=\int_0^q (1-\operatorname{sinc}^2(\pi u))\,du .
$$
Here $\operatorname{sinc}(v)=\sin(v)/v$ with value one at zero.
Occurrences with the same ordinate remain in the data.

## What the annular bound proves

Fix $\alpha>0$. For a finite set $Z\subset[0,1]$, label a height by
$$
 b(x)=(\lfloor\alpha x-z\rfloor)_{z\in Z}.
$$
The cuts have height $(k+z)/\alpha$. Let $P_T^Z$ count only pairs
with equal labels and $E_T^Z$ the remaining mass. No gap is taken
modulo a period. The exact identity is $P_T=P_T^Z+E_T^Z$.

For $0<q\le Q$, a crossing forces the left endpoint into a phase arc
with radius $2\pi\alpha Q/\log T$. At tilt zero the annular comparison
bounds the number of occurrences in the union by $A_{\alpha,Q}|Z|T$.
Counting the first $J$ ranks per side and applying the repository's
[unconditional exponential rank tail](../Analysis/MicroscopicExponentialRanks.lean)
to the rest gives, for some absolute $\kappa>0$,
$$
 0\le E_T^Z(q)\le B_{\alpha,Q} J\,|Z|/\log T+C_Q e^{-\kappa J}.
$$
The height threshold is common to all $J\ge0$ and all placements of
the cuts. Under RH this proves a uniform $o(1)$ for $|Z|\le d(T)$
whenever $d(T)=o(\log T)$. Take $J$ large first. For instance one
may use $\lfloor\sqrt{\log T}\rfloor$ equally spaced phases. This
localizes the statistic in shrinking height blocks while retaining the
original normalization.

## What would suffice inside the blocks

Use a mesh $\delta>0$, origin $s$, and let $n_{b,k}$ count
occurrences with block label $b$ and $\lfloor(L\gamma-s)/\delta\rfloor=k$.
For rational endpoints $0\le a<c$ form
$$
 H_T(a,c)=D^{-1}\sum_b\sum_{k,l} n_{b,k} n_{b,l}
 {\bf1}_{a-\delta<\delta(l-k)<c+\delta}.
$$
All products are ordered. When $a=0$ the terms $n_{b,k}^2$
include the full equal-ordinate atom $C_T=D^{-1}\sum_\gamma m_\gamma^2$,
where the latter sum is over distinct heights.

Write $F_T(a,c)=P_T(c)-P_T(a)+{\bf1}_{a=0}C_T$. The finite bounds are
$$
 F_T(a,c)-E_T^Z(c)\le H_T(a,c)
 \le F_T(\max(0,a-2\delta),c+2\delta)+P_T(2\delta).
$$
The last term allows backward pairs falling into one bin. Quantization
of a difference has error strictly below one mesh.

The remaining target is that for each shell and each $\epsilon>0$,
at every sufficiently large $T$, some nonempty admissible cut family
and some grid satisfy
$$
 H_T(a,c)\le G(c)-G(a)+{\bf1}_{a=0}+\epsilon.
$$
The grid may depend on the zeros. The bound would give the repository's
[full interval upper test](../Analysis/MontgomeryOrdinateIntervalUpper.lean). Its translated-window variance argument
recovers the lower side of PCC and the collision limit $C_T\to1$.
Conversely PCC together with that collision limit gives this test for
one sufficiently fine fixed mesh, uniformly over all origins and cuts.
The forward direction assumes neither simplicity nor a GUE law.

## A bounded test for each fixed rank

For occurrence $i$, let $r_i$ be its total number of partners in the
histogram sum before normalization. For $0<\delta\le1$, put
$$
 H_{T,J}(a,c) = D^{-1}\sum_i \min(2J+1,r_i).
$$
The exact loss is $D^{-1}\sum_i(r_i-2J-1)_+$. Each row has at most
$2J+1$ labels within chronological distance $J$, including itself.
All its candidate partners have absolute unfolded gap at most $c+2$.
Thus the loss is bounded by twice the rank tail at that width, including
pairs with identical height. In particular, for fixed $c$,
$$
 0 \le H_T(a,c)-H_{T,J}(a,c)\le A_c e^{-\kappa J}.
$$
This estimate is unconditional and uniform in $J$, the cuts, mesh and
origin. It suffices to establish the displayed one-sided target with
$H_{T,J}$ in place of $H_T$ for every **fixed** $J$. One chooses
the cap for the requested accuracy before taking a height limit.
`positiveGapPCC_of_capped` gives the implication under RH.
`capped_iff_histogram` and `histogram_iff` identify this test with PCC
together with the collision limit for an eventually positive cut budget
$d(T)=o(\log T)$.

## Why the proof stops here

The following illustration is separate from the Lean proofs. It shows why
the extracted arc count and rank tail alone cannot determine the local
products, even if the smooth part of the counting function is known.

Take the single increasing sequence $t_n>2\pi e$ specified by
$$
 F(t_n)=n,\qquad
 F(t)=\frac{t}{2\pi}\left(\log\frac{t}{2\pi}-1\right),\qquad n=1,2,\ldots.
$$
On this ray $F$ increases from zero to infinity. Its counting function
is $\lfloor F(T)\rfloor$. Since $F'(t)=\log(t/(2\pi))/(2\pi)<L$
for $2\pi e<t\le T$, the mean value theorem gives
$L(t_j-t_i)>j-i$ for $i<j$ with $t_j\le T$. Consequently the rank
tail at fixed width $Q$ vanishes once $J\ge Q$, and $P_T(q)=0$ for
$0<q\le1$, whereas $G(q)>0$.

For every fixed $\alpha>0$, an arc of radius $W/\log T$ pulls back to
at most $\alpha T+O(1)$ intervals, each of length
$2W/(\alpha\log T)$. The spacing bound allows at most
$1+W/(\pi\alpha)$ points in each. Thus the linear arc estimate holds
for every phase, and the collision mass also tends to one. The example
models only those counting estimates. It does not satisfy all of the
analytic identities for zeta. An additional estimate for actual
within-block correlations is still required by this approach.
