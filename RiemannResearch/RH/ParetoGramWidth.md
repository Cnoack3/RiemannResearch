# The horizontal doubling distribution and the Gram nullspace

Fix $A<B$ and $c>1$. Write $s_h(t)=1/2+h+it$ and set

$$
 R_h(t)=\frac{|\zeta(s_{2h}(t))|}{|\zeta(s_h(t))|},
 \qquad L_{A,B}(c)=
 \lim_{h\downarrow0}\frac{|\{t\in[A,B]:R_h(t)>c\}|}{h}.
$$

[The local profile](ParetoGramProfile.lean) and
[the compact interval theorem](ParetoGramWindow.lean) use only the
critical-line zeros in this segment. RH identifies these with all
nontrivial zeros in the height interval. Let $m_\gamma$ be the analytic
multiplicity at a distinct site $\gamma$ and write

$$
 W_m(c)=
 \begin{cases}
 2\sqrt{(4-c^{2/m})/(c^{2/m}-1)},& c<2^m,\quad m\ge1,\\
 0,& c\ge 2^m .
 \end{cases}
$$

Then the theorem `ratio_limit` gives

$$
 L_{A,B}(c) =
 \sum_{A<\gamma<B} W_{m_\gamma}(c)
 +\frac{ W_{m_A}(c)+W_{m_B}(c)}{2}.
$$

Here the endpoint orders are zero at nonzeros. The half weight is
geometric. Removing either endpoint itself from the integration domain
does not change its Lebesgue measure. A singleton interval has zero
measure for every offset and falls outside the two-endpoint formula.

## Why equality at a peak costs zero

At a center $a$ of order $m$, analytic factorization gives
$\zeta(s)=(s-s_0(a))^m g(s)$ with $g(s_0(a))\ne0$.
The squared quotient is exactly

$$
 R_h(t)^2=\left(\frac{4+x^2}{1+x^2}\right)^m
 \left|\frac{g(s_{2h}(t))}{g(s_h(t))}\right|^2,\qquad x=(t-a)/h.
$$

The second factor tends to one jointly as $(t,h)\to(a,0)$.
This gives uniform convergence of the rescaled ratio for bounded $x$.
The joint statement also controls unbounded $x$ near the center. For
every $\epsilon>0$ put $r=W_m(c)/2$. The failure set near the center
contains the band $|t-a|\le(r-\epsilon)h$ and lies in the band
$|t-a|\le(r+\epsilon)h$ for sufficiently small positive $h$. Negative
inner radii give empty bands. At $c=2^m$ the profile is strictly below
$c$ at every nonzero $x$, so the outer inclusion holds with radius
$\epsilon h$. No assertion about the sign at the peak for finite $h$
is required.

Compactness excludes uncovered failures. The finitely many outer
bands are eventually disjoint. Truncating at the cutoffs, dividing
lengths by $h$ and letting $\epsilon$ decrease to zero proves the
formula. A second compactness argument gives a nonvanishing denominator
uniformly on the segment for sufficiently small $h$.

## Inverting the histogram

[The inversion](ParetoGramHistogram.lean) first obtains $m_A,m_B$ from
the endpoint ratios, whose limits are $2^{m_A},2^{m_B}$. Add back
the two missing half-widths. For $n_m$ the number of distinct sites
of exact multiplicity $m$ in the **closed** interval, the result is

$$
 D(c)=L_{A,B}(c)+\tfrac12(W_{m_A}(c)+W_{m_B}(c))
     =\sum_{m=1}^M n_m W_m(c).
$$

Start at $M=1$ and increase it until $D(2^M)=0$. This happens exactly
when every order is at most $M$. For $k=M,M-1,\dots,1$, take
$c_k=(2^{k-1}+2^k)/2$. Then

$$
 n_k=\frac{D(c_k)-\sum_{m=k+1}^M n_m W_m(c_k)}{W_k(c_k)} .
$$

The denominator is positive. All lower bins vanish at this threshold.
The recursive function `invert` reads only $D$ and the upper bound.
Its correctness theorem `invert_eq` uses exact limits. It makes no
claim about numerical stability from finitely many offsets.

Readings above two alone cannot distinguish any two simple counts.
Take $c_1=3/2$ or recover $n_1=N-\sum_{m\ge2}mn_m$ from a supplied total.
No simple count enters the nullity. Under RH, on $[0,T]$ the equations
defining the [Gram kernel](ParetoGramTransport.lean) sum coefficients
separately over each set of labels. The map to these block totals is
onto. Rank-nullity therefore gives

$$
 \dim_{\mathbb C}\ker G_T=\operatorname{tr}\Pi_T
 =N(T)-N_d(T)=\sum_{m=2}^M(m-1)n_m .
$$

[The dimension theorem](ParetoGramEstimates.lean) expresses the left
side directly in terms of the recursively recovered bins.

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

## Which estimates suffice

Write $L=L_{0,T}(3)$, $N=N(T)$, $N_s$ for the simple count,
and $P=\sum_\rho m_\rho^2$ with distinct roots in the sum. Under RH
every multiple site contributes at least $\sqrt2/2$, even at the
terminal endpoint. Cauchy–Schwarz gives $(N-N_s)^2\le\sqrt2\,L P$.
The repository's `collision_gap_of_RH` at zero gap and the count
normalization give $P\le 2N$ eventually. Together with
$L\le\sqrt2(N-N_d)\le\sqrt2(N-N_s)$ this proves the
[Lean equivalence](ParetoGramDensity.lean)

$$
 \frac{N_s}{N}\to 1 \quad\Longleftrightarrow\quad \frac{L}{N}\to0.
$$

The [checked upper bound](ParetoGramEstimates.lean) uses the vendored
Lean theorem `Zeta23.ThmD.thmD₀_dist_mult_cumulative` of
[Alpöge and Furman, Theorem D](https://arxiv.org/abs/2608.13637).
With $G_D(1)\approx0.83625$ it yields, unconditionally, for every
$\epsilon>0$, all sufficiently large $T$ and then all sufficiently small
positive $h$ depending on $T$,

$$
 |B_h(T)| < h\sqrt2\,(1-G_D(1)+\epsilon)N(T).
$$

For comparison, $2(N-N_d)\le P-N$ transfers any estimate
$P\le(1+b+o(1))N$ to $L\le(b/\sqrt2+o(1))N$.
[Chirre, Gonçalves and de Laat, Theorem 1](https://arxiv.org/abs/1810.08843)
give examples with $b=0.3208$ under RH and $b=0.3155$ under Dirichlet
GRH. These two numerical inputs are external. The Lean proof verifies
the transfer with an explicit hypothesis. The [independent verification
record for RH, GRH and ERH](https://math.mit.edu/~drew/erh/index.html)
covers real parts of zeros. It supplies no order estimate in this argument.

A histogram of eight simple sites and one interior double per ten
occurrences has $N_d/N=0.9$, $P/N=1.2$ and $L/N=\sqrt2/10$.
More generally, `aggregate_bounds_allow_doubles` proves that for any
fixed distinct fraction $d<1$ and pair ratio bound $1+b>1$, some integer
$k$ makes $kn$ simple sites and $n$ double sites satisfy both bounds for
all $n>0$. The normalized width stays at $\sqrt2/(k+2)$. These are abstract
histograms, with no claim that zeta realizes them. A single persistent
interior double has constant width $\sqrt2$ and is compatible even
with density one. The absolute and relative savings remain open.
