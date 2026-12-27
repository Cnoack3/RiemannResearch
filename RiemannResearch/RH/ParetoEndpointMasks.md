# Which endpoint is masked?

Write $P(n)=\mathbf 1_{\mathbb P}(n)$, with $P=0$ below two. The two
retained prime dictionaries are

$$
A(n)=P(n)(1-P(n+2)),\qquad B(n)=P(n)(1-P(n-2)).
$$

The first deletes starts and the second deletes ends. Each is twin-free.
Their difference $d=A-B$ is the two-step difference of the actual pair
indicator $s(n)=P(n)P(n+2)$, namely $d(n)=s(n-2)-s(n)$.

## The common label

For $k\ge2$, the two neighbors outside the sites $6k-1,6k+1$ are
nontrivial multiples of three. Consequently

$$
(d(6k-1),d(6k+1))=(-s(6k-1),s(6k-1)).
$$

When there is a twin, $A$ leaves the right endpoint and $B$ leaves
the left. Otherwise the two masks agree on these sites. At the beginning
the pairs $(3,5)$ and $(5,7)$ share a label. The difference at $3,5,7$
is $-1,0,+1$. In fact $5$ is the unique label deleted by both masks,
as any three odd integers spaced two apart include a multiple of three.

## Two exact sums

Use **exclusive** cutoffs. Put $T(L)=\sum_{n<L}s(n)$, and let
$\chi_3$ take values $0,+1,-1$ on residues $0,1,2$ modulo three.
Then for $L\ge6$,

$$
U(L)=\sum_{n<L}d(n)=T(L-2)-T(L),
$$

$$
C(L)=\sum_{n<L}\chi_3(n)d(n)=T(L-2)+T(L)-3.
$$

For $n\ge6$ the signed summand is $s(n-2)+s(n)$. At $3$ it is short
by one and at $5$ by two. These are all the corrections. At complete
cutoffs $L=6k+2$ with $k\ge1$, the two formulas reduce to

$$
U(L)=0,\qquad C(L)=2T(L)-3.
$$

See [TwinEndpointMasks](../Analysis/TwinEndpointMasks.lean). In
particular the signed contrast detects every later twin, even though
the ordinary counts of the two dictionaries agree at each complete cutoff.

## Quotient interpretation

Let $V$ be the closed span of all Pareto prime atoms. For a prime set
$S$ let $V_{-S}$ be the closed span of atoms with labels outside $S$.
Continuity and biorthogonality give $C_p|_{V_{-S}}=0$ for each $p\in S$.
Thus the omitted atoms have independent classes modulo $V_{-S}$. Finite
deletion gives the converse, so $V/V_{-S}$ is finite-dimensional exactly
when $S$ is finite. This works for deletion of all starts and for deletion
of all ends separately. It requires no assertion about expanding arbitrary
vectors into infinite sums of prime atoms.

The closed span of the union of the retained dictionaries has codimension
one, since only $5$ is missing. Now restrict just the **deletions** to
labels below $L$, writing $S_L$ for the starts and $E_L$ for the ends.
Take the intersection $H_L=V_{-S_L}\cap V_{-E_L}$. By the finite coordinate
kernel identity, $H_L=V_{-(S_L\cup E_L)}$. Since the intersection of the
two label sets is $\{5\}$ when $L\ge6$,

$$
\dim(V/H_L)=T(L)+T(L-2)-1=C(L)+2.
$$

The codimension of the combined closed span therefore stays fixed,
whereas the finite intersection codimension records the exact count
including the boundary correction.

## Fixed-degree test on zeta ordinates

Use the [fixed frequency Fourier readings](../Analysis/MellinTwinZeroTest.lean)
with the squarefree filter. For $m>1$ and $Y>0$, put

$$
u_Y(m)=-\mathbf 1_{\mathrm{squarefree}}(m)
\frac{2\pi\sqrt m}{Y\log m}
\sum_{\rho:\ 0<\operatorname{Im}\rho\le Y}
  \operatorname{mult}(\rho)\cos(\operatorname{Im}(\rho)\log m).
$$

Here $\rho$ ranges over distinct nontrivial zeta zeros. Set $u_Y=0$
below two. For fixed $m$, the limit before filtering is
$\Lambda(m)/\log m$. The filter removes every proper prime power
and preserves every prime. Hence $u_Y(m)\to P(m)$. Define

$$
Q_L(Y)=\sum_{n<L}\chi_3(n)u_Y(n)
       \big(u_Y(n-2)-u_Y(n+2)\big).
$$

The [finite quadratic calculation](../Analysis/TwinEndpointOrdinate.lean)
and [quotient identity](ParetoEndpointMasks.lean) give, for $L\ge6$,

$$
\lim_{Y\to\infty}(Q_L(Y)+2)=\dim(V/H_L).
$$

Each cutoff uses finitely many frequencies. No simultaneous limit in
$L,Y$ is used. For the [reciprocal determinant](ParetoTwinDeterminant.md)
the exact equivalences are

$$
D_N\to0
\iff C(L)\to+\infty
\iff \forall b\in\mathbb R\ \exists L_0\
\forall L\ge L_0\ \exists Y_0(L,b)\
\forall Y\ge Y_0(L,b)\quad Q_L(Y)>b.
$$

**Open.** Prove this growth for the actual ordinates, even assuming RH
and Dirichlet GRH. The polynomial has degree two, but its coefficients
retain the full shifted prime correlation. Fixed-frequency inversion and
the cancellation in $U(L)$ do not supply the required lower bound.
