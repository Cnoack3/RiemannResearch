# Finite Hankel bounds for the constant in the distinct count

The standing hypothesis is RH. Write $x_\gamma=(9/4+\gamma^2)^{-1}$,
where the index runs over distinct positive ordinates. The original moments
are $b_k=\sum m_\gamma x_\gamma^{k+1}$. The modules use
[HankelWindow](Analysis/HankelWindow.lean) for their construction from real
logarithmic-derivative readings. Write $L_b(X^k)=b_k$.

## Finite lower bounds

In [HankelPacking](Analysis/HankelPacking.lean), take $c\in[0,1]$, $r>0$,
$w=1-(X-c)^2$, $P_n=L_b(w^n)$, and $u=L_b((X-c)w^n)$. The centered
two-by-two Hankel block is
$$
G_n(c)=\begin{pmatrix} P_n&u\\ u&P_n-P_{n+1}\end{pmatrix}.
$$
A certified interval has $P_n>0$ and
$$
\det G_n(c)+u^2 < r^2 P_n^2
\quad\Longleftrightarrow\quad
P_{n+1}>(1-r^2)P_n.
$$
The equivalence presumes $P_n>0$. The signed difference on the right is
$$
\sum_\gamma m_\gamma x_\gamma
(r^2-(x_\gamma-c)^2)(1-(x_\gamma-c)^2)^n.
$$
Its positivity forces a node strictly inside $(c-r,c+r)$.
Only $b_0,\ldots,b_{2n+2}$ enter the test. All endpoints may be chosen
rational on paper. Shrink the radius slightly to separate a finite
family strictly, then use continuity of its finitely many strict tests
to perturb the centers and radius. The Lean statements use real centers
and radii.

For a finite set of centers $s$ with pairwise distances at least $2r$,
certify each interval separately. Set $W_k=\sum_{c\in s}\max(0,c-r)^{k+1}$ for $k\ge0$ and let
$W_{*,k}$ be the supremum over these packings. The proof of the lower
bound in the next identity takes a finite part of the summable series,
centers intervals at its nodes and then takes $r$ small. This existence
argument gives no estimate of the missing arithmetic mass.
Theorems `packedMass_eq`, `packing_loss` and `rank_loss_bound` give
$$
W_{*,k}=\sum_\gamma x_\gamma^{k+1},\qquad
x_T^{k+1}(N(T)-N_d(T))
\le b_k-W_{*,k}=\sum_\gamma (m_\gamma-1)x_\gamma^{k+1}\le b_k-W_k .
$$
Here $x_T=1/(T^2+9/4)$. The bound $b_k-W_k<x_T^{k+1}$ forces the
localized determinant at full mass $N(T)$ to be nonzero, including
a possible zero at the upper endpoint.

In fact this finite test is **necessary and sufficient** when the
order can be chosen. If every zero through $T$ is simple, then
$$
\frac{b_k-W_{*,k}}{x_T^k}
=\sum_{\gamma>T}(m_\gamma-1)x_\gamma(x_\gamma/x_T)^k\ \longrightarrow\ 0
$$
by domination by the summable first moment. For large enough $k$
the strict margin therefore holds at the supremum and hence for some
finite packing. This is `loss_ratio_zero` and `powerTest_iff`.

The search degree can also be bounded given a node $x$ inside an interval
of radius $0<r\le1$. For any $N$ such that
$$
b_0(1-r^2)^N < x(1-(x-c)^2)^N
$$
some $n<N$ passes the test. Otherwise iteration gives the opposite
inequality by retaining the contribution of that single node to $P_N$.
This is `finite_hit`. The proof uses a known node to bound search time,
while the sign test itself only uses moments.

## Strict constant

[HankelCountConstant](Analysis/HankelCountConstant.lean) takes
$L(T)=T(\log(T/(2\pi))-1)/(2\pi)$. For any argument term $S$ with
$N(T)-L(T)-S(T)\to7/8$, the extended real limsup $C$ of
$N_d(T)-L(T)-S(T)$ satisfies, for every $A\ge0$,
$$
C\le 7/8-(N(A)-N_d(A)).
$$
When every zero is simple, $C=7/8$. Consequently
$$
C>-1/8\quad\Longleftrightarrow\quad
\forall\varepsilon>0\ \exists\text{ a finite packing with } b_0-W_0<\varepsilon
\quad\Longleftrightarrow\quad
\text{every nontrivial zero is simple}.
$$
For the conventional zeta argument, the normalization is the external
classical Riemann–von Mangoldt formula, for example
[Carneiro, Chandee and Milinovich, (1)](https://arxiv.org/abs/1309.1526),
using right limits at zero ordinates for the inclusive endpoint.
Lean takes this limit as a hypothesis. The exact centered version uses
$S_{\rm ex}=N-L-7/8$, which satisfies the normalization identically.

## How small is the gap? Paper estimate using published computations

[Platt and Trudgian](https://doi.org/10.1112/blms.12460) verified simplicity
through $H=3\cdot10^{12}$. For $t\ge H$,
$|N(t)-L(t)|\le\log t$ follows from
[Hasanalizade, Shen and Wong, Corollary 1.2](https://doi.org/10.1016/j.jnt.2021.06.032).
Partial summation, retaining the lower endpoint term, gives
$$
0\le b_0-W_{*,0}\le\sum_{\gamma>H}m_\gamma/\gamma^2
=-N(H)/H^2+2\int_H^\infty N(t)t^{-3}\,dt
\le\frac{\log(H/(2\pi))+1}{2\pi H}
+\frac{2\log H+1/2}{H^2}<1.48\cdot10^{-12}.
$$
This does not increase the verification height. One double pair at
$Y>H$ costs only $1/(Y^2+9/4)<1.12\cdot10^{-25}$.

## Open arithmetic estimate

Prove the existence of packings with $b_0-W_0$ arbitrarily small from
the zeta moments without prior simplicity. Positive definiteness of the
unlocalized blocks alone cannot imply this conclusion. For example,
doubling one atom in any infinite simple positive summable configuration
preserves positive definiteness at every finite order, and the exact
mass gap then equals the location of the doubled atom. Such a configuration
is only a test of the positivity argument and need not be a zeta spectrum.
