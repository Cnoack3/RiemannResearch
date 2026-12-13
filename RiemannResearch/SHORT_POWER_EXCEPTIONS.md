# The short rectangle list after allowing exceptions

The [inclusive rectangle](DIRECT_CONTOUR.md) keeps both horizontal edges, the left edge and the truncated upward edge. Put $x=\log T$, $u=x^2$, $L=\lfloor T e^{-\sqrt{x}}\rfloor$. Write $P_m$ for the real reading at $-mu$ and $M(T)=\sum_{1\le m\le L}(P_m)_+$. All sums over zeros below count analytic copies with $0<\gamma\le T$.

**Status.** The unconditional estimate covers the part with capped exponential weights. The remaining signed sum is open. By the [original criterion](Analysis/ShortPowerRectangle.lean), even $M(T)\le T^2$ for arbitrarily large heights would imply RH.

## An unconditional upper bound with the full remainder

Take $H=e^{\sqrt{x}}/x^2$ for $T>1$. For a copy $\rho=\beta+i\gamma$ set $r_{\rho,m}=e^{mu(1/2-\beta)}$. The [signed splitting](Analysis/ShortPowerOverflow.lean) is

$$
\begin{aligned}
P_m+\Re E_m&=B_m+X_m,\\
B_m&=\sum_\rho \min(r_{\rho,m},H)\cos(mu\gamma),\\
X_m&=\sum_\rho (r_{\rho,m}-H)_+\cos(mu\gamma).
\end{aligned}
$$

Here $E_m$ is the original discarded Euler series. At an endpoint ordinate the inclusive prefix retains every copy. The positive part in $X(T)=\sum_{m=1}^L (X_m)_+$ is taken **after** summing the signed cosines.

Since $|\Re E_m|\le R_2$ and $|B_m|\le N(T)H$, the Lipschitz estimate for the positive part gives
$$
|M(T)-X(T)|\le L\big(N(T)H+R_2\big)
\le T^2\left(\frac{C}{\log T}+\frac{R_2}{T}\right)
$$
for all sufficiently large $T$, using the proved $N(T)\le CT\log T$. Thus the capped contribution and the Euler truncation cost $o(T^2)$ together. Eventually $H\ge1$. Only copies satisfying
$$
1/2-\beta>\frac{\sqrt{x}-2\log x}{m x^2}
$$
can then enter the overflow. A single fixed left zero eventually clears this cutoff.

## A count in place of a size bound

For $b\ge0$ define the set of exceptions
$$
E(T,b)=\{1\le m\le L:P_m>T^2 e^{bmu}\}.
$$
The set uses only the original rectangle readings. Its definition places no bound on how high an exception can be.

**Many violations from one zero.** Suppose a fixed positive-ordinate zero has left displacement $d=1/2-\beta>0$. For each $0\le b<d$ and $0\le\kappa<4d/(3-2d)$, every sufficiently large $T$ satisfies
$$
|E(T,b)|>T^\kappa.
$$
By reflection, the cofinal estimate $|E(T,b)|\le T^\kappa$ puts every zero in the closed strip
$$
|\beta-1/2|\le\max\{b,3\kappa/(4+2\kappa)\}.
$$
The [Lean statements](Analysis/ShortPowerExceptions.lean) are `eventually_many_short_exceedances` and `displacement_le_of_few_exceedances`.

### Proof of the count bound

Choose $\delta$ between $3\kappa/(4+2\kappa)$ and $d$, and a fixed $a>0$ with $\max(b,\delta)+a\le d$. Take $T$ beyond the witness. Let $D_T$ be the largest left displacement of a copy. Normalize each atom by $e^{-uD_T}$ and retain only the $B$ copies with displacement $>\delta$. Their normalized moduli are at most one and at least one equals one. At every positive power the complementary sum has modulus at most $N(T)e^{-au}$.

For $m\notin E(T,b)$ the retained real sum $S_m$ satisfies
$$
S_m\le\big(N(T)+R_2+T^2\big)e^{-au}<1/16
$$
eventually, since $D_T\ge b+a$. This calculation keeps the original signed reading before using its upper bound. For $m\in E(T,b)$ the disk bound gives $S_m\le B$.

Set $J=L+1$. The [modulated Fejér estimate](Analysis/DiskPowerExceptions.lean) applied to $1/16+B\,1_E$ gives
$$
J^2\le 4JB+8\sum_{m=1}^{J-1}(J-m)(1/16+B\,1_E(m))
\le4JB+J^2/2+8JB|E|.
$$
Hence $J\le8B(1+2|E|)$. The [Ingham step](Analysis/NegativeRectangleHorizon.lean) bounds $B$ by the actual strict tail with exponent
$$
q=\frac{3(1/2-\delta)}{3/2-\delta},\qquad
1-q=\frac{4\delta}{3-2\delta}>\kappa.
$$
Thus $8B(1+2T^\kappa)\le T e^{-\sqrt{x}}<J$ eventually. The factor $T^{1-q-\kappa}$ absorbs both $e^{\sqrt{x}}$ and the logarithmic loss. This proves the strict lower bound. The proof allows repetitions, ties and arbitrary exception locations.

## The open arithmetic test

It suffices to establish the inequality below for arbitrarily large heights.
$$
\#\{1\le m\le L:P_m>T^2\exp(m x^{3/2})\}\le e^{\sqrt x}.
$$
Both allowances correspond to $b(T)=\kappa(T)=1/\sqrt{x}$. The strip bound at every fixed positive tolerance forces every zero onto the line. Conversely RH gives $M(T)=o(T^2)$ and no exceptions eventually. This proves the equivalence, including the implication from a cofinal count estimate to the original bound at **all** sufficiently large heights. The cofinal count estimate itself is unproved.

For a direct comparison, $M(T)/T^2\ge |E(T,0)|$ for positive $T$. Under failure of RH the count lower bound gives $M(T)/T^2\to+\infty$, so $X(T)/T^2\to+\infty$ as well. Under RH the overflow is eventually identically zero. Consequently the normalized mass has no positive finite intermediate limit point.

The density estimate controls the number of **zero copies** at a fixed displacement. The open bound concerns **frequencies** whose signed readings are large. Replacing the latter count by the former would omit the very effect detected by the Fejér sum.

## First differences and new records

The [difference proof](Analysis/ShortPowerRecords.lean) uses the same rectangle and the same list. Include the reading $P_0$ at zero frequency as the first reference. Set

$$
V(T)=\sum_{m=1}^L(P_m-P_{m-1})_+,\quad
A(T,b)=\{1\le m\le L:\ P_m-P_j>T^2 e^{bmu}\ \text{for all }0\le j<m\}.
$$

Both expressions are invariant under a common additive shift of the readings. For the upward variation $V_X(T)$ of the signed overflow, the unconditional estimate is

$$
V(T)\le V_X(T)+2L(N(T)H+R_2)=V_X(T)+o(T^2).
$$

Indeed at each power $|P_m-X_m|\le N(T)H+R_2$, and two endpoints occur in each difference. The exact identity keeps both Euler corrections with opposite signs.

**A fixed left zero forces polynomially many strict records.** The lower bound $|A(T,b)|>T^\kappa$ holds with the same ranges $0\le b<d$ and $0\le\kappa<4d/(3-2d)$ as above. To see why, let $D$ be the maximal left displacement at height $T$. Write $a=d-\max(b,\delta)>0$. At every earlier power $j<m$,

$$
e^{-muD}|P_j|
=e^{-(m-j)uD}\,e^{-juD}|P_j|
\le e^{-au}(N(T)+R_2).
$$

Outside $A(T,b)$ at least one earlier power satisfies $P_m\le P_j+T^2e^{bmu}$. Since $D\ge b+a$, the normalized full real trace at $m$ is at most $3T^2e^{-au}$ for large $T$. The discarded copies contribute at most $N(T)e^{-au}$. Their combined bound falls below $1/16$. The same disk inequality and Ingham exponent apply.

Consequently each of the following statements for arbitrarily large $T$ is equivalent to RH.

* $|A(T,1/\sqrt x)|\le e^{\sqrt x}$.
* At most $e^{\sqrt x}$ consecutive differences exceed $T^2 e^{m x^{3/2}}$.
* $V(T)\le T^2$.

The record condition follows from the consecutive-difference condition, which follows from the variation condition. Under RH, $V(T)\le2L(N(T)+R_2)=o(T^2)$. In the other direction the count of strict records alone rules out any fixed off-line witness by the lower bound and reflection. Thus even the record condition gives the original bound $M(T)\le T^2$ at all sufficiently large heights. **All three arithmetic upper bounds remain open unconditionally.**
