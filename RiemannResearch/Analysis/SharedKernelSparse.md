# ZS-02 • The price of a sparse signed test

This note accompanies [SharedKernelSparse.lean](SharedKernelSparse.lean)
and continues [the finite mesh calculation](SharedKernelMesh.md). It uses
the user-provided sparse-height question and ZS-02 papers 1209 and 2006.
The analytic transfer to the inverse profile is an input. The independent
estimate at the end is open, also when RH and GRH are assumed.

## The fixed quantity

Write $m_\rho$ for the analytic multiplicity at a distinct positive
nontrivial zero. The Lean file proves unconditionally that
$$
 E_H=\sum_{0<\Im\rho\le H}\frac{m_\rho-1}{(\Im\rho)^2}
 \ \longrightarrow\
 E_*=\sum_{\Im\rho>0}\frac{m_\rho-1}{(\Im\rho)^2}<\infty .
$$
Indeed the part below height one is finite. Above it the summand is at
most $2m_\rho/(1+(\Im\rho)^2)$. The finite sets exhaust the summation
type, and their sums increase. There is no division by the number of
zeros. Under RH the positive sites are indexed by distinct ordinates.
Conjugation and nonvanishing on the real open critical interval give
$E_*=0$ exactly when all nontrivial zeros are simple.

## What survives the observation error

Use the inverse CY profile $p=A'>0$ almost everywhere, with
$\int p^2=2L$, $\int yp^2=R$, and positive nonincreasing $C$.
The zeta transfer needed here is $L-R=E_*$. For a grid from zero to
$B\ge 1/2$ containing $1/2$, include the terminal ray as a cell.
Let $b(y)$ be the left endpoint in the cell containing $y$,
$m_i=\int_{I_i}p^2$ and $q_i=\int_{I_i}yp^2$. Set
$$
 S=\sum_i b_i m_i,\qquad J=R-S=\int(y-b(y))p^2,\qquad
 K=U-(L-S).
$$
Here $D_i=\int_{b_i}^\infty Cp^2$, $D_{n+1}=0$,
$w_i=(1/2-b_i)/C_{i+1}$ before the hinge and
$w_i=(1/2-b_i)/C_i$ from the hinge onwards. Thus
$$
 U=\sum_{i=0}^n w_i(D_i-D_{i+1}),\qquad
 K=\sum_{i=0}^n\int_{I_i}(w_i C(y)-(1/2-b_i))p^2\ge0 .
$$
The signs in the definition of $w$ are essential. Also
$J\ge q_n-Bm_n>0$. Let $F_i$ be the measurements,
$|F_i-D_i|\le\varepsilon D_i$, $0\le\varepsilon<1$,
$\widehat U=U(w,F)$ and $L^+\ge L$. Write
$$
 Q=\frac{\widehat U+2\varepsilon L^+}{1+\varepsilon}.
$$

The sharper observation bound uses $S$ in place of $R$.
With $a_i=(1/2-b_i)_+$, $c_i=1/C_{\min(i+1,n)}$,
$v_i=(b_i-1/2)_+/C_i$, set
$d_i=c_i(a_i-a_{i+1})+v_{i+1}-v_i$. The inner product difference
identity gives $|\Delta w_i|\le\Delta w_i+2d_i$.
For $P_i=b_i/C_i$, $\Delta P_i\ge d_i$ and
$P_i(D_i-D_{i+1})\le b_i m_i$. Consequently
$$
 \sum_{i<n}d_i D_{i+1}\le\sum_{i=0}^n P_i(D_i-D_{i+1})\le S,
 \qquad |\widehat U-U|\le\varepsilon(U+2S).
$$
In particular the following identity has a nonnegative right side.
$$
\begin{aligned}
 (1+\varepsilon)(Q-E_*-J)
 &=\widehat U-U+\varepsilon(U+2S)\\
 &\quad +(1-\varepsilon)K+2\varepsilon(L^+-L).
\end{aligned}
$$
It follows that
$$
 E_*+J+\frac{(1-\varepsilon)K+2\varepsilon(L^+-L)}{1+\varepsilon}
 \le Q \le E_*+J+K+\frac{2\varepsilon(R+L^+)}{1+\varepsilon}.
$$
In particular **the coefficient of the horizontal loss is one** even
as $\varepsilon$ approaches one. For constant $C$, exact data and
$\varepsilon=0$, we have $K=0$ and $Q=E_*+J$.

## Refinement and the quantifier over heights

Lean's family hypothesis requires that the three terms in the upper error
budget together can be made arbitrarily small. Here is the analytic
justification for freely refinable exact data or arbitrarily accurate
enclosures. No continuity of $C$ is needed.

Fix $B$ and put $C_B=C(B)>0$. Subdivide the continuous strictly
increasing coordinate
$$
 F_B(y)=y+(B+1/2)\frac{D(0)-D(y)}{C_B}
$$
on $[0,B]$ into steps of size at most $\eta$, inserting the hinge.
Then each compact interval has length at most $\eta$ and
$\int_{I_i}(1/2+y)p^2\le\eta$. Indeed $C\ge C_B$ there.
The compact contribution to $J$ is at most $2L\eta$, while that to
$K$ is bounded by
$$
 \sum_{i<n}\frac{C_i-C_{i+1}}{C_B}\int_{I_i}(1/2+y)p^2
 \le \eta\frac{C_0-C_B}{C_B}.
$$
The two ray contributions together are $q_n-m_n/2+w_nD_n\le q_n$.
For any $\delta>0$, first take $q_n<\delta/3$, then choose
$\eta(2L+(C_0-C_B)/C_B)<\delta/3$, and finally make
$2\varepsilon(R+L^+)/(1+\varepsilon)<\delta/3$. This last step
requires controllable measurement radii and bounded upper enclosures.
There is no uniform cost claim.

Therefore $\inf Q=E_*$ over such a family, with the infimum unattained.
For every $H>0$ one obtains $Q\le E_*+H^{-2}$. For the stronger
$Q\le H^{-2}$, sparse unbounded success implies $E_*=0$ and conversely
$E_*=0$ gives success at every prescribed positive height. Reuse of a
certificate from $T\ge H$ uses a common admissible family of meshes.
For height-dependent eligibility the forward implication still holds
using only $E_H\le L-R$ at each successful height. The converse requires
sufficient refinement at the desired heights.

## Necessary cost even along sparse heights

Assume a *fixed* profile with $\int_0^\infty p=\infty$ (for example
$A$ locally absolutely continuous and onto). If $Q\le H^{-2}$,
then $J\le H^{-2}$. The same conclusion applies to any loss estimate
dominating $E_*+J$. Two consequences are independent of the choice of
$\varepsilon<1$.

1. Since $J\ge\int_B^\infty(y-B)p^2$, the tail restriction in
   [the mesh note](SharedKernelMesh.md) holds with constant one, even for
   relative observations. In particular for successive successful
   $H_j\to\infty$ and any increasing unbounded $Y_j\ge2B_j$,
   $\sum_j H_j^{-1}\sqrt{\log(Y_{j+1}/Y_j)}$ must diverge. Apply
   Cauchy–Schwarz to $\int_{Y_j}^{Y_{j+1}}p$ and use
   $\int_{Y_j}^\infty yp^2\le 2/H_j^2$.
2. If $N=n+1$ counts all cells including the ray, necessarily
   **$N/H^2\to\infty$**, even for arbitrarily sparse successful heights.

Here is a proof of the second assertion. Fix any $A_0>0$. On a sufficiently
large compact interval choose a nonnegative finite simple function below
$p$ with integral strictly greater than $A_0$. By inner regularity,
restrict its finitely many disjoint positive level sets to compact
subsets, preserving a lower mass of at least $A_0$. The disjoint compact
sets have positive pairwise separation. A finite partition made with
$k$ fixed cuts can therefore put at most one such level in each interval.
The cuts include the endpoint of the chosen compact interval.

Combine these cuts with the test grid. There are at most $N+k$ pieces.
In one piece let a set of length $\ell$ carry the lower bound $p\ge c$,
and set $d=c\ell$. If $b$ is the original left endpoint, the integral
of $y-b$ on this set is at least $\ell^2/2$. Indeed its portion to the
right of $b+t$ has length at least $(\ell-t)_+$, which integrates to
$\ell^2/2$. Use zero for empty pieces and pad the list as needed. Then
$\sum d_i\ge A_0$ and $\sum d_i^2\le2J$. This proves the overlay
hypothesis of the Lean theorem for measurable profiles.

Summing $(H^2d_i-1)^2\ge0$ gives
$$
 (2A_0-2)H^2\le N+k .
$$
As $A_0$ is arbitrary and $k$ is fixed once it is chosen, this gives
the claimed divergence. The finite inequality and passage from the
overlay hypothesis to superquadratic growth are formalized. The
measurable-set construction above is a paper argument.

## A positive test and the remaining arithmetic input

Consider the accessible quantity
$$
 V=\frac1{1+\varepsilon}\sum_{i<n}
   \left(\frac{b_{i+1}}{C_{i+1}}-\frac{b_i}{C_i}\right)F_{i+1}.
$$
All coefficients are nonnegative. Since $P_0=0$ and
$F_i\le(1+\varepsilon)D_i$, Abel summation gives
$V\le \sum_i P_i(D_i-D_{i+1})\le S$. In particular
$L^+-V\ge E_*+J$. A sufficient independent input is therefore
$$
 \forall\delta>0\quad\exists\text{ certified data with }\quad V\ge L^+-\delta .
$$
No relation between mesh size and a target height is prescribed here.
Given this input and the family hypotheses, take $\delta=1/(2H^2)$
and a second mesh with error budget at most $\delta$. The first mesh
gives $E_*\le\delta$, so the second passes the requested test.

On exact data the positive certificate also approaches $R$ under the
refinement above. The compact difference $S-\sum_i P_i(D_i-D_{i+1})$
is bounded by the same telescoping kernel estimate, and the ray
contributes at most $B m_n\le q_n$. Saturation is precisely the outstanding issue.

### Why profile identities alone leave an obstruction

For $0<d<L$ let
$$
 I=\int_0^\infty e^{-t}(1+t)^{-2}\,dt,\quad
 s=\frac{(L-d)I}{2L(1-I)},\qquad
 p(y)=\frac{\sqrt{2L/(sI)}}{(1+y/s)(1+\log(1+y/s))}.
$$
Here $0<I<1$. The substitution $t=\log(1+y/s)$ gives
$\int p^2=2L$, $\int yp^2=2Ls(1-I)/I=L-d$, and $\int p=\infty$.
This smooth profile admits $C=1$ and exact observations. Every finite
price exceeds $d$. It illustrates the flexibility of the relaxed
profile class and makes no assertion about realization by the zeta
function. A zeta-specific estimate is still necessary in this approach.
Neither RH nor GRH has supplied that estimate here.
