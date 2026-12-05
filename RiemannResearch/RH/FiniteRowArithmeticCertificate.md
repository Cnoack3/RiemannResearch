# Certifying a finite table with rational upper heights

This is a written analytic extension of the [four-edge approximation](FiniteLandauRectangle.md). The constants below are deliberately crude. Their purpose is to make a **single successful finite calculation** meaningful. The [explicit four-edge theorem](../Analysis/FourEdgeCertificate.lean) combines the estimates for the actual zeta disk, both finite readings and the signed quadrature. The [shifted-table theorem](../Analysis/CertifiedShiftedRowTable.lean) uses certified upper errors and one common set of cutoffs. These results concern exact real arithmetic. A numerical implementation still needs roundoff enclosures. The open upper bound concerns successful tables at unbounded levels.

## Uniform enclosure for one regular rectangle

Use the same $A_{q,J,X}$ and $L_{M,J,X}$ as in the four-edge note. Fix $H>1$, $J,M\ge1$ and $X\ge2$. Put $d_0=\sqrt{34}$, $r=d_0/6$, $a=6-d_0$ and $B=20(H+20)^7$. On every radius-six closed disk about $c=2+i(y+5)$ with $1\le y\le H$, we have $|\zeta(w)|\le B$. Indeed $\operatorname{Re}w\ge-4$, $|w-1|\ge\sqrt{37}-6$ and $|w+j|\le H+20$ for $0\le j\le6$. Apply [Euler–Maclaurin, DLMF 25.2.10](https://dlmf.nist.gov/25.2.E10) with three Bernoulli terms. The absolute values of the Bernoulli numbers used are below one. The last integrand has periodic Bernoulli factor $B_7(\{x\})$, bounded by ten from $B_7(t)=t^7-7t^6/2+7t^5/2-7t^3/6+t/6$ for $0\le t\le1$. The remaining power integrates to at most $\int_1^\infty x^{-3}dx=1/2$. Bounding the degree-seven rising factorial by $(H+20)^7$ gives the stated $B$. Cauchy's estimate at each boundary point $s$ on its radius-$a$ disk gives $|\zeta'(s)|\le D_1=B/a$ and $|\zeta''(s)|\le D_2=2B/a^2$.

Every boundary sample has errors $|A_{0,J,X}-\zeta|\le E_0$ and $|A_{1,J,X}-\zeta'|\le E_1$ with
$$
E_0=\frac{B r^J}{1-r}+\frac{2}{\sqrt{X-1}}\sum_{k<J}(2d_0)^k,
$$
$$
E_1=\frac{B}{6}\frac{r^J(J+1-Jr)}{(1-r)^2}
 +\frac{4}{\sqrt{X-1}}\sum_{k<J}(k+1)(2d_0)^k.
$$
The first terms sum Cauchy's coefficient bounds for the two Taylor tails. For the finite Dirichlet coefficients use $(\log d)^k/k!\le2^k\sqrt d$ by the exponential series and $\sum_{d\ge X}d^{-3/2}\le2/\sqrt{X-1}$. The derivative estimate uses $k+1$ in that inequality and divides by $k!$. The bounds become small by taking $J$ sufficiently large and then increasing $X$.

Write $h=\max(3,H-1)/M$, let $P=6+2(H-1)$ be the perimeter, and let $V$ contain all left endpoints on the four meshes. Use the finite check
$$
\delta=\min_{s\in V}|A_{0,J,X}(s)|-E_0-hD_1>0.
$$
Every boundary point lies within one mesh step of a sampled endpoint on its side. The derivative bound gives $|\zeta|\ge\delta$ everywhere on the boundary, so this check certifies regularity. It also gives $|A_{0,J,X}|\ge\delta$ on the mesh. The error of the derivative quotient there is at most $E_1/\delta+D_1E_0/\delta^2$. The derivative in the true contour integrand has norm at most $e^{3|u|/2}((|u|D_1+D_2)/\delta+D_1^2/\delta^2)$. Integrating its variation on one cell contributes at most half its squared length times this bound. Hence
$$
|L_{M,J,X}(H,u)-L(H,u)|\le\frac{Pe^{3|u|/2}}{2\pi}
\left[\frac{E_1}{\delta}+\frac{D_1E_0}{\delta^2}
+\frac h2\left(\frac{|u|D_1+D_2}{\delta}+\frac{D_1^2}{\delta^2}\right)\right].
$$
For a fixed regular contour its true minimum modulus is positive. With a sufficiently fine mesh and accurate Taylor and Dirichlet heads the finite lower bound is then positive and the displayed error is arbitrarily small. Finitely many frequencies can share all three cutoffs. These bounds are intended as a theoretical construction. The cutoffs from these constants can be enormous.

## Removing the unknown gap after a dyadic cutoff

At level $K\ge1$ choose one rational $\eta\in(0,1/K)$ and test heights $H_k=2^k+\eta$, $0\le k\le K$. Use $n=2^K$ rows. Certify a positive $\delta$ for every rectangle. At each height average the real parts of the finite readings at the $n^3$ middle-cell prime frequencies in each row and subtract the real zero-frequency reading. Add the corresponding mean of the error bounds and the zero-frequency error. **Pass the table if every resulting upper bound is strictly below one.** The finitely many strict checks may use rational interval enclosures of all elementary real quantities. One common set of cutoffs suffices.

**RH is equivalent to the existence of a passing finite table at arbitrarily large levels.** Under RH, exact signed residuals are nonpositive. At each level only finitely many offsets in $(0,1/K)$ are forbidden by a zero at one of the queried heights. Pick a permitted rational, then approximate all its regular rectangles until the checks pass with margin. Conversely, fix $k$ and consider the passing levels $K\ge k$. The offsets shrink to zero along this sequence. Discreteness implies the shifted positive-height prefix eventually equals the inclusive prefix through $2^k$, even if $2^k$ itself is a zero ordinate. The certified upper bounds transfer to every row of this exact fixed prefix at cofinally large row counts. Its zeros are critical by the fixed-height row theorem. Every positive-height zero belongs to some such prefix. This proves the equivalence without using a numerical bound on a right gap.

At one successful level the calculation certifies the shifted inequalities at that level. The statement about unbounded levels is an additional arithmetic obligation. The equivalence supplies no argument for their existence independently of RH.
