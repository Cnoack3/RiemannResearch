# Four finite arithmetic sums for a Landau rectangle

The signed rectangle encodes the entire positive-height prefix of zero occurrences. Its four sides admit a finite approximation using only integer powers, logarithms and exponentials. This lets us formulate the row comparison in terms of finite readings, with the truncations taken in a specified order. **Obtaining a one-sided bound for the signed row excess at cofinal table levels remains the RH problem.**

## Getting ζ and its derivative at a mesh point

Take $s=x+iy$ with $-1\le x\le2$ and $y\ge1$. Put $c=2+i(y+5)$. Then $|s-c|\le\sqrt{34}<6$, and $|1-c|\ge\sqrt{37}>6$. The radius-six disk about $c$ avoids the pole at one. The center is in the half-plane of absolute convergence. Zeros inside the disk are harmless when expanding the holomorphic functions $\zeta$ and $\zeta'$ separately. The quotient is taken only at the sample point.

For integers $X\ge2$ and $J\ge1$ form
$$
D_{k,X}(c)=\sum_{1\le d<X}(-\log d)^k d^{-c},
\qquad
A_{q,J,X}(s)=\sum_{k=0}^{J-1}\frac{(s-c)^k}{k!}\,D_{k+q,X}(c),\quad q\in\{0,1\}.
$$
These are finite sums over integers, including composites. For fixed $k$, termwise differentiation of the absolutely convergent Dirichlet series gives $D_{k,X}(c)\to\zeta^{(k)}(c)$. Taking the Taylor limit then gives $A_{0,J,X}\to\zeta(s)$ and $A_{1,J,X}\to\zeta'(s)$ in the nested sense. Given an accuracy, every sufficiently large $J$ works with every sufficiently large $X$ depending on $J$. At a nonzero sample the denominator is eventually nonzero. This construction supplies points on the left edge just as it does on the right.

## Signs and the order of approximation

For a regular $H\ge1$ use the rectangle $[-1,2]\times[1,H]$, oriented counterclockwise. Put $G(s)=e^{u(s-1/2)}A_{1,J,X}(s)/A_{0,J,X}(s)$. Let $V_\sigma$ be the $M$-cell left mesh sum of $G(\sigma+it)$ for $1\le t\le H$, and $W_t$ the corresponding sum of $G(x+it)$ for $-1\le x\le2$. Include the cell lengths in each sum. The finite reading is
$$
L_{M,J,X}(H,u)=\frac{V_2-V_{-1}}{2\pi}+\frac{W_1-W_H}{2\pi i}.
$$
All mesh points on a regular rectangle are nonzeros. For a fixed finite mesh the same two cutoffs work for every point, since there are only finitely many. The resulting exact integrand is continuous along each edge, so its left mesh sums converge to the four integrals. The weighted argument principle identifies their signed sum with
$$
L(H,u)=\sum_{0<\gamma\le H}m_\rho e^{u(\rho-1/2)},
$$
where the sum is over distinct zeros with analytic orders $m_\rho$. The height-one base has no zeros. The quantifiers for any tolerance are **eventually in $M$, then eventually in $J$ depending on $M$, then eventually in $X$ depending on $M,J$**. There is no claim that equal cutoffs work. An arbitrary inclusive $H$ is recovered by querying $H+1/(\ell+1)$ with $\ell$ as the outermost parameter. Discreteness gives an interval on the right with the same prefix, including all occurrences at height $H$.

## Taking row averages

For row count $n$ and row label $j$, average $\operatorname{Re}L(H,\log p)$ over the middle $n^3$ prime cells, then subtract $\operatorname{Re}L(H,0)=N(H)$. Replace every reading, including the reference, by the finite formula above. For a fixed table of finitely many heights and rows, the approximation can be made simultaneous. The outer selection of a table level and these inner limits have distinct roles. RH gives nonpositive exact excesses at every level, and hence an eventual upper bound with any fixed positive tolerance on every finite table. For the converse, frequent simultaneous passage of the finite table in the nested filter at arbitrarily large levels suffices. If one exact entry exceeded the tolerance, every sufficiently refined arithmetic reading of that entry would exceed it, contradicting frequent passage. Thus the exact tables pass at cofinal levels, giving RH by fixed-prefix detection. In ordinary quantifiers, for arbitrarily large shift indices $\ell$ there are arbitrarily fine meshes $M$, then arbitrarily large degrees $J$, then arbitrarily long integer heads $X$ for which all the entries pass together. Each inner choice can depend on the preceding choices.

**Scope of the limit theorem.** The finite expressions can be evaluated without ζ, its zeros, infinite series or contour integrals. The proof of convergence itself supplies no computable choice of cutoffs for a desired tolerance or certified lower bound for the contour denominator. One favorable reading at one mesh therefore does not certify even that table by this theorem alone. An independent error bound or an eventual inequality is needed. The cofinal arithmetic comparison is open.

[Dirichlet derivatives in mathlib](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/NumberTheory/LSeries/Deriv.lean) · [Taylor expansion in mathlib](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/Analysis/Complex/TaylorSeries.lean) · [Exact four-edge identity](../Analysis/ActualUniformRationalLandau.lean) · [Inclusive prefix](../Analysis/LandauPrimeCountingWindow.lean)
