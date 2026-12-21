# Counting distinct zeta ordinates from Hankel determinants

The hypothesis in this note is RH. No input on simplicity, GUE, GRH or Dedekind zeta functions is required. The arithmetic data are real readings of the full completed zeta function to the right of $s=2$. The count is upper inclusive. This continues *The squarefree xi product from prime-power moments*, pages 1–2, with the same normalization.

## The exact count, formalized

Set $c=9/4$, $s(u)=1/2+\sqrt{c+u}$ and $x(y)=(c+y^2)^{-1}$. Starting from
$$
 B_0(u)=\frac{\xi'}{\xi}(s(u))\frac1{2\sqrt{c+u}},
 \quad b_k=B_k(0+),\qquad B_{k+1}(u)=\frac{b_k-B_k(u)}u,
$$
one obtains the Hankel moments without differentiating at the endpoint. Indeed the logarithmic derivative uses the digamma term, two rational terms and $-\sum_{n\ge2}\Lambda(n)n^{-s(u)}$ by the Euler product. The series is absolutely convergent. The Lean input is the xi reading itself. The prime evaluation here is its standard analytic interpretation.

For distinct positive ordinates $\gamma$ of order $m_\gamma$ the kernel identity gives
$$
 B_k(u)=\sum_{\gamma>0}\frac{m_\gamma x(\gamma)^{k+1}}{1+u x(\gamma)}.
$$
The terms at zero are summable by domination by the $k=0$ sum. This proves the recurrence and the limit by induction. In particular these $b_k$ agree with the signed Taylor coefficients of the earlier note.

For any polynomial $p$ write $L_b(p)=\sum_i [X^i]p\, b_i$. Let $t=x(T)$. For each $k$ and $n$ approximate
$$
 f_{k,n}(x)=
 \frac{x^k}{\max(t,x)}\max(0,\min(1,1+n(x-t)))
$$
uniformly on $[0,1]$ by a polynomial $p_{k,n}$ to within $1/(n+1)$. The resulting limit is independent of the approximants. Dominated convergence gives
$$
 U_k(T):=\lim_n L_b(p_{k,n})=\sum_{0<\gamma\le T} m_\gamma x(\gamma)^k .
$$
The ramp is one at $t$, which is important when $T$ equals an ordinate. Only the left-hand definition is required to construct the sequence.

For $G_r(T)=(U_{i+j}(T))_{0\le i,j<r}$, the count is exactly
$$
 \boxed{N_d(T)=\max\{r:\det G_r(T)\ne 0\}} .
$$
Indeed the rectangular factorization $G_r=V_r^\top\operatorname{diag}(m_\gamma)V_r$ has one row of powers per distinct node. At the number of nodes the determinant is the squared Vandermonde times the product of the multiplicities. Above it the rank is too small. The empty determinant is one. No test for vanishing of a floating-point determinant is justified by this argument.

## The exact correction, formalized

Write $d_b(T)$ for that maximum and $E_b(T)=U_0(T)-d_b(T)$. Both quantities are functions of the arithmetic moments. The identity
$$
 E_b(T)=\sum_{0<\gamma\le T}(m_\gamma-1)
$$
makes the correction nonnegative, integral and nondecreasing. Let $G$ be the project's smooth gamma count and $S_0$ the all-copy discrepancy from [ActualZeroDiscrepancy](Analysis/ActualZeroDiscrepancy.lean). Then
$$
 N_d(T)=G(T)+S_0(T)-E_b(T),\qquad |S_0(T)|\le C(1+\log(T+4)).
$$
Between two good heights $1\le A<B$, the difference $S_0(B)-S_0(A)$ is exactly the imaginary part of the folded zeta logarithmic derivative integral divided by $\pi$. The dyadic version proved here is
$$
 d_b(2T)-d_b(T)=\frac{T}{2\pi}\left(\log\frac T{2\pi}+2\log 2-1\right)
  -\left(E_b(2T)-E_b(T)\right)+O(\log T).
$$
The count construction is independent of the classical counting theorem. The bounds in these two displays transfer the existing all-copy estimates. They do not bound the correction by $O(\log T)$.

## Reading the correction without the count or its rank

For $0<x\le 1$ set
$$
 P_n(x)=L_b\big((1-(X-x)^2)^n\big),\qquad
 J_b(x)=\frac1x\lim_{n\to\infty}P_n(x).
$$
These probes use the first $2n+1$ entries of the original Hankel sequence. On $[0,1]$ the base lies in $[0,1]$, attaining one precisely at $X=x$. Hence $P_n(x)$ decreases and dominated convergence shows that its limit is the mass of the singleton $\{x\}$ under $\sum m_\gamma x(\gamma)\delta_{x(\gamma)}$. Consequently
$$
 \mathcal C_b(T)=\sum_{x\in[x(T),1]}[J_b(x)-1]_+ = E_b(T).
$$
The sum over real $x$ has finite support. This definition does not use $N$, $N_d$, a prior list of ordinates or the rank of any matrix. It can replace $E_b$ throughout the formulas above.

At fixed $T$ all the following are equivalent under RH.

* Every positive zero through $T$ is simple.
* The determinant at the integer size $U_0(T)$ is nonzero.
* Some finite $n$ satisfies $P_n(x)<2x$ on the entire interval $[x(T),1]$.

In the last test, a multiple zero obstructs every $n$ at its own node. Conversely, if all those zeros are simple, the pointwise limit is at most $x$. The sets where $P_n(x)<2x$ are increasing and open in the interval. Compactness supplies a single $n$. This direction gives existence but no effective rate uniform in $T$. A strict test is stable under sufficiently small moment errors for fixed $n,T$.

The checked finite application uses the existing RH proof through $22.4961$ and the fact that this cutoff has two copies. It gives $\det G_2(22.4961)\ne0$ and existence of a passing polynomial degree there. It does not extend the known verification height.

## A direct phase formula from the original determinants (paper argument)

This alternative does not invoke a prior Riemann–von Mangoldt formula. Put $a=3/2$, $c=a^2$, $X(q)=\xi(1/2+q)$ and let $R$ denote the normalized product over distinct positive ordinates. With $H_r=(b_{i+j})$ and $K_r=(b_{i+j+1})$ use
$$
 R_r(q)=\frac{\det(H_r+(q^2-c)K_r)}{\det(H_r-cK_r)}.
$$
For clarity, multiplication by $x$ in $L^2(\sum m_\gamma x(\gamma)\delta_{x(\gamma)})$ has one eigenvalue per distinct node. Its compressions to polynomials of degree below $r$ have matrices $H_r^{-1}K_r$. By min–max and polynomial density the decreasing eigenvalues, padded with zeros, increase coordinatewise to the decreasing nodes. Since $\sum\gamma^{-2}<\infty$, the products converge locally uniformly to $R(q)=\prod_{\gamma>0}(1+q^2/\gamma^2)$. Their derivatives converge too.

Use continuous arguments from the positive real axis, never the principal argument of a whole determinant. At $q=a+iT$ define
$$
 L_F(T)=\frac{\arg F(q)-a\Im (F'/F)(q)}{\pi},\quad
 h(u)=\frac{\arctan(u/a)+au/(a^2+u^2)}{\pi},\quad
 W(T,y)=h(T-y)+h(T+y).
$$
Factoring a single quadratic gives its contribution $W(T,y)$. The derivative $h'(u)=2a^3/(\pi(a^2+u^2)^2)$ is even and decreases on the positive axis. Thus for $T,y>0$, $W$ lies in $(0,1)$, increases to one with $T$, and decreases with $y$. This proves $L_{R_r}\uparrow L_R$. All series converge for fixed $T$ by the same derivative bound on the tails.

For $u\ge0$,
$$
 0\le \tfrac12-h(u)\le\frac{a^2}{2(a^2+u^2)}.
$$
Indeed with $v=u/a$ the upper bound minus the middle expression vanishes at zero and infinity and has derivative $(2/\pi-v)/(1+v^2)^2$. Oddness gives the negative half. Including a node at $T$ costs at most the same half unit. Summing over the factors proves
$$
 N_d(T)=L_R(T)+e_d(T),\qquad
 |e_d(T)|\le\frac a2\Re(R'/R)(q)
 \le\frac a2\Re(X'/X)(q).
$$
There is also an exact right-limit prescription. For $\epsilon>0$ take the limit in $r$ first in $\arg R_r(\epsilon+iU)/\pi$, then send $\epsilon$ to zero at a non-ordinate $U$, and finally take $U\downarrow T$. This counts the upper endpoint. For fixed $U$ the paired arguments on $y>2U+2$ are $O_U(y^{-2})$ uniformly for $0<\epsilon\le1$, so dominated convergence applies. A boundary argument at $T$ itself would give half the jump.

Writing $B(T)=L_X(T)-L_R(T)$ and expanding $X$ on $s=2+iT$ by Stirling gives
$$
 \boxed{N_d(T)=\frac{T}{2\pi}\left(\log\frac{T}{2\pi}-1\right)+\frac78
 +\frac1\pi\Im\left(\log\zeta(s)-a\frac{\zeta'}{\zeta}(s)\right)
 - B(T)+e_d(T)+O(T^{-1}) .}
$$
The polynomial $s(s-1)$ contributes $1+O(T^{-1})$ to the phase divided by $\pi$, the gamma phase contributes $1/4$ in addition to the main term, and its differentiated correction contributes $-a/4=-3/8$. The Euler logarithm is taken by its absolutely convergent series. The envelope for $e_d$ is $(3/8)\log(T/(2\pi))+O(1)$. Neither $B(T)$ nor the sharp correction $\mathcal C_b(T)$ is hidden in this error.

## What would exclude every multiple zero?

The finite determinant phase gives a second strict test. For any $H,T>0$,
$$
 W(T,H)\mathcal C_b(H)\le B(T)
 =\sum_{\gamma>0}(m_\gamma-1)W(T,\gamma)
 \le L_X(T)-L_{R_r}(T).
$$
Thus a finite right side below $W(T,H)$ proves simplicity through $H$. Equivalently, cofinally in $T$ it suffices that some finite $r$ gives $L_X(T)-L_{R_r}(T)<1/2$. Each fixed extra copy eventually contributes more than $1/2$. Conversely, under simplicity the finite right sides tend to zero for each $T$.

There is a concrete obstruction to a naive estimate for the polynomial test. For $n\ge1$ divide $[x(T),x(T/2)]$ into at most $1+6\sqrt n/T^2$ subintervals of length at most $1/(2\sqrt n)$, assigning endpoints only once. If a subinterval has three copies, take $x$ equal to their smallest node. Bernoulli's inequality gives a contribution at least $3x(1-1/(4n))^n\ge9x/4>2x$. Hence a successful test requires
$$
 N(T)-N(T/2)\le 2+12\sqrt n/T^2,\qquad
 n\ \ge\ (1+o(1))\frac{T^6\log^2 T}{2304\pi^2}.
$$
Here the last estimate uses the classical all-copy dyadic theorem, with main term $T\log T/(4\pi)$. The constant applies to this specific polynomial family. For large enough $T$ the case $n=0$ fails already at $x(T)$ since $b_0>0$. This lower bound on the required degree gives no sufficient rate. Very close distinct nodes may require much larger degrees.

**Open.** Establish the strict polynomial bound at unbounded heights, or the finite phase inequality on a cofinal sequence. In particular a bound of order $\log T$ on excess would still allow a fixed double pair. None of the identities establishes simplicity, a density-one result or an asymptotic with the classical leading term for the distinct count. At the earlier Poisson scale the same cofinal condition is equivalent to the margin with any fixed coefficient above $1/48$.

## Sources and verification boundary

* [HankelWindow](Analysis/HankelWindow.lean), [HankelDistinctCount](Analysis/HankelDistinctCount.lean) and [HankelMultiplicity](Analysis/HankelMultiplicity.lean) contain the moment recovery, determinant formulas, count bounds, localization and simplicity equivalences. The phase estimate, Stirling calculation and degree obstruction are paper arguments.
* For the analytic normalizations see [NIST DLMF 25.4](https://dlmf.nist.gov/25.4), [5.11](https://dlmf.nist.gov/5.11) and [27.4](https://dlmf.nist.gov/27.4). For the classical all-copy counting formula see Brent, Platt and Trudgian, [Accurate estimation of sums over zeros of the Riemann zeta-function](https://maths-people.anu.edu.au/~brent/pd/rpb276-MC-preprint.pdf), equations (5)–(7). We use right limits at jumps here.
* [Voros, Zeta functions for the Riemann zeros](https://doi.org/10.5802/aif.1955), equations (28)–(32), supports the paired product convention. The earlier [companion estimate](THEOREM_CATALOG_COMPANION_MASS_20261221.md) explains the coefficient $1/48$.
