# The primorial correction to the FMZ residual

Assume RH, Dirichlet GRH and ERH. Only the first two are used.
We take the uniform row estimate of *FMZ multi-prime limits*, §25,
as an analytic input. The notation follows *A spectral theory of FMZ
multi-prime limits*, pp. 11–12. All zero labels retain multiplicity.
[PrimorialProjectionRate](PrimorialProjectionRate.lean) proves the
projection approximation and its unscaled sign consequences under Dirichlet
GRH and that pointwise row input. The two-term asymptotic expansion of the
Euler tail below is a paper argument.

## The size and sign of the correction

Let $y=y(X)\to\infty$ and $q=\prod_{p\le y}p\le X^{1/4}$. On $X<n\le2X$
let $b_h(n)=1-\Lambda(n+h)+O(X^{-1/2}\log^3 X)$ for $h=0,2$.
Use the inner product averaged over the $X$ rows. Let $P_q$ take empirical
means on each residue class, $R_q=I-P_q$ and $r_X=\langle R_qb_0,R_qb_2\rangle$.
Write

$$
W_X=X^{-1}\sum_{X<p\le2X,\ p+2\ {\rm prime}}\log p\log(p+2),
\quad S_y=2\prod_{2<p\le y}(1-(p-1)^{-2}),\quad C=2C_2=S_\infty.
$$

Then uniformly over these choices of $y$,

$$
r_X+C=W_X-\frac{C}{y\log y}
\left(1-\frac1{\log y}+O((\log y)^{-2})\right).
$$

In particular $\liminf y\log y\,(r_X+C)\ge -C$. This bound uses no
positive lower bound on the number of prime pairs.

## Projection

Set $F_q(n)=q\,1_{(n,q)=1}/\varphi(q)$. GRH for progressions gives
$P_qb_h(n)=1-F_q(n+h)+O(qX^{-1/2}\log^3 X)$ uniformly. Indeed the
Mangoldt sums in a reduced class have error $O(\sqrt X\log^2(qX))$,
and a nonreduced class receives only powers of primes dividing $q$.
Divide by $X/q+O(1)$ rows. The complete-period means of $F_q$ and its
translate are one. The product has mean $S_y$ since at 2 one residue is
forbidden and at every odd prime two are forbidden. For each of these
nonnegative periodic functions the incomplete-period error is bounded
by its period mean times $q/X$. Thus bounded first moments control the
linear errors, and the product of errors is smaller. We obtain
$\langle P_qb_0,P_qb_2\rangle=S_y-1+O(qX^{-1/2}\log^3 X)$.

The prime number theorem gives $\langle b_0,b_2\rangle=W_X-1+
O(X^{-1/2}\log^3 X)$, counting $O(\sqrt X\log X)$ proper powers
with weight at most $O(\log^2 X)$ per row. Orthogonality now gives

$$
|r_X-(W_X-S_y)|\ll qX^{-1/2}\log^3 X.
$$

## Euler tail

Taking logarithms of the convergent product gives

$$
\log(S_y/C)=\sum_{p>y}p^{-2}+O(y^{-2}).
$$

Use $\pi(t)=\operatorname{Li}(t)+O(\sqrt t\log t)$ under RH and
Stieltjes integration by parts against $t^{-2}$. Both endpoint and
integrated errors are $O(y^{-3/2}\log y)$. Consequently

$$
\sum_{p>y}p^{-2}=\int_y^\infty\frac{dt}{t^2\log t}
 +O(y^{-3/2}\log y)
=\frac{1}{y\log y}\left(1-\frac1{\log y}+O((\log y)^{-2})\right).
$$

The second equality follows by integrating twice by parts.
Exponentiating via $S_y-C=C(\exp(\log(S_y/C))-1)$ preserves the
stated precision. Since $\log q=\vartheta(y)\sim y$, we have
$y=O(\log X)$ and the projection error is $o(1/(y\log^3 y))$.
For the largest primorial at most $X^{1/4}$ with $y$ its largest prime,
the next prime is asymptotic to $y$, giving $y\sim(\log X)/4$.
The leading correction in the residual is then $-8C_2/(\log X\log\log X)$.

## Why strictness remains open

The correction is negative. In a block with $W_X=0$,
$y\log y\,(r_X+C)\to -C$ along any such unbounded subsequence.
A crossing $r_X>-C$ on unbounded blocks already forces at least
$(C-o(1))X/(y\log y\log^2 X)$ twin pairs there. This is weaker than
a fixed positive margin but substantially stronger than mere infinitude. More precisely,

$$
\limsup r_X>-C\quad\Longleftrightarrow\quad
\limsup W_X>0\quad\Longleftrightarrow\quad
\limsup\frac{\#\{X<p\le 2X:p+2\ {\rm prime}\}}{X/\log^2 X}>0 .
$$

The final equivalence uses the uniform ratio of the two log weights to
$\log^2 X$. Even infinitude of twins alone would not supply this
quantitative lower bound. Changing the growth rate of the primorial
within the stated range changes only a vanishing term.

## Sources

- A.-M. Ernvall-Hytönen and N. Palojärvi, [GRH progression estimates](https://arxiv.org/abs/2003.01925).
- L. Schoenfeld, *Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*,
  Math. Comp. 30 (1976), 337–360, for the RH prime counting error.
