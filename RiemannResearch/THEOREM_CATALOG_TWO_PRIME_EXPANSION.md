# Removing the expansion hypothesis from page 12

This note uses the [January 1 divergence theorem](https://github.com/Cnoack3/RiemannResearch/commit/842417e91199ddde8ca513d2f1289d917134e315)
and the definitions in [TwoPrimeArithmetic](Analysis/TwoPrimeArithmetic.lean),
[TwoPrimeMellinLaw](Analysis/TwoPrimeMellinLaw.lean) and
[TwoPrimeUnitLimit](Analysis/TwoPrimeUnitLimit.lean).
The proof of (15) has no zero-distribution hypothesis. The transfer below is conditional.

## The uniform expansion (15)

Let $m=|S|\ge1$, $R\ge1$, $R\le u\le2R$, $J=\lceil8R\rceil$ and
$n=\lceil8mRJ\rceil$. For $0\le x\le1$ set $y=x^{1/(mn)}$.
Write $b_j$ for the real part of
$e^{iu\log(3/2)}\binom{iu}{j}16^{-j}$.
Taking real parts of the absolutely convergent binomial series gives

$$
\cos\!\left(u\log\!\left[\tfrac32(1+x/16)\right]\right)
=\sum_{j\ge0} b_j x^j .
$$

Indeed $1+x/16>0$, so the complex power uses the real logarithm there.
For $a_j=\prod_{\ell<j}(2R+\ell)/j!$, the factorwise triangle inequality
gives $|b_j|\le a_j16^{-j}$. The real binomial theorem gives
$\sum_{j\ge0}a_j r^j=(1-r)^{-2R}$ for $0\le r<1$. In particular

$$
\sum_{j\ge0}|b_j|\le (16/15)^{2R}\le e^{2R/15}\le e^{0.27R}.
$$

Apply the same series at $r=1/4$ to get

$$
\sum_{j>J}|b_j x^j|\le4^{-J}(4/3)^{2R}\le e^{-7R}.
$$

Here $\log4\ge1$, $\log(4/3)\le1/3\le1/2$ and $J\ge8R$.

### Chebyshev truncation

Let $Q_h(y)=T_h(2y-1)$ and $w_i=4^{-d}\binom{2d}{i}$.
With $\cos\theta=2y-1$, expanding $\cos^{2d}(\theta/2)$ in complex exponentials and taking real parts gives
$$
y^d=\sum_{i=0}^{2d} w_i Q_{|i-d|}(y),\qquad
P_{n,d}(y)=\sum_{|i-d|\le n}w_i Q_{|i-d|}(y).
$$
The recurrence $Q_{h+2}=(4y-2)Q_{h+1}-Q_h$ is exactly the coefficient recursion in `shiftedPair`.
The initial coefficient norms are $1,3$. By induction the next norm is bounded by
$6\cdot7^{h+1}+7^h=43\cdot7^h\le7^{h+2}$.
Since the weights are nonnegative and sum to one, the coefficient norm of $P_{n,d}$ is at most $7^n$.

For $I\sim\mathrm{Bin}(2d,1/2)$,
$\mathbb E e^{t(I-d)}=\cosh(t/2)^{2d}\le e^{dt^2/4}$.
For $d>0$ use $t=2n/d$ on each of the two tails with opposite signs.
As $|Q_h(y)|\le1$, for $d=mnj$ with $1\le j\le J$ this gives
$$
|y^d-P_{n,d}(y)|\le\Pr(|I-d|>n)
\le2 e^{-n^2/d}\le 2 e^{-8R}.
$$
The last inequality follows from $n/(mj)\ge8RJ/j\ge8R$.
For $j=0$, the constant polynomial is exact.

### Assembly and integration

The coefficient $c_k$ of $y^k$ in $\sum_{j=0}^J b_jP_{n,mnj}(y)$ is precisely
`blockCoeff s R u k`. Hence $\sum_{k=0}^n|c_k|\le e^{0.27R}7^n$.
Using $y^{mnj}=x^j$ and $y^k=x^{k/(mn)}$, including the constant terms, yields

$$
\left|v_u(x)-\sum_{k=0}^n c_k x^{k/(mn)}\right|
\le e^{-7R}+2e^{0.27R-8R}\le3e^{-7R}\le e^{-4R}.
$$

The last step uses $e^{3R}\ge 1+3R$. All functions are continuous on the closed interval, with the zeroth power identically one. Integration against any probability law $P$ thus gives the same bound with the polynomial replaced by
$c_0+\sum_{k=1}^n c_k\int x^{k/(mn)}\,dP(x)$.
This proves both clauses of `ExpansionBound`.

## Conditional page 12 transfer

For every nonempty fixed set of centers and every fixed $0<\tau\le1/m$, the two remaining arithmetic inputs are

- **Open (14), `UnrestrictedLimit`**. As height tends to infinity, the unrestricted pair sum plus the signed diagonal correction differs from the actual fractional moment minus its sine reference by a quantity tending to zero.
- **Open (16), `DiscardBound`**. For each fixed $R\ge1$, eventually in height the absolute change from the unrestricted pair sum to the sum screened by the powers of 2 and 3 is at most $7e^{-2\pi n}$.

At fixed $R$ there are only $n$ positive exponents $k/(mn)$.
Use (14) with tolerance $e^{-2\pi n}$ simultaneously at those exponents, then (16).
Their total weighted error is at most
$8e^{0.27R}7^ne^{-2\pi n}\le e^{-4R}$, since $\log 8,\log 7\le3$, $2\pi\ge6$, and $n\ge8R$.
The constant terms cancel between the two laws. Applying (15) to each costs $2e^{-4R}$ more.
Thus the total is at most $3e^{-4R}$, within the $4e^{-4R}$ allowance of (17).

Under RH and the two arithmetic inputs, (D), the unit limit, and either version of (22) are equivalent. The remaining **open divergence obligation** is that for one family (ordinate or arithmetic), for every nonempty fixed $S$, with $b_j$ its positive sum on the block starting at $2^j$,

$$
\sum_{j\ge1}2^{-j}\log^+\!\frac{1}{b_j+e^{-2^j}}=+\infty.
$$

With this additional input the transfer gives (D), the ordinary sine unit limit, and the joint Laplace law. For the actual-ordinate version alone, RH and its divergence already imply the unit limit without (14) or (16). The arithmetic conclusions still use both comparisons.
