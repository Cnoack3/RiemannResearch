# Harmonic error and the signed shift-two test

The exact identities and the finite estimates are in
[ShiftedGramLeakage](Analysis/ShiftedGramLeakage.lean),
[ShiftedGramCancellation](Analysis/ShiftedGramCancellation.lean) and
[ShiftedGramContour](Analysis/ShiftedGramContour.lean).
The asymmetric spacing, sieve and growing-modulus rates below are paper
deductions. The signed lower bound at the end remains open.

## 1. The two diagonals

Let $I_T$ index positive zero occurrences through height $T$, with their
analytic multiplicities. Put $N=|I_T|$ and
$A(u)=\sum_{i\in I_T}\cos(\gamma_i u)$. Write

$$
O(u)=\sum_{i\ne j}\bigl(\cos((\gamma_i-\gamma_j)u)+
                            \cos((\gamma_i+\gamma_j)u)\bigr).
$$

The sum is ordered. Removing the identical label costs $N+A(2u)$, since
$2\cos^2 v=1+\cos(2v)$. Thus

$$
R(u):=O(u)+N=2A(u)^2-A(2u),\qquad R(0)=2N^2-N.
$$

A tie of order $r$ keeps $r(r-1)$ ordered off-diagonal terms at difference
zero. Separately, the integer-site diagonal $b=a$ contributes $R(0)$ once
if it belongs to the column set. Neither operation assumes simplicity.

## 2. Sum the frequency cost before taking a maximum

Let $S=Q\setminus\{a\}$, $m=|S|$, $0<a,b\le Y$ integers, and
$u_b=|\log a-\log b|$. Let $w\ge1$ be an integer and suppose all columns
lie in the residue class of $a$ modulo $w$. Use $w=1$ for arbitrary sites.
Write $\ell,r$ for the numbers of sites in $S$ on the left and right.
The $j$-th nearest on either side has distance $d_b=|b-a|\ge wj$.
The mean value bound $d_b\le Yu_b$ gives

$$
\sum_{b\in S}\frac1{2u_b}
 \le \frac{Y}{2w}(H_\ell+H_r)
 \le \frac{Y}{2w}(H_{\lfloor m/2\rfloor}+H_{\lceil m/2\rceil})
 \le \frac{Y}{w}H_m .
$$

Here $H_m=\sum_{j=1}^m j^{-1}$. Balancing the two indices maximizes their
sum of harmonic numbers because the increments decrease. Similarly,
$\sum_S d_b^{-2}\le 2w^{-2}\sum_{j=1}^m j^{-2}\le4/w^2$.
The formal proof uses two injections into the nonnegative indices, then
bounds each decreasing sum by its initial segment. For $m=0$ both sums
vanish. The uniform square bound can be replaced by zero in that case.

Under RH take $T\ge9$, $L=\log(T+3)$, $u_b\le1/8$. On $S$ we have
$0<2u_b\le1/4$, including the top endpoint. The short-trace theorem gives

$$
\begin{aligned}
\sum_S |A(2u_b)|&\le B_w(m):=m(DL^2+2)+\frac{DLY}{w}H_m,\\
\sum_S A(u_b)^2&\le E_w(m):=2m(CL^2+2)^2+8(CLY/w)^2,\\
\sum_S |R(u_b)|&\le 2 E_w(m)+B_w(m).
\end{aligned}
$$

The constants are uniform in $w,T,Y,Q,a$. In the last step only, apply
the triangle inequality to $2A(u)^2-A(2u)$. The old square estimate still
works with $|Q|$ instead of $m$. The doubled trace at $w=1$ now costs
$m(DL^2+2)+DLYH_m$.

## 3. Extra spacing for ordinary primes

For an odd prime $p$ and $a=p+2$, every odd prime partner already lies in
the correct class modulo two. Excluding $b=p$ keeps every match and removes
the first possible site on the left. Consequently

$$
\sum_S \frac1{2u_b}\le \frac Y4(H_{\ell+1}-1+H_r).
$$

When only prime partners are used, $b=2$ is outside the band for $a\ge4$.
For starts $p>3$, every twin has $p\equiv5\bmod6$ and $b\equiv1\bmod6$.
Filtering to those two classes preserves all twins and permits $w=6$.
For arbitrary positive $w$ the row-dependent restriction $b\equiv p+2\bmod w$
also keeps all matches, without requiring estimates for primes in
progressions with growing modulus. It changes the unmatched signed sum.

There is a further saving for unfiltered prime columns. For real $t>1$
let $F(t)=|\{b\in S:d_b\le t\}|$. Montgomery and Vaughan,
[The large sieve, Theorem 2, (1.12)](https://doi.org/10.1112/S0025579300004708),
bound the number of primes in a left-open interval of length $t$ starting
above zero by $2t/\log t$. Apply this to the right of $a$ and to an
interval starting at $\max(1,a-\lfloor t\rfloor-1)$ on the left.
Thus $F(t)\le4t/\log t$. Also $F(t)\le m$, and for odd sites $F(t)\le t$
with $F(t)=0$ for $t<2$. Integrate the exact finite identity
$\sum_S d_b^{-1}=\int_0^\infty F(t)t^{-2}\,dt$. Splitting at $e^4$ and
$U=\max(e^4,m)$ gives

$$
\sum_S\frac1{2u_b}\le
\frac Y2\left(4-\log 2+4\log\frac{\log U}{4}+\frac mU\right).
$$

For small $m$ take the minimum with the harmonic estimate, which is exact
at zero. The uniform prime cost is $O(Y(1+\log\log(m+3)))$. This refinement
affects only the inverse-frequency term.

## 4. A signed observable at linear height

Let $X$ tend to infinity through the integers. Take $P_X$ to be the primes
in $(X,2X]$. In row $p$ let $Q_{p,w}$ be the primes in $(X+1,2X+2]$
satisfying the closed band and congruence filters of Section 2 with $a=p+2$.
Take $Y=2X+2$, $m_p=|Q_{p,w}\setminus\{p+2\}|$, and let
$C_X=\#\{p\in P_X:p+2\text{ prime}\}$. Even the last possible partner
is inside the contour. A match always passes both filters.

By [linear_height](Analysis/MellinContourMask.lean), under RH one fixed
$K\ge1$ resolves the window at $T=K(X+1)$ for every sufficiently large
$X$. Use any positive lower contour cutoff with empty zero cutoff. The
normalized reading is $A(u_b)/N$ by evenness. At a match it equals one
and at all other sites its absolute value is at most $1/2$.
[dyadic_exact](Analysis/MellinMaskDiagonal.lean) identifies the clipped
contour count with $C_X$.

Define a signed sum that does not test for equal sites in its summand,

$$
V_{X,w}=\sum_{p\in P_X}\sum_{b\in Q_{p,w}}
\left[R(u_b)-2\min\{ A(u_b)^2,N^2/4\}\right],
\qquad M=\frac32N^2-N .
$$

The cap leaves $M$ at a match. At an unmatched site the square cancels
exactly, even when the normalized reading has magnitude $1/2$. Hence

$$
V_{X,w}=M C_X-\sum_p\sum_{b\in Q_{p,w}\setminus\{p+2\}}A(2u_b),
\qquad |V_{X,w}-M C_X|\le B_X:=\sum_p B_w(m_p).
$$

For $w=1$, $m_p\le X+1$, $H_{m_p}\le1+\log(X+2)$,
$|P_X|\ll X/\log X$, $N\asymp X\log X$. Thus $B_X=O(X^2\log X)=o(M)$.
The formal half-unit argument only needs $|P_X|=o(X)$ and the corresponding
zero-count lower bound. With the short-interval sieve and $m_p\ll X/\log X$
the paper estimate improves to $B_X\ll X^2(1+\log\log X)$.

## 5. A second test without the cap

Let $U_{X,w}$ be the sum of $R(u_b)$ on the same pairs. The exact identity is

$$
U_{X,w}=(2N^2-N) C_X+
2\sum_{p,b\ne p+2}A(u_b)^2-\sum_{p,b\ne p+2}A(2u_b).
$$

The two sums use the filtered supports. Their combined absolute cost is
at most $\sum_p(2E_w(m_p)+B_w(m_p))$. For $1\le w\le X$,
$m_p\le 1+X/w$ by spacing alone, so

$$
\left|\frac{U_{X,w}}{2N^2-N}-C_X\right|
\ll \frac{\log X}{w}+\frac{X}{w^2\log X}+\frac{1}{w\log X}.
$$

Choosing $w=\lceil\sqrt X\rceil$ gives $o(1)$ absolute error while allowing
order $\sqrt X$ potential sites per row. The same deduction from the
unfiltered square bound at $w=1$ would leave a term of order $X/\log X$.

## 6. The outstanding sign

For all sufficiently large $X$ with $w=1$, $B_X<M/2$. The following tests
are then equivalent by integrality,

$$
C_X>0\quad\Longleftrightarrow\quad V_{X,1}>B_X
\quad\Longleftrightarrow\quad V_{X,1}>M/2.
$$

In particular a strict positive value of $V_{X,1}$ alone need not suffice.
One must independently exceed the error on arbitrarily large windows.
Equivalently, $\limsup_X V_{X,1}/N^2>0$ would prove twin-prime infinitude.
For the second observable one can use $U_{X,\lceil\sqrt X\rceil}>(2N^2-N)/2$
on arbitrarily large windows. In divisor-mask language the same one-pair
margin is $\mathrm{diagonal}-\mathrm{compositeLoss}\ge(\log X)/X$ for
a normalized mask supported through $X$ with coefficient one at $1$,
by the repository's prime balance.

Positive counts at unbounded starts are equivalent to infinitely many
twins, since a large twin start $p$ is in the block with $X=p-1$.
If the counts themselves must be unbounded, the stronger test is
$\limsup_X V_{X,1}/N^2=+\infty$. No absolute upper estimate above proves
either signed lower bound.
