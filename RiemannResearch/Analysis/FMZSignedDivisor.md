# A signed sum over proper divisors for the wider filter

Use the [arc normalization](FMZArcMargin.md) at width $19/100$. Write
$c_1=a$ and $c_j=-\ell_j$ for odd $j\ge5$, with other coefficients zero.
Let $L=\log X$, $H=\lfloor L^3\rfloor$, and fix $0<\alpha<\beta<1/2$.
Set $A=\alpha L$, $B=\beta L$. Define
$$
T_u(m)=\sum_{d\mid m}\mu(d)(u-\log d)_+,\qquad
F(m)=T_B(m)+\frac{\log m-B}{B-A}(T_B(m)-T_A(m)).
$$

## Revised numerical benchmark

[FMZPairedArcTail](FMZPairedArcTail.lean) uses
$\sin^4 x+\sin^4(x+2t)\le1.031$ for $t=19\pi/100$.
For $u=105+4i$ one has $(u-1.9)(u+2.1)\ge u^2$.
Telescoping with that offset over 100000 pairs saves at least
$0.00231$ against the original loss. This gives $D<0.04393$ and
$a-D>0.73881$. Under the upper-sieve and major-arc hypotheses of
**paired_every_block**, the eventual floor is $-0.89304$.
The remaining distance to the sufficient threshold is $0.15654$.
By **wider_twin_price** that threshold would force $b_1>0.00293$
on arbitrarily late blocks. The numerical gain comes from the tail
estimate alone.

## Exact finite cancellation

For $t=\log m\ge B$ and $m>1$, Möbius inversion gives
$$
\Lambda(m)-F(m)=U(m)=
\sum_{\substack{d\mid m,\ d<m\\d>X^\alpha}}\mu(d)
\begin{cases}
(t-B)(\log d-A)/(B-A)& d\le X^\beta,\\
\log(m/d)&d>X^\beta .
\end{cases}
$$
Indeed the extrapolation agrees exactly with $t-\log d$ for every
$d\le X^\alpha$. The self-divisor contributes zero. Both pieces have
nonnegative weights, so the signs are exactly the Möbius and filter signs.
In particular the residual is zero on prime partners. The Lean module
[FMZSignedDivisor](FMZSignedDivisor.lean) proves the kernel formulas,
support, prime vanishing, decomposition, signed finite sum, finite summation-by-parts bound and transfer
with vanishing error. The following asymptotics are paper arguments.

## Why the short sums cancel independently

Put $I=(X,2X+2]$. For $1\le j\le H$ sum only over primes $p\in I$
with $m=p+2j\in I$. For either $u=A,B$,
$$
\sum_p (\log p) T_u(p+2j)=SXg(j)+o(X)
$$
uniformly in these shifts. Apply [Goldston and Yıldırım, Theorems 1.1
and 1.3](https://emis.de/ft/19680#page=8) with $k=r=2$, shifts $(2j,0)$,
exponents $(1,1)$, $R=e^u$ and level of distribution $1/2$.
Here $R^2=o(X)$, the shifts are polylogarithmic, and the errors in
(1.31) are $o(X)$ by choosing the logarithmic saving large enough.
Subtract the formulas at the two endpoints, using the same $R$.
Removing higher powers from the starting variable costs $o(X)$ by
$|T_u(n)|\le u\tau(n)\ll_\epsilon X^\epsilon$ and the elementary
$O(\sqrt X\log X)$ count of powers. The same estimates hold for every
partial interval from $X$ to $Y\le2X+2$, with main term $Sg(j)(Y-X)$
before imposing the upper endpoint on the partner.

Consequently the difference $T_B-T_A$ has partial sums weighted by
$\log p$ uniformly $o(X)$. The multiplier $(\log(p+2j)-B)/(B-A)$
is bounded with bounded total variation, so summation by parts gives
the same main term for $F$. This uses no lower bound on twin counts.
It works, for example, with $\alpha=0.48$ and $\beta=0.49$.

## Remaining estimate

With $M_X=J(\mathbb T\setminus\mathfrak A)/S$ one obtains
$$
M_X=\frac1{SX}\sum_{j\le H}c_j
 \sum_{p}(\log p)\,U(p+2j)+o(1).
$$
Indeed the normalized model sum tends to $a-D$ by absolute summability.
In the full Mangoldt term, higher powers at the partner cost
$O(X^{-1/2}L^3)$ per shift after normalization. On prime pairs replacing
$\log p\log m$ by $L^2$ has relative error $O(1/L)$ and the normalized
absolute weighted pair count is bounded by the upper sieve in the arc
note. The discarded prime-pair tail is $O(L^2/H)$ even by trivial counting.
No uniform bound on the absolute divisor residual beyond $H$ is needed.

Thus the open target is a limsup of at least $-0.7365$ for this **single
signed proper-divisor sum**. A bound for each short model does not give
this. For example, if $m=qr$ for distinct primes both above $X^\beta$,
then $U(m)=-\log m$. The large negative contribution at shift two
cannot simply be dropped. The transformation is unconditional and also
applies under RH via the signed ordinate transfer in the arc note.
