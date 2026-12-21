# What happens to balanced semiprimes?

Use the [signed divisor normalization](FMZDivisorBand.md). Write $L=\log X$,
$h=2j$ with $1\le j\le L^3$, $X<p\le 2X+2-h$, and $m=p+h=rs$ with
$r\le s$ prime. The shift-two coefficient is positive and all the
competing coefficients are nonpositive.

## A vanishing central range

For any $0\le H\le L/2$ restrict to $\log(s/r)\le H$.
Then $r\ge X^{1/4}$ and $s\le 2X^{3/4}$ for large $X$.
The band weight is zero. At both short cutoffs only the divisor one
contributes, so $F(m)=\log m$. Thus for distinct factors
$(1-W)U=-\log m$. On a square it is $-\log r$.
In particular, distinct factors give **the same sign** at shift two.
There is no cancellation between the two proper prime divisors here.

Let $B_X(H)$ denote this portion of $R_X$, with the original signed
weights. We have the unconditional paper bound
$$
 |B_X(H)|\ll (1+H)/L .
$$
The proof actually bounds the sum of absolute contributions.

Fix $r$ and put $N=\lceil 3X/r\rceil$. Sieve the possible $s\le N$
for primality of both $s$ and $rs-h$. For each prime $\ell\le X^{1/8}$
the forbidden classes are $0,h/r\bmod\ell$ since both primes exceed
the cutoff and $r$ is invertible there. They coincide exactly at primes
dividing $h$. Give larger sieve primes zero forbidden classes.
By [Tao and Teräväinen, Lemma 3.2](https://arxiv.org/pdf/2109.06291#page=12)
and Mertens' product theorem the count is
$$
 \ll N \prod_{\ell\le X^{1/8}}\left(1-\frac{2-{\bf1}_{\ell\mid h}}{\ell}\right)
 \ll \frac{X}{rL^2}g(j),
 \quad g(j)=\prod_{\ell\mid j,\ \ell>2}\frac{\ell-1}{\ell-2}.
$$
Indeed $2\mid h$ and $1-2/\ell\le(1-1/\ell)^2$ for odd primes.
The possible smaller factors lie in
$[\sqrt X e^{-H/2},\sqrt{3X}]$, a union of at most $O(1+H)$ dyadic
intervals. In each, Chebyshev's prime bound gives reciprocal mass
$O(1/L)$. Thus there are $O(Xg(j)(1+H)/L^3)$ starts at this shift.
The two logarithms cost $O(L^2)$, the normalization divides by $SX$,
and $\sum |c_j|g(j)=a+D<\infty$. This proves the bound uniformly in
$H$ and handles the entire moving filter.

In particular for $H=o(L)$ (for instance $\sqrt L$) removing all these
rows leaves the limsup unchanged. A fixed power range $H=\delta L$
costs $O(\delta)+o(1)$, which need not vanish for fixed $\delta>0$.

## Formal result and its scope

[FMZBalancedPartners.lean](FMZBalancedPartners.lean) proves a qualitative
version using only fixed progressions. For each fixed positive shift $h$,
let $r$ and $s$ be primes in $(Y,2Y]$ and $(Z,2Z]$ respectively with
$Y=Y(Z)\to\infty$. Retain only $rs-h>Z$ prime. Then
$$
 \frac{\log Y\log Z}{YZ}\sum_{r,s} w_Z(r,s)\longrightarrow0
$$
for arbitrary uniformly bounded signed weights. The inner sieve works
even for a prime multiplier chosen to maximize the row at each scale.
Its centered residue indicators have zero limiting cross covariance
at distinct fixed sieve primes. This cancellation is independent of
any twin lower bound. The sum over the sieve primes has variance at most
its total expected hit count in the limit. Having no hits then costs
at most the reciprocal of that count, which can be made arbitrarily small.

The theorem **competing** also sums the competing weights against any
quantities bounded by the unsigned rectangle masses, using dominated
convergence. For fixed factor ratio, finitely many such boxes suffice
on the paper argument. Take $Z=\lfloor c\sqrt X\rfloor$ with a sufficiently
small fixed $c>0$, and cover both factors by successive doublings, assigning
boundaries once. Equivalently use the uniform inner row estimate along
these scales. The bounded weight absorbs the product of logarithms divided
by $L^2$, the block restriction and the ordering. The growing factor range and explicit rate use the quantitative paper argument above.

## Remaining problem

Write $R_X^{\rm out}=R_X-B_X(\sqrt L)$. It still suffices to prove
$\limsup R_X^{\rm out}\ge-1.3889628$ along dyadic blocks. In particular
the fixed-power region $X^{1/3}<r< X^{1/2}e^{-\sqrt L/2}$
is not controlled to little-oh here. Nor do the estimates give a
lower bound for the remaining composite configurations. The conditional
minor-arc floor and the numerical gap are unchanged.
