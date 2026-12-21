# A positive divisor band and a growing roughness restriction

Use [the FMZ divisor normalization](FMZSignedDivisor.md), including the
gap-two singular series $S$, filter gain $a$ and penalty $D$. This note
concerns the decomposition of the signed sum. It does not give a lower
bound on its complementary component.

## A result on individual partners checked in Lean

Write $m=p+h$, $A\le B$, and $U(m)=\Lambda(m)-F(m)$ as in that note.
Suppose $1<u\mid m$, $\log u\le A$, and every divisor of $m$ up to
$e^B$ divides $u$. At either cutoff $s=A,B$ the short sum is exactly
$\sum_{d\mid u}\mu(d)(s-\log d)=\Lambda(u)$. Thus
$$
 U(m)=\Lambda(m)-\Lambda(u)\in[-\Lambda(u),0].
$$
If $u$ has two distinct prime factors, this is zero, with no bound on
the number of factors of $m/u$. If $u$ is a power of a prime $r$, the
only possible nonzero value is $-\log r$.

[FMZDivisorPeel](FMZDivisorPeel.lean) additionally treats the union of these
rows with $\Lambda(u)\le\log(K+1)$. For fixed $K$ and $B(X)\to\infty$,
their normalized contribution tends to zero, even for a moving prefix of
all competing modes. Indeed a nonzero row avoids every fixed finite set of
prime factors above $K+1$ eventually. The second-moment sieve on the prime
starts gives vanishing support mass. The bounded amplitude then suffices.
**moving_peel** allows some $K(X)\to\infty$ by diagonal selection, without
an explicit rate. These theorems do not require RH.

## A different split with a positive contribution (paper proof)

Put $L=\log X$, $A=.01L$, $B=.10L$, and use
$$
 Q=\{q\text{ prime}: X^{.011}<q\le X^{.099}\},\qquad
 W(m)=\frac{\sum_{q\in Q,\ q\mid m}\log q}{\log m}.
$$
We have $0\le W\le1$ and $W=0$ on prime partners in the window. For
$h=2j$, $j\le L^3$, sum over primes $X<p\le2X+2-h$. The claim is
$$
 \frac1X\sum_p\log p\,W(p+h) U(p+h)=.88\, Sg(j)+o(1)
$$
uniformly for these shifts, where $g(j)=\prod_{r\mid j,r>2}(r-1)/(r-2)$.
Consequently the signed combination with coefficients $a,-\ell_j$, divided
by $S$, tends to $.88(a-D)>.6501528$. Only absolute summability of the
coefficients and convergence of the limiting penalty are needed here.

### Why the sign is positive

Let $T_s(m)=\sum_{d\mid m}\mu(d)(s-\log d)_+$ and $T_s^{(q)}$ denote
the same sum excluding multiples of $q$. For $q\mid m$,
$$
 T_s(m)=T_s^{(q)}(m)-T_{s-\log q}^{(q)}(m).
$$
This holds even for $q^2\mid m$ since the Möbius function ignores square
multiples. At $A$ the second term vanishes. At $B$ the two terms have
matching main terms. Since $\kappa=(\log m-B)/(B-A)=10+O(1/L)$,
$$
 U(m)=\Lambda(m)+\kappa T_A^{(q)}(m)
 -(1+\kappa)(T_B^{(q)}(m)-T_{B-\log q}^{(q)}(m)).
$$
The prime-power contribution after weighting is negligible: primes have
weight zero and there are $O(\sqrt X L)$ higher powers. For the other
terms we justify cancellation before estimating the errors.

### Progression estimates

For $X\le t\le2X$ expand the prefix sum weighted by $\log p$ with
$q\mid p+h$. A divisor $d$ of $p+h$ coprime to $q$ imposes the class
$-h\bmod qd$. If $(qd,h)>1$ there is no contribution, since $p>h$.
For $R=X^{.01},X^{.10},X^{.10}/q$ the resulting main term is
$$
 \frac{t-X}{\varphi(q)}H_{hq}(R),\qquad
 H_k(R)=\sum_{d\le R,(d,k)=1}\frac{\mu(d)}{\varphi(d)}\log(R/d).
$$
By [Goldston and Yıldırım, Lemma 2.1, p. 16](https://emis.de/ft/19680#page=16)
with index 1, this $H$ equals $\mathfrak S(hq)+O_N(L^{-N})$ for every
fixed $N$. Here $hq$ is even, $R\ge X^{.001}$ and $\log(hq)\ll\log R$.
The constant is $Sg(j)(q-1)/(q-2)$ since $q>h$ eventually.

Here and below the errors may be summed with the factors $\log q$.
For clarity we give the slightly stronger error estimate needed for the
roughness restriction below. If an additional squarefree $d_0\le X^{.0005}$
coprime to $q$ is forced to divide $m$, put $d=v e$, $v\mid d_0$,
$(e,qd_0)=1$ in every nonzero term. The progression modulus is $qd_0 e$.
It is at most $X^{.1995}$. Each modulus $l$ arises with multiplicity
at most $\tau(l)^3$ by choosing $q,d_0,v$ among its divisors. Coefficients
are $O(L^2)$. The same estimates cover the unweighted calculation with
$q$ omitted. Write $E_l$ for the largest absolute error over reduced
classes in the Chebyshev prime sum at a given endpoint. By
[Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf),
$\sum_l E_l\ll_N X L^{-N}$ for every $N$ in this range, uniformly at
each endpoint between $X$ and $2X$. Removing prime powers from the
von Mangoldt form costs $O(X^{.1995}\sqrt X L^2)$ in total. Moreover
$E_l\ll XL^2/l$ by trivial counting and the totient bound. Hence
$$
 \sum_l\tau(l)^3 E_l\le
 (\sum_l E_l)^{1/2}(\sum_l\tau(l)^6 E_l)^{1/2}\ll_N X L^{-N}
$$
by increasing the saving exponent. The second sum costs $X$ times a
fixed power of $L$ by the Euler product for $\sum_{l\le X}\tau(l)^6/l$.
The prefix error after summing is therefore uniform. Partial summation
applies to the common multipliers $\kappa/\log m$ and
$(1+\kappa)/\log m$, whose sizes and total variations are $O(1/L)$.
Their deviations from $10/L$ and $11/L$ on the block are $O(1/L^2)$.
Inserting these constants in the main terms costs $O(Sg(j)/L)=o(1)$
after normalization, since $g(j)\ll\log(2j)$ and $j\le L^3$.
The endpoint displacement $2-h$ costs $O(hSg(j)/X)$.

The two upper sums each give $.968\,Sg(j)+o(1)$ and cancel. The lower
sum gives the asserted positive contribution by
[Mertens' first theorem](https://web.williams.edu/Mathematics/lg5/mertens.pdf):
$$
 \frac{10}{L}Sg(j)\sum_{q\in Q}\frac{\log q}{q-2}
 =10(.099-.011)Sg(j)+o(1).
$$

## Removing small factors from both signed components (paper proof)

Set $Y=X^{1/2000}$, $z=X^{1/(80000\log L)}$, $P_z=\prod_{r\le z}r$
over primes, $g_m=(P_z,m)$ and
$$
 V(m)=\sum_{d_0\mid g_m,\ d_0\le Y}\mu(d_0).
$$
For sufficiently large $X$, $z<X^{.011}$. We claim that in both the full
$U$ sum and the $WU$ sum we can retain only $g_m=1$ at cost $o(1)$ after
normalization. Thus the same conclusion holds for $(1-W)U$.

First insert $V$. For $d_0>1$ and $(d_0,h)=1$, the short main term in the
calculation above becomes
$$
 \frac{t-X}{\varphi(qd_0)}
   \sum_{v\mid d_0}\mu(v) H_{hqd_0}(R/v).
$$
For the full sum omit $q$ and use $R=X^{.01},X^{.10}$. The smallest new
argument of $H$ is at least $X^{.0005}$. Its constant term cancels
exactly since $\sum_{v\mid d_0}\mu(v)=0$. The remaining errors still have
arbitrary log savings since $\sum_{d_0\le Y}\tau(d_0)/\varphi(d_0)$ costs
only a power of $L$ (by the Euler product). The weighted progression errors
were bounded above. Non-coprime $d_0$ give no prime starts. In the
Mangoldt term, $V=1$ on prime partners, and $|V|\le\tau(m)=O(L)$ on
higher prime powers. This proves invariance under $V$.

Second, $V$ equals the exact roughness indicator unless $g_m>Y$. For
$\sigma=1/\log z$, $Y^{-\sigma}=L^{-40}$. The pointwise bound
$|U(m)|\ll L\tau(m)$ gives a normalized replacement error at most
$$
 \ll \frac{L^2}{X}\sum_{m\le3X,\ g_m>Y}\tau(m)^2
 \ll L^{-38}\sum_{m\le3X}\frac{\tau(m)^2 g_m^\sigma}{m}
 \ll L^{-38+4e}=o(1).
$$
For the last inequality the prime-power factors of the bounding Euler
product are at most $1+4e/r+O(1/r^2)$ since $g_m$ is squarefree and
$r^\sigma\le e$ for $r\le z$. Use the reciprocal prime sum
$\sum_{r\le3X}1/r=\log L+O(1)$. The estimate is uniform in the shift
because translation from $p$ to $m$ is injective. The filter weights are
absolutely summable. These arguments are independent of any twin lower bound.

## Scope and remaining inequality

[FMZDivisorBand](FMZDivisorBand.lean) checks the exact divisor pairing,
the band weight and split, the finite mask identities and the numerical
implication. **band_limit** is a conditional research reduction. **from_shifts** accepts the four estimates
at individual shifts with uniform relative errors against $g(j)$ up to
the cutoff and proves passage to the signed sum. The
prime-power, lower and two upper limits are hypotheses in Lean. The
distribution estimates and passage to a growing roughness screen above
are paper arguments.

For the normalized signed sum on rough partners write $C_X$ for the
$WU$ component and $R_X$ for the $(1-W)U$ component. The preceding
arguments and the [original transfer](FMZSignedDivisor.md) give
$$
 M_X=C_X+R_X+o(1),\qquad C_X\to .88(a-D)>.6501528.
$$
Consequently $\limsup R_X\ge-1.3889628$ on dyadic blocks would imply
$\limsup M_X>-.73881$. **This complementary lower bound is open.**
Subtracting the positive band from an existing bound subtracts the same
amount from its floor. It does not improve the net estimate. In particular,
a product of two distinct primes both above $X^{.1}$ has $W=0$ and
$U=-\log m$. Such partners at shift two retain their full negative weight.

For clarity, the Lean declaration **complement_to_minor** uses the
unrestricted complement rather than the rough one. They differ by $o(1)$
on the paper argument above. **twins_of_threshold** derives arbitrarily
large actual twins from the major limit and frequent strict threshold
crossings. It uses no upper sieve. None of the arguments estimates the
remaining signed complement from below at the required level.
