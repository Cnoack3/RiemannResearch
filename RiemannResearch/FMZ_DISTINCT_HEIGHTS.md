# Balanced height bands and the equal-ordinate test for twins

This note gives the rates obtained from the finite inequalities. The named
Lean statements have the exact bounds, including the constants or
existential constants and the ranges of the quantifiers. The convergence at $T=X^2$, its signed lower bound, and the dyadic
criterion are proved in [FMZDistinctLimit](Analysis/FMZDistinctLimit.lean).
The remaining asymptotic simplifications below are paper deductions from
the finite estimates.

Let $X$ be an integer, $L=\log X$, $R=1+\log\log(3X)$, and
$I=(X,2X+2]\cap\mathbb Z$. Write $p_n$ for the prime indicator.
Let $d(n)$ vanish on proper perfect powers and equal one elsewhere.
Keep every positive ordinate through $T$ with its analytic multiplicity.
For a band of length $D\ge9$, take the difference of the two unnormalized
masked spectral readings and divide by $D$. Its polynomial on $I$ is
$A_j$. The mean of the polynomials on $K$ consecutive equal bands
is the full polynomial $A$ at $T=KD$. Write $P$ for the prime polynomial.

## What the sharper integer formula changes

Assume RH throughout the reconstruction. For sufficiently large $X$,
the integer formula at a band endpoint $H=0$ or $H\ge9$ with
$\log(H+3)\le4L$ gives
$$
   |H(y_n(H)-p_n)| \le C X R \qquad (n\in I).
$$
Here $y_n$ is the masked semicircle score. The earlier uniform argument
had $L$ in place of $R$. The gain comes from
[the sieved integer estimate](Analysis/SievedPrimeLandau.lean).
Compare S. M. Gonek, [A Formula of Landau and Mean Values of ζ(s), Theorem 1](https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf).
The formal input is the repository proof, with no external estimate
assumed. Every band, including the first and last, now satisfies
$$
 \|A_j-A\|_2^2\le |I|(3CXR/D)^2.
$$
At $T=XL^3$ and $K\asymp L$ this is $O(XR^2/L^4)=o(X/L^2)$.
This resolves the variance question in the opposite-band article. The
synthetic example there still applies to the weaker prefix hypothesis.

## How much of the pairing can we change?

Let $w$ be any nonnegative matrix with common row and column marginal
$p$ of total mass one and put $H_w=\sum_{ij}w_{ij}\Re(A_i\overline{A_j})$.
At a fixed frequency,
$$
 H_w=\sum_i p_i |A_i|^2-\tfrac12\sum_{ij}w_{ij}|A_i-A_j|^2.
$$
With equal marginals $1/K$, the centered product is
$H_w-|A|^2$. Its absolute value is bounded by the mean of $|A_j-A|^2$.
Thus even a frequency-dependent matching costs at most the same variance
budget. Chebyshev gives $\|P\|_2^2\ll X/L$. Setting $e=CXR/T$ and using
Parseval on $A-P$ gives, uniformly for measurable signed arc tests of
absolute value at most one,
$$
 \frac{L^2}{2X}\int |H_w-|P|^2|
    \ll L^{3/2}e + L^2 K^2e^2.
$$
For example take $T=XL^3$ and even $K=o(L^2/R)$ tending to infinity.
Matching opposite bands retains $K$ of the $K^2$ rectangles with
multiplier $K$. Each retained separation differs from $T/2$ by at most
$T/K$. No coincident ordinate can cross the disjoint bands even at a
boundary, so simplicity buys no further deletion here.

## The two frequencies and the actual third moment

The first article does not need RH to delete equal heights. Let $m_t$
denote the multiplicity of the ordinate, including distinct zeros at
that ordinate. A repeated ordinate contributes $m_t^2$ ordered pairs.
Writing the diagonal as a sum over copies with weight $m_t$ and applying
Cauchy–Schwarz charges exactly $M_3=\sum_t m_t^3$ in its first factor.

Write $B$ for the maximum number of occurrences in a unit interval,
bounded by $C\log(T+3)$. For an exponential polynomial with frequencies
of absolute value at most one, divide each coefficient by the integral
of its tone over $[0,1]$. Its real part is at least $1/2$ by the quadratic
cosine bound. Averaging the modified polynomial over $[t,t+1]$ recovers
the original sample at $t$. Cauchy–Schwarz on that interval, overlap at
most $B$ almost everywhere and Gaussian majorization give a squared-sample
cost $O(B(T+1+S)\sum|a_n|^2)$ at inverse spacing $S$.

The difference list $\log n-\log(n+2)$ has $S\ll X^2$.
For the sum list subtract $\log(2(X+1)^2)$, which changes only a
unit-modulus carrier, and take $S\ll X$. The combined diagonal is bounded by
$$
 |D_X(T)|\ll
 \frac{X^{3/2}}{T^2L^2}\sqrt{B M_3}
 \left(\sqrt{T+1+X^2}+\sqrt{T+1+X}\right).
$$
This follows from the coefficient energy $O(X^3/(T^4L^4))$.
Generally $M_3\le B^2 N(T)$. On RH with simplicity $M_3=N(T)$
exactly. Using the standard count $N(T)\ll T\log(T+3)$ gives the
article's bound in general and saves one factor $\log(T+3)$ in the
simple case. The finite estimate retains the actual third moment.


## Linearization under simplicity

There is a second way to use simplicity. Under RH write
$Z_T(x)=\sum_{0<\gamma\le T}\cos(\gamma\log x)$ over occurrences.
Replace $m_t^2$ by $m_t+m_t(m_t-1)$. The first part of the diagonal is
$$
 \frac{2\pi^2}{T^2}
 \sum_{X<n\le2X}
 \frac{d(n)d(n+2)\sqrt{n(n+2)}}{\log n\log(n+2)}
 [ Z_T(n(n+2))+Z_T(1+2/n)].
$$
Under simplicity the second part vanishes. When multiplicities are
allowed, Cauchy–Schwarz with weight $m_t-1$ in the copy sum charges
$\sum_t m_t(m_t-1)^2$ in place of $M_3$ for this remainder.

For $n>2$, $n(n+2)$ cannot be a prime power. Otherwise both factors
would be powers of one prime and $n$ would divide $n+2$. At this
integer Gonek's uniform formula has zero main term and distance at
least one from any prime power. For $X\le T\le X^3$, division by
$\sqrt{n(n+2)}$ gives $Z_T(n(n+2))\ll XLR$ on RH. At $1+2/n$
the distance from the nearest prime power is at least $1/2$ for
$n\ge4$, and $\log(1+2/n)\gg X^{-1}$. The same theorem therefore
gives $Z_T(1+2/n)\ll XL$. Thus RH and simplicity imply
$$
 |D_X(T)|\ll X^3R/(T^2L).
$$
In particular the diagonal at $T=X^2$ is $O(R/(XL))$. The explicit finite bound is proved as `simple_diagonal` in
[FMZSimpleDiagonal](Analysis/FMZSimpleDiagonal.lean) using the repository's
small-frequency and sieved integer estimates. It needs simplicity only
through the cutoff. The marginal error of the full reading remains.

## A signed lower bound and its limitation

The formal results `recovery`, `signed_lower` and `twins_iff_distinct`
use RH alone. They require no pair-distribution input.

Let $Q_X^{\ne}$ keep only unequal ordinates and let $B_2(X)$ be the
number of twins with smaller member in $(X,2X]$. For $e=CXR/T$
the two marginal prime counts and the signed reconstruction identity give
$$
 |Q_X^{\ne}-B_2(X)| \le
     6\log(4)\,Xe/L+Xe^2+|D_X(T)|.
$$
Here the first-order loss comes from the two prime marginals. In the formal comparison the last term is replaced by its explicit
upper bound. At $T=X^2/\sqrt L$ the two terms from the reading are
$O(R/\sqrt L+LR^2/X)$. The diagonal is $O(L^{3/4}/\sqrt X)$ in
general. With simplicity the sampling bound is $O(L^{-1/4}/\sqrt X)$
and linearization improves it to $O(R/X)$. More
generally $T=X^2R\,u(X)/L$ works for any $u(X)\to\infty$ within the
stated height range. This uses no pair asymptotic. In particular
$Q_X^{\ne}\ge -o(1)$ and eventually $Q_X^{\ne}>1/2$ is equivalent
to $B_2(X)>0$ on each such block. This is a statement about the raw gap-two sum before the atlas filter.
The assertion that the inequality holds on arbitrarily large dyadic
blocks is still open.

For the atlas signed filter write $J_{\rm all}=J_{\rm maj}+J_{\rm min}$.
If $a$ is the positive coefficient at gap two and $P_{\rm other}$ the
nonnegative sum of competing gap counts with their penalties, the identity
is
$$
 J_{\rm min}=-J_{\rm maj}+\frac{L^2}{X}(aB_2-P_{\rm other}).
$$
If a block contains no twin, the signed remainder must equal
$-J_{\rm maj}-L^2P_{\rm other}/X$. A bound obtained by discarding $B_2$
allows a loss of the entire major contribution plus the other-gap cost.
Neither improved precision nor removal of copies supplies the missing
positive surplus. In particular this is not an independence assertion
about separated ordinates. The two families reconstruct the same prime
bits.

## Signed tests over many blocks

Let $Q_j=Q_{2^j}^{\ne}$ at height $4^j$ and put $b_j=B_2(2^j)$.
For $L_j=j\log 2$, $R_j=1+\log(\log 3+L_j)$ and $F_j=R_j^2/L_j$,
the result `energy` in [FMZDyadicEnergy](Analysis/FMZDyadicEnergy.lean)
under RH gives some absolute $A>0$ such that for every sufficiently
large $m$ and **every** $n\ge m$,

$$
  \sum_{j=m}^{n-1}(Q_j-b_j)^2\le A(F_m-F_n).
$$

Indeed the square-height error is $O(R_j/L_j)$. Write $a=\log 2$.
The inequality $R_{j+1}-R_j\le a/L_j$ gives
$R_{j+1}^2-R_j^2\le R_j^2 a/(2L_j)$ once $R_j\ge6$ and $L_j\ge a$.
Consequently $F_j-F_{j+1}\ge(a/4)(R_j/L_j)^2$. Summing this inequality
removes any dependence on the length of the window.

The signed test can now be chosen **after** observing all ordinates.
For arbitrary real weights with $\sum_{j=m}^{n-1}w_j^2\le1$ the absolute
error of the weighted sum is at most $\sqrt{A F_m}$. With nonnegative
weights this gives

$$
  \sum_{j=m}^{n-1}w_j Q_j \ge -\sqrt{A F_m}
      =-O((1+\log m)/\sqrt m).
$$

In particular the entire negative part has vanishing squared tail.
The formal results `adaptive_error` and `adaptive_lower` quantify this
uniformity. The theorem `twins_iff_window` says that unbounded twins
are equivalent to some fixed $\epsilon>0$ being exceeded by a
nonnegative unit-ball test on arbitrarily late finite windows. One
direction uses singletons. In the other, if all sufficiently late
counts vanish, the uniform estimate makes the positive margin
impossible. Finding that margin is open.

Sources for the mathematical questions are the private FMZ · Haar · Primes
journal entries equal-heights, fmz-20261218-12 and fmz-20261218-15.
