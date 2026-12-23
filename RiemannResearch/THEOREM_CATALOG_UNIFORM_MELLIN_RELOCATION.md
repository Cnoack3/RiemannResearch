# What uniform Mellin agreement loses

Fix $T>1$. Put $w_p=\log p/(p\log T)$ for primes $p\le T$. In the notation
of [TwinFreeMellinSupport](Analysis/TwinFreeMellinSupport.lean) let $K_T$
denote the original centered kernel and $R_T$ the relocated one. Set

$$
 M=\sum_{p\le T}w_p,\qquad
 W(T)=\sum_{\substack{p\le T\\p,p+2\ {\rm prime}}}\frac{\log p}{p},
 \qquad m=W(T)/\log T.
$$

Throughout, $p$ in prime sums is prime. The source cutoff is retained, even
if a destination exceeds $T$. Coalescing atoms are added. The exceptional
rule $3\mapsto7$ affects the target only. Both 3 and 5 are twin starts.
All destinations are primes $q$ with $q+2$ composite. In particular the
relocated support has no twin pair.

### Formalization map

| File | Declarations and scope |
| --- | --- |
| [UniformMellinRelocation](Analysis/UniformMellinRelocation.lean) | `signed_difference`, `block_identity`, `small_blocks`, `movedMass_limit`, `uniform_relocation`, `det_comparison`, `uniform_determinants` and the conditional `rate_of_sieve` |
| [MellinRelocationSupremum](Analysis/MellinRelocationSupremum.lean) | `dense_actual_prime_phases`, `approach_on_ordinates`, `exact_supremum` |
| [MellinRelocationMask](Analysis/MellinRelocationMask.lean) | `shifted_zero`, `robust_linear_height` under RH, and the row-bound implications `band_stability` and `band_decision` |
| [MellinRelocationPrecision](Analysis/MellinRelocationPrecision.lean) | `prefix_sieve`, `prefix_log_bound`, `global_sieve_rate`, `uniform_sieve_rate`, `determinant_sieve_rate`, `ambiguous_iff`, `mask_precision_iff` and `block_precision` |

The sharper principal determinant constant and the derivation of the triangular
sampling matrix and its row bound are paper arguments below. The internal
sieve supplies the rate. Pascadi's smaller numerical coefficient is external.

## Exact discrepancy

With $t=2\pi g/\log T$ the signed identity is

$$
 e^{\pi i g}(R_T(g)-K_T(g))
 = \sum_{p\ {\rm moved}}w_p\left(\operatorname{move}(p)^{it}-p^{it}\right).
$$

The triangle inequality gives the upper bound. It is sharp for every cutoff.

$$
 \boxed{\displaystyle \sup_{g\in\mathbb R}|R_T(g)-K_T(g)|=2m.}
$$

Indeed the desired phases are $-1$ on the sources that move and $+1$ on
every other prime. There is no conflict, including at a repeated destination.
The logarithms of distinct primes are rationally independent by unique
factorization. For a direct density proof, the time average of each nonconstant
torus character along $t\mapsto(q^{it})_q$ tends to zero by integrating
$e^{it\sum k_q\log q}$. Trigonometric approximation gives the Haar average
for continuous functions on these finitely many coordinates. Every nonempty
open box therefore occurs. Taking the limit of the signed polynomial at
the specified phases proves the reverse inequality. This uses a supremum
and supplies no height bound.

The repository's stronger prime Haar law lets $t$ range over actual
positive zeta-zero ordinates in the same supremum. For an open neighborhood
of the desired coordinates, Haar measure is positive. The portmanteau
inequality for the empirical measures forces a zero copy in that neighborhood.
This applies separately at every fixed $T$.

## Sparsity and quantitative bounds

For an integer $X\ge2$ write $b_X=\mathrm{pairMass}(X,2)$.
The right partner can equal $2X+2$. The exact dyadic difference satisfies

$$
 W(2X)-W(X)=
 \sum_{p\in\mathrm{shiftSet}(X,2)}\frac{\log p}{p}
 \le \frac{\log(2X)}{\log X}\,b_X \le 2b_X .
$$

By [FMZPrimeBlocks.sparse_pairs](Analysis/FMZPrimeBlocks.lean), $b_X\to0$.
For $2^k\le T<2^{k+1}$, monotonicity and telescoping give
$W(T)\le W(2)+\sum_{j=1}^k[W(2^{j+1})-W(2^j)]=o(k)$ by Cesàro.
Consequently $m=o(1)$ uniformly in the frequency comparison. No RH is used.

For an explicit rate, the extra dyadic input $b_X\le B/\log X$ eventually
gives $W(T)\le C+(4B/\log 2)\log\log T$ for $T\ge2$. The bound follows by
majorizing the dyadic increment by
$(4B/\log 2)(\log(j+1)-\log j)$ for $j\ge1$ sufficiently large.
Qualitative sparsity by itself has no such rate.

Write $A(X)=\#\{p\le X:p,p+2\text{ prime}\}$.
The repository's two-residue sieve supplies an unconditional global bound.
Take $q=R!+1$ and $i=p+1$. For $2\le k\le R$, the two sifted integers
$i+1$ and $q(i+1)-2$ reduce to $p+2$ and $p$ modulo $k$. A twin start
$p>R$ therefore contributes a distinct survivor with $i<X+2$ for $p\le X$.
Charging $R+1$ for the small starts gives

$$
 A(X)\le R+1+\frac{64(X+2)}{\log^2 R}
         +\frac{2048R^2(R+1)^2}{\log^4 R}.
$$

Using $R=\lfloor X^{1/40}\rfloor$ from `ParetoTwin.sieve_level` gives
$A(X)\log^2 R\le8322X$ eventually and $\log X\le80\log R$.
Thus $B=54\,000\,000$ suffices in $A(X)\le BX/\log^2 X$. This
constant is deliberately loose.

For any such eventual bound put $f(n)=\log n/n$ and
$U(n)=W(n)-A(n)f(n)$. The exact difference is
$U(n+1)-U(n)=A(n)(f(n)-f(n+1))$.
Writing $l=\log n$ and $d=\log(n+1)-l\ge 1/(n+1)$, we have
$(l-nd)(l+d)\le l^2$ for $n\ge2$. Consequently, for positive increments,

$$
 U(n+1)-U(n)\le B\frac{l-nd}{(n+1)l^2}
 \le B\frac d{l+d}\le B(\log(l+d)-\log l).
$$

The same final bound holds trivially for nonpositive increments.
Summing and restoring $A(n)f(n)\le B/\log n$ gives
$W(T)\le C+B\log\log T$ eventually. This preserves the input coefficient.
Both the all-frequency discrepancy and every fixed-order determinant
discrepancy are therefore $O_r(\log\log T/\log T)$.

For the smaller external constant, put $C_2=\prod_{p>2}(1-(p-1)^{-2})$.
Partial summation gives the exact identity

$$
 W(T)= A(T)\frac{\log T}{T}
       +\int_2^T A(u)\frac{\log u-1}{u^2}\,du \quad(T\ge2).
$$

Using the external estimate
$A(u)\le (3203/1000+o(1))\,2C_2 u/\log^2 u$
from [Pascadi, Corollary 1.4](https://arxiv.org/pdf/2505.00653#page=3)
yields

$$
 \limsup_{T\to\infty}
 \frac{\log T}{\log\log T}\sup_g|R_T(g)-K_T(g)|
 \le \frac{3203}{250}C_2 .
$$

The order $O(\log\log T/\log T)$ only needs the classical twin sieve
upper bound. The leading constant above is an upper bound. The exact
identity gives a lower bound $2\log 3/(3\log T)$ for $T\ge3$.
An $O(1/\log T)$ upper bound is equivalent to convergence of the series
$\sum_{p,p+2\ {\rm prime}}\log p/p$. Brun's unweighted reciprocal sum
does not supply it. The Hardy–Littlewood prediction would give
$\sup_g|R_T-K_T|\sim 4C_2\log\log T/\log T$.

## Fixed-order Gram determinants

The uniform entry estimate applies to arbitrary arrays of displacements.
For matrices with entries $K_T(x_i-y_j)$ and $R_T(x_i-y_j)$, the Leibniz
expansion and product telescoping give $2r!\,r M^{r-1}m$ for $r\ge1$.
All entries have absolute value at most $M$, and $M\to1$ by the prime
kernel theorem at zero. This proves uniform convergence of the discrepancy
even when both lists vary with $T$. At fixed sites the two limits are the
same sine determinant. There is no uniform sine approximation on the whole
real axis.

For principal Gram determinants take $y=x$. The discrepancy vanishes for
orders zero and one. For $r\ge2$ put $d=\min(rm,M)$ and let $D_r(T)$ be
the supremum of the absolute determinant difference over $\mathbb R^r$.
Then

$$
 D_r(T)\le d\left(\frac{rM-d}{r-1}\right)^{r-1},
 \qquad
 D_r(T)\sim \frac{r^r}{(r-1)^{r-1}}m \quad(T\to\infty,\ r\text{ fixed}).
$$

**Upper bound.** Remove the common centering by diagonal unitary conjugation.
The unchanged atoms give a common positive semidefinite matrix $B$.
Either Gram matrix $G$ is $B$ plus a positive semidefinite matrix of trace
$rm$, and $\operatorname{tr}G=rM$. For increasing eigenvalues
$a_i$ of $G$ and $b_i$ of $B$, min–max gives $a_i\ge b_i$.
Telescoping products and then bounding by $\det G$ gives

$$
 0\le\det G-\det B
 \le\min(rm,a_1)\prod_{i=2}^r a_i
 \le\min(rm,a_1)\left(\frac{rM-a_1}{r-1}\right)^{r-1}.
$$

On $0\le a_1\le M$ the final expression is maximal at $d$. Both increments
belong to the same interval starting at zero, so one interval length suffices.

**Sharpness.** At the fixed cutoff assign each moved source the constant row
of the unnormalized order-$r$ Fourier matrix. Partition the stationary atoms
among its other $r-1$ rows by always adding to a lightest group.
Their masses $u_j$ differ by at most the largest atom, which is
$O(1/\log T)$. Assign destinations outside the cutoff any nonconstant row.
Every destination then has a nonconstant row, including destinations with
stationary weight. The density argument realizes these rows in the limit
even at sites $0,g,\ldots,(r-1)g$, by prescribing the generating root of
unity for each prime. The relocated determinant tends to zero and the
original tends to $r^r m\prod_j u_j$ by orthogonality.
Now $u_j=(M-m)/(r-1)+O(1/\log T)$, proving the asymptotic.
For $r=2$ and $2m\le M$, the upper bound is attained as a supremum
$4m(M-m)$.

## Exact ambiguity radius for two full kernels

For uniform additive complex errors of size at most $\eta$, the two
prefixes admit a common observation if and only if $\eta\ge m$.
Necessity follows by applying the triangle inequality and taking the exact
supremum. Sufficiency follows by reporting $(K_T+R_T)/2$. This includes
equality even if the supremum is never attained.

## Three different precision questions

### 1. Normalized contour readings with labeled supports

In [MellinContourMask](Analysis/MellinContourMask.lean), the observable is
the real marked ordinate sum divided by the count at the same height.
Under RH, for an admissible lower contour $A>0$ with empty cutoff and
sufficiently large $x$, height $H=Lx$ gives a diagonal reading of 1 and
off-diagonal absolute value at most $b=K/L$. Here $K$ is from
[uniform_window_entry](Analysis/CommonMovingCutoff.lean). At any fixed
$L\ge1$, the condition $\log(Lx)\le4x$ holds eventually.

If $b<1$, entries with absolute error $<(1-b)/2$ can be decoded exactly:
accept a match when the observed value exceeds $(1+b)/2$.
The endpoint cannot be included using just these two bounds, since the
midpoint is compatible with both extremal values. The theorem
`mask_precision_iff` includes arbitrary decision rules. In particular $b=1/2$
allows strict error $<1/4$ at threshold $3/4$.
For any $0\le\varepsilon<1/2$, choose $L=1+K/(1/2-\varepsilon)$.
With error at most $\varepsilon$, every mismatch has absolute value below
$1/2$ and every match exceeds $1/2$. Even the positivity of
$\max(0,(4v^2-1)/3)$ now decodes the bit. To recover the exact count, sum
hard decisions. Directly summing noisy clipped values need not give integers.

The shifted sum on relocated starts is zero for **any prime partner set**,
since every destination $q$ has $q+2$ composite. Restrict the destination
labels after moving them, so all tested sites lie in the resolving window.
For original prime starts $X<p\le2X$, the partner window is
$(X+1,2X+2]$, as in [dyadic_exact](Analysis/MellinMaskDiagonal.lean).
Thus the unweighted difference is $|\mathrm{shiftSet}(X,2)|$.
This test separates the two supports exactly on blocks containing a twin
start. The existence of arbitrarily large such blocks remains open here.

### 2. A noisy final sum

For $X\ge3$, positivity has gap at least 1 for counts, $\log X/X$ for
the FMZ mass, and $\log(2X)/(2X\log T)$ when only the start is weighted
by $w_p$. The last bound uses monotonicity of $\log u/u$ for $u\ge3$.
In each case an absolute error strictly below half the gap on the observed
sum suffices for the zero-versus-positive decision. If both vertices are
weighted, the one-pair gap instead has the lower bound
$\log(2X)\log(2X+2)/(2X(2X+2)\log^2 T)$.

For the exact all-frequency error $E(T)=2m$, a further identity is
$$
 \log(2X)E(2X)-\log X\,E(X)=2(W(2X)-W(X)).
$$
This difference vanishes or is at least $\log(2X)/X$ for $X\ge3$.
One can therefore use two estimates with errors $\eta_{2X},\eta_X$ if
$\log(2X)\eta_{2X}+\log X\,\eta_X<\log(2X)/(2X)$.
The declaration `block_precision` uses the slightly smaller threshold
$\log X/(2X)$ for the error on the rescaled difference and works for
$X\ge2$. Neither taking a supremum nor recovering this small difference follows
from a qualitative limit alone.

### 3. Recovering the labels directly from a finite prime-kernel band

This alternative needs no RH. It uses the known integer grid and complex
kernel values. It does not identify the prime kernel with the contour
reading. Let $T\ge4$, $N=\lfloor T\rfloor+4$ and $H=8N$. Demodulation gives
$f(t)=e^{it\log T/2}K_T(t\log T/(2\pi))=\sum_{n=2}^N c_n n^{it}$,
and similarly for $R_T$. Here $c_n$ is the aggregate weight at the site.
The band is $|t|\le H$ in physical Mellin height, equivalently
$|g|\le H\log T/(2\pi)$.

Integrate against $H^{-1}(1-|t|/H)_+j^{-it}$ for $2\le j\le N$.
The resulting vector is $Fc$ with
$$
 F_{jn}=\operatorname{sinc}^2\!\left(\frac H2\log(n/j)\right),\qquad
 \operatorname{sinc}(u)=\frac{\sin u}{u},\quad\operatorname{sinc}(0)=1 .
$$
This follows by convolving two normalized interval indicators.
Since $|\log(n/j)|\ge|n-j|/N$ and $\sum_{k\ge1}k^{-2}\le2$,
$$
 \|F-I\|_\infty\le 16N^2/H^2=1/4,\qquad
 \|F^{-1}\|_\infty\le 4/3 .
$$
The triangular averaging operator has norm one. Uniform band error
$\eta$ costs at most $4\eta/3$ per recovered coefficient.
Every occupied site has weight at least $1/T$, because the minimum of
$\log u/u$ on $[2,T]$ for $T\ge4$ is $\log T/T$.
Thus $\eta<3/(8T)$ allows exact support decisions at threshold $1/(2T)$,
including collisions and overflow. With $T=2X+2$ this covers both endpoints
and costs $3/(16(X+1))$ at physical height $8(2X+6)$.

The $1/T$ scale is necessary in order for worst-case single-atom recovery:
relocating a single atom of weight $w\asymp1/T$ changes even the full
frequency data by at most $2w$. The midpoint of two signals is ambiguous at
noise $w$. This is a stability statement for that class of inputs. For the
two complete prefixes here the difference at site 3 alone is
$\log 3/(3\log T)$, so the band discrepancy is at least
$\log 3/(4\log T)$. Distinguishing the complete prefixes is easier than
resolving an arbitrary large twin start.

## Scope of the obstruction

The construction preserves weights by transport. It does not produce a
second prime sequence satisfying the Euler product or the explicit
formula. Uniform additive $o(1)$ agreement of these kernels and their
fixed-order Gram determinants cannot by itself force twin pairs on
weighted supports. The loss disappears when the labeled equality mask
is available, or when the finite-band data are measured accurately enough
to recover the individual sites.
