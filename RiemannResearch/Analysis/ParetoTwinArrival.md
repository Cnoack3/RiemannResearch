# Dyadic Pareto arrivals and the two-endpoint sieve

**Status.** Equation (3) in the supplied *Twin primes in the Pareto process*
(21 December 2026) remains open, including in the RH setting. The equivalence
and the finite estimates described in Section 1 are in
[ParetoTwinArrival.lean](ParetoTwinArrival.lean). Section 2 gives an explicit
Lean proof of the cubic error and the uniform Fourier tail on integer
blocks. The alternate analytic sieve argument, the Hilbert space
identification and Sections 3–5 are paper arguments.

## 1. What the first jump measures

Write $g_j(k)=(k\bmod j)/j$, $w_k=1/(k(k+1))$, and
$f_j(k)=\sqrt{w_k}\,g_j(k)$ in ordinary $\ell^2$.
Let $P_N$ project onto the first columns $f_2,\ldots,f_N$.
For odd $n\ge7$ let $T_n$ be the first $N$ with positive determinant
of the four-site compression of $P_N$ at $n-1,n,n+1,n+2$.

Here is the identification with the row definition in Lean. If $C$ maps
the coordinate space on the four sites into $\ell^2$, the compression
$C^*P_NC$ is the Gram matrix of $P_NC$. Its determinant is positive
exactly when no nonzero vector on the four sites is orthogonal to all the
columns. Rescale by the positive site weights, take the two first differences
and retain both even rows, then subtract the two differences. These are
invertible operations. This gives precisely the predicate `Full` in the module.

Put $r_n=\min(P^-(n),P^-(n+2))$, where $P^-$ is the least prime divisor.
The contrast between jumps is
\[
 L_j(n)=\Delta g_j(n)-\Delta g_j(n+2)
       ={\bf1}_{j\mid n+2}-{\bf1}_{j\mid n}.
\]
Thus $L_j(n)=0$ for $2\le j\le z$ exactly when $z<r_n$.
In particular $r_n\le T_n$. Write $b$ for the multiple of four among
$n-1,n+1$. Columns $2,4,e,r_n$ suffice as soon as $e\ge2$ is even and
$e\nmid b$. If $T_n>r_n$ and $T_n\ge8$, take $k=\lfloor T_n/8\rfloor$.
Every even column below $T_n$ must divide $b$ by the preceding test at
$T_n-1$. Apply this to twice each of $k,k+1,2k+1$. The three numbers are
pairwise coprime, so $k^3\le k(k+1)(2k+1)\le b\le2n$. Since $T_n\le16k$,
we obtain the following explicit alternative, also valid for $T_n<8$.
\[
 T_n=r_n\quad\text{or}\quad T_n^3\le8192 n.
\]

Let $B_X$ consist of odd starts $X<n\le2X$ and write
$S(X)=\sum_{B_X}(T_n/n)^2$. Retaining the effect of the other three rows gives
\[
 S(X)=\sum_{j\ge0}(2j+1)
          \sum_{\substack{n\in B_X\\r_n>j}}\frac1{n^2}
       +\sum_{n\in B_X}\frac{T_n^2-r_n^2}{n^2}.
\]
The second term is nonnegative and $O(X^{-1/3})$.
Each twin contributes at least one, and exactly one for large $n$ by
the alternative. If an endpoint is composite then $r_n^2\le n+2$.

For natural $K\ge1,D\ge1$ set $z=4^K$, $u=\lfloor\sqrt{3X}\rfloor$,
$F_p=\{n\in B_X:r_n=p\}$. Suppose
\[
 X\ge\max(7,KD(z+8192 KD)^2),\qquad Dp|F_p|\le6X\quad(z<p\le u,\ p\text{ prime}).
\]
If there are no twin starts in the block, then **$KD S(X)\le20$**.
Indeed either $KD T_n^2\le2X$, or $T_n=r_n>z$.
The first case costs at most $2X^2$ before division by $X^2$.
Each large prime contributes at most $6KXu$, and the primorial bound
$\prod_{p\le u}p\le4^u$ gives at most $u/K$ primes in the band.
This adds at most $18X^2$. Taking $D=1$ works by counting multiples at
the two endpoints. First choose $K$ arbitrarily large, then $X$ large
enough. This proves the equivalence of a positive cofinal lower bound
and unbounded twin starts, with no RH assumption. The use of integer
$X$ is harmless for real windows as well. The non-twin estimates in
Section 2 hold for real $X$, and any large twin $n$ supplies $X=n-1$.

### Absolute error in Lean and the RH connection

The stronger finite theorem `subset_cap` applies to *any* subset of
non-twin rows in the block. In
[ParetoRHPrimeGap](ParetoRHPrimeGap.lean), `energy_split` separates out
the unit contributions of every genuine twin. If $G_X$ counts actual
consecutive prime gaps of length two with left endpoint in $(X,2X]$,
then `energy_error` gives
$$
0\le S(X)-G_X,\qquad K(S(X)-G_X)\le20
$$
for $X\ge\max(8192,K(4^K+8192K)^2)$. Thus `floor_energy` gives
$\lfloor S(X)\rfloor=G_X$ eventually, including blocks with many pairs.
Section 2 improves the rate using a growing two-residue sieve.
See the [tilted theorem catalog](../THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md#actual-consecutive-prime-gaps-in-the-pareto-space)
for the Hilbert-vector successor formula and the RH recovery at $T\ge X^4$.

## 2. A sharper estimate for the entire non-twin contribution

The paper's dyadic error $O(1/\log^2 X)$ improves to
\[
 0\le S(X)-\pi_2(X,2X)\ll(\log X)^{-3}.
\]
Here is the extra logarithm. The total cost from $r_n\le X^{2/5}$ is
$O(X^{-1/5})$ by the alternative in Section 1. For each remaining non-twin,
write $p=r_n$. Then $X^{2/5}<p\le\sqrt{3X}$ and an endpoint is $pq$.
The other endpoint is $pq\pm2$. For a fixed sign and prime $p$ the
integer $q\le3X/p$ avoids
\[
 q\equiv 0,\quad q\equiv\mp2p^{-1}\pmod\ell
 \qquad(3\le\ell<X^{1/40},\ \ell\text{ prime}).
\]
Both classes are excluded because neither endpoint has a prime factor
below $p$. They are distinct and $p$ is invertible at every such $\ell$.
No primality hypothesis on $q$ is necessary. The sieve upper bound of
[Tao and Teräväinen, Lemma 3.2](https://doi.org/10.1112/jlms.12663)
with zero exclusions at all other primes bounds this count by
\[
 \ll (X/p)\prod_{3\le\ell<X^{1/40}}(1-2/\ell)
 \ll X/(p\log^2 X)
\]
over primes $\ell$, by Mertens' product theorem. The bounds are uniform
since $3X/p\ge\sqrt{3X}$. The delay alternative gives $T_n=p$ here for
large $X$. Summing over both signs costs
\[
 \ll\frac{1}{X\log^2 X}\sum_{p\le\sqrt{3X}}p
 \ll\frac1{\log^3 X}
\]
by Chebyshev. Equivalently the sieve gives $D\asymp\log^2 X$ in the
finite cap with $K=\lfloor(2/5)\log_4 X\rfloor$, since $4^K>X^{1/40}$
eventually and the length condition is then automatic. Summation over
successive dyadic intervals gives $O(1/\log^2 X)$ uniformly in the
upper endpoint of the original counting formula.

### A finite proof with explicit constants

For integer $X$, let $I_X=(X,2X]\cap\mathbb N$, and set
\[
 K=\left\lfloor\frac{2\log X}{5\log 4}\right\rfloor,\quad
 R=\lfloor X^{1/40}\rfloor,\quad A=64\,000\,000,\quad
 D=\lfloor(\log X)^2/A\rfloor,\quad C=200A\log 4.
\]
The constants are chosen for convenience. The following argument uses the
complete-period square majorant in [TwinPairSieve](TwinPairSieve.lean) and
[TwinSieveGram](TwinSieveGram.lean).

Fix a prime $4^K<p\le\lfloor\sqrt{3X}\rfloor$. Write $J=\lfloor3X/p\rfloor$.
For $n\in F_p$, neither endpoint has any divisor $2\le k\le R<p$.
If $n+2=pa$, the two forms to sieve are $a,pa-2$. If $n=pa$, put
$Q=(p+2)R!-p$. Then $Q\ge2$ and $Q\equiv-p\bmod k$ for every such $k$,
so $Qa-2\equiv-(pa+2)\bmod k$. Every prime through $R$ is coprime to
both multipliers. Within either orientation $1\le a\le J$ determines $n$.
Thus §2 needs no prime cofactor assumption, and the same upper sieve on
$a,qa-2$ works for $q=p,Q$. With $L=\log R$,
[ParetoFiberSieve](ParetoFiberSieve.lean) `fiber_sieve` gives
\[
 |F_p|\le 2\left(\frac{64J}{L^2}
      +\frac{2048R^2(R+1)^2}{L^4}\right).
\]
For $L\ge1$, $R^8\le X$ and $p^2\le3X$, we have $R^4p\le3X$.
Since $(R+1)^2\le4R^2$ and $Jp\le3X$, it follows that
$L^2 p |F_p|\le (384+49152)X=49536X$.

For large $X$, $X^{1/5}\le4^K\le X^{2/5}$ and
$1\le L$, $\log X\le80L$. Hence $10^4D\le L^2$,
so $Dp|F_p|\le 6X$ simultaneously for the entire label band.
Also $8192KD\le X^{1/5}$ eventually by $(\log X)^3=o(X^{1/5})$.
This bounds the full threshold by
$(X^{1/5}/4)(2X^{2/5})^2=X$.
Now $K\ge\log X/(5\log 4)$ and $D\ge(\log X)^2/(2A)$ eventually.
Apply `subset_cap` to the non-twin subset, leaving all genuine pairs intact.
[ParetoCubicNoise](ParetoCubicNoise.lean) proves `cubic_gap`,
\[
  0\le S(X)-G_X\le C/(\log X)^3.
\]

### Fourier error and the independent lower bound

Let $A_I$ be the arrival waveform, $F_I$ the admissibly screened unit-weight
signal of [ParetoFourierArrival](ParetoFourierArrival.lean), and $\nu$ Haar
probability measure. Write $e_n$ for `offTwin n`.
[ParetoFourierTail](ParetoFourierTail.lean) proves for large integer $X$
\[
 \int |A_{I_X}|^2\,d\nu=G_X+\sum_{n\in I_X}e_n,\qquad
 \sum_{n\in I_X}e_n=\int |A_{I_X}-F_{I_X}|^2\,d\nu .
\]
Set $d=\log 2$, $B=4C/d$. For $t\ge d$,
$C/t^3\le B/t^2-B/(t+d)^2$ by $(t+d)^2\le4t(2t+d)$.
Telescope over $t=\log X+j d$. Nonnegativity gives, for every finite
$I\subset(X,\infty)$ and every admissible screen and coefficient vector,
\[
 \int |A_I-F_I|^2\,d\nu=\sum_{n\in I}e_n
 \le\sum_{n>X}e_n\le B/(\log X)^2 .
\]
This is a bound on the squared norm. The norm is at most $\sqrt B/\log X$.

The remaining step is an independent lower bound on the arrival wave alone.
For all sufficiently large $X$, `cubic_detector` gives
\[
 G_X>0\quad\Longleftrightarrow\quad
 (\log X)^3\int |A_{I_X}|^2\,d\nu>C.
\]
In fact `infinite_iff_cubic` proves that unbounded gap-two indices are equivalent to
the same strict inequality for **every** real constant in place of $C$
on arbitrarily large blocks. A bound $S(X)\gg(\log X)^{-3+\eta}$ for
one $\eta>0$ along an unbounded sequence suffices. A bound at exponent
$-3$ with an unspecified positive constant need not beat the error.
The RH quartic-height and progression-GRH Riesz tests are equivalent
formulations. Deriving the lower bound from RH and GRH remains open.

## 3. Lower bound from well-factorable weights

Fix $1/4<\theta<2/7$ and choose $0<\delta<4/7-2\theta$.
Sift $p+2$ with $X<p\le2X$ prime by odd primes below $z=X^\theta$.
Use the well-factorable lower linear sieve of Iwaniec at
$D_0=X^{2\theta+\delta}$ with the convention that the local density
is $1/(\ell-1)$. For the form with a small absolute remainder and a
bounded number of well-factorable remainders see
[Harper, §5.2, Propositions 11–12](https://doi.org/10.4153/CJM-2004-003-9).
For the prime counting version of the distribution input see
[Maynard, Theorem A](https://arxiv.org/abs/2006.07088)
(Bombieri–Friedlander–Iwaniec, Theorem 10).

In detail, take mass $\pi(2X)-\pi(X)$ and for squarefree odd $d$ the error
\[
 R_d=\pi(2X;d,-2)-\pi(X;d,-2)-(\pi(2X)-\pi(X))/\varphi(d).
\]
The sieve product is $\asymp1/\log z$ by Mertens, since its ratio to
the odd-prime Mertens product has factors $1-1/(\ell-1)^2$.
The usual dimension-one product condition follows by the same comparison
on subintervals. The lower factor
$f(s)=2e^\gamma\log(s-1)/s$ is positive at $s=2+\delta/\theta$.
Choose the loss parameter less than $f(s)/2$. Bombieri–Vinogradov
controls the small absolute remainder. For every remaining weight apply
the fixed-residue theorem at $2X$ and $X$ separately, with $a=-2$.
The strict slack in $2\theta+\delta<4/7$ absorbs fixed endpoint factors.
The number of weights depends only on the fixed parameters and the total
remainder is $o(X/\log^2 X)$. One can equally use sieve size parameter
$3X$, choosing an intermediate exponent strictly between $\theta$ and
$2/7$ and retaining slack. The result is
\[
 \#\{X<p\le2X:p\text{ prime},\ P^-(p+2)\ge X^\theta\}
 \gg_\theta X/\log^2 X.
\]
For these starts $T_p\ge r_p\ge X^\theta$.
Thus for every such fixed $\theta$,
\[
 S(X)\gg_\theta X^{2\theta-1}/\log^2 X,\qquad
 \limsup_{\substack{n\to\infty\\ n\text{ odd}}}
 \frac{\log T_n}{\log n}\ge 2/7 .
\]
The endpoint in the limsup follows by taking a supremum over fixed
$\theta$. No estimate at sieve level exactly $X^{4/7}$ is used.
The right side of the bound for $S$ still tends to zero even after
multiplication by $\log^3 X$.

## 4. What happens to the RH projection limit

Let $e_k$ be the coordinate vector, $e_0=0$, and put
$d_k=e_k/\sqrt{w_k}-e_{k-1}/\sqrt{w_{k-1}}$ with the second term omitted
for $k=1$. Set $h_n=d_n-d_{n+2}$. Then
$\langle h_n,f_j\rangle=L_j(n)$, and for odd $n\ge7$
$\|h_n\|^2=2n^2+2(n+2)^2$. Under RH, using the density statement
in the supplied note, $\|P_M h_n\|^2/\|h_n\|^2\to1$ for each fixed $n$.

There is an opposite, unconditional estimate throughout the moving
window. For $j\ge2$ put $F_j=\sum_{d\mid j}\mu(j/d)d_d$.
Since $\langle d_d,f_i\rangle=1/i-{\bf1}_{i\mid d}$, Möbius inversion
gives $\langle F_j,f_i\rangle=-{\bf1}_{i=j}$ for every $i\ge2$.
Write $H_M(m)=\sum_{j\mid m,\ 2\le j\le M} F_j$. Then exactly
\[
 P_M h_n=P_M(H_M(n)-H_M(n+2)).
\]
For odd $j$, the distinct $d_d$ occurring in $F_j$ have disjoint
supports, so $\|F_j\|^2=2j^2\prod_{\ell\mid j,\ \ell\ {\rm prime}}
(1+\ell^{-2})\le 2\zeta(2)j^2$.
By contraction and the triangle inequality,
\[
 \frac{\|P_Mh_n\|^2}{\|h_n\|^2}
 \ll \frac{M^2}{n^2}(\tau(n)+\tau(n+2))^2.
\]
In particular at $M=2\lceil\sqrt{n+2}\rceil$ this is
$O_\epsilon(n^{-1+\epsilon})$ for every odd $n$, even the non-twins.
Thus the projection of the normalized contrast becomes small for
*all* those blocks. To prove (3) from RH one needs to distinguish the
exact zeros from small positive energies. Taking the fixed-site limit
alone loses precisely that information.

## 5. A signed target within the lower-sieve population

Take the sifted prime starts $A$ of Section 3. For $p\in A$ define
\[
 W_p=\sum_{\substack{\ell\le\sqrt{p+2}\\\ell\ {\rm prime}}}
                 L_\ell(p)^2,\qquad
 M_j=\sum_{p\in A}\binom{W_p}{j}.
\]
For large $X$ each $p+2$ has at most three factors with multiplicity
because $4\theta>1$. A semiprime has one distinct prime divisor at
most its square root. For three factors, even the largest is at most
$(p+2)/X^{2\theta}<\sqrt{p+2}$. Hence $W_p\in\{0,1,2,3\}$, and
$W_p=2$ occurs exactly for a product of three primes with two distinct
factors. The polynomial $(1-w)(1-w/3)$ has values $1,0,-1/3,0$.
This gives the exact signed identity
\[
 \pi_2(X,2X)=|A|-M_1+\tfrac23M_2+
 \tfrac13\#\{p\in A: W_p=2\}.
\]
The last count is $O(X^{1-\theta})$ by summing $3X/d^2$ over
$d\ge X^\theta$. In particular $M_1-\tfrac23M_2<|A|$ on unbounded
windows would suffice. This leaves an explicit correlation of jump
squares at two distinct prime columns. The lower sieve controls $|A|$.
An independent strict comparison with these signed moments is missing.
