# Signed high frequencies and the prime-square correction

**Status.** The requested cofinal upper bound is open. We obtain a
replacement by ordinary primes on the entire band above $3L$, with a
signed correction at the absolute scale of the question. A second
sufficient condition uses only adjacent gaps. Neither argument assumes
simplicity, a gap law or pair correlation. The analytic reductions use RH
and so apply also under RH and Dirichlet GRH.

## The question and the correction

Keep the definitions of [the centered packet](THEOREM_CATALOG_PRIME_PACKET_ENERGY_20261222.md)
with $\lambda=1/4$. In particular $L=\log T/(2\pi)$, $D=TL$,
$\nu=N(T)/D$, $h=(D\nu^2)^{-1/3}/L$, $A=21/20$, $F=f^2$ and
$w(u)=h\widehat F(hu)$. Here $w\ge0$, $\int w=1$ and
$\|w\|_\infty\le 8h/7$. Write $S=S_W$, $B=S_{W^2}(0)$,
$\mathcal E_T=\int w S^2-B$. The low contribution and its prime main
term are $\mathcal L_T$ and $C_T$ as in (3) of the previous note. In
particular the target uses the signed remainder
$\mathcal H_T=\mathcal E_T-\mathcal L_T$.

Define the **ordinary prime** transform and the continuous mixture by

$$
 P(u)=-\frac1{2\pi}\sum_{p\ {\rm prime}}\frac{\log p}{\sqrt p}
 \left[\widehat W(u-u_p)+\widehat W(u+u_p)\right],
 \qquad u_p=\frac{\log p}{2\pi},
$$

$$
 a_k(u)=\min(1,(|u|/L-k)_+),\qquad
 Q_k=(1-a_k)(S+1/2)+a_kP,\qquad
 \mathcal P_k(T)=\int_{\mathbb R} w Q_k^2-B .
$$

In the region $|u|\ge(k+1)L$ the row uses ordinary primes alone.
The full diagonal $B$ stays in the definition. On the transition band
the two rows are blended **before** squaring. We prove on paper, for
every fixed $k\ge3$,

$$
 \boxed{\mathcal H_T+C_T=\mathcal P_k(T)-1/4+o(1).}              \tag{1}
$$

At $k=3$ the full prime-power row occurs only for $|u|<4L$, and hence
only prime powers $n\le e^{2\pi A} T^6$ occur in this row. The separate
diagonal uses $n\le e^{4\pi A} T^4$. The largest primes in $P$ still
have logarithm of order $1/h$. The same estimate holds using $P$ on
the whole region $|u|\ge3L$ with an abrupt cutoff.

Thus the requested inequality with some fixed positive margin is
equivalent to a cofinal estimate $\mathcal P_k(T)\le17/4-\epsilon'$
with some fixed $\epsilon'>0$. Under either estimate the critical
packet has energy strictly below four cofinally, forcing global
simplicity. An estimate with a vanishing margin does not give this
conclusion by (1).

## What Lean verifies

[SignedPrimeBand.lean](Analysis/SignedPrimeBand.lean) uses namespace
RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.
The variable $r$ is unfolded, $h=r/L$. The two parabolic averages in
[PrimePacketEnergy.lean](Analysis/PrimePacketEnergy.lean) implement
integration against $w$, at physical frequency $21v/(40h)$.

| Theorem | Scope |
|---|---|
| signed_exact, signed_iff | Exact bookkeeping and equivalence of fixed-margin cofinal estimates if the low error tends to zero |
| signed_simplicity | The requested bound implies simplicity with the low error and linear trace data as inputs |
| packetMean_row, firstMoment_limit, firstMoment_nonneg | Finite first moment and nonnegative limit under the same linear data, including all repeated labels |
| shifted_square, centered_change | Exact signed shift and a uniform perturbation estimate for a centered square |
| deep_eq, gate_error, correction | Exact prime-only region, transfer of the deep approximation and the finite error with the linear term retained |
| ordinary_criterion | The cofinal $17/4$ estimate implies the requested bound and global simplicity under explicit analytic hypotheses |

The Lean route uses the uniform estimate below with $k=9$. The sharper
$k=3$ calculation uses an integrated error on paper. The Guinand–Weil
formula, the low-frequency calculation, the analytic error estimates
and the adjacent-gap argument below are paper arguments. No theorem
here supplies the cofinal arithmetic hypothesis.

## Proof of the prime replacement

We use the Fourier convention $e^{-2\pi iut}$ and the
[Guinand–Weil formula, Carneiro and Chirre, Lemma 4](https://arxiv.org/pdf/1702.04099#page=9).
Use complex linearity by applying the formula to the real and imaginary
parts on the real axis and their analytic extensions. Put
$Y=T+\sqrt T$, $\rho=F/\int F$, $V={\bf1}_{[-Y,Y]}*\rho$. From the
height window in the previous note,

$$
 \widehat W(v)=\sum_{j=-1}^1 c_j\widehat V(v+2jL),\qquad
 c_0=\frac{\cosh(\log T)}{d_T(\cosh(\log T)-1)},\quad
 c_{\pm1}=-\frac1{2d_T(\cosh(\log T)-1)},\quad
 d_T=\int_{-\sqrt T}^{\sqrt T}\rho .
$$

Thus $c_0=1+O(T^{-1})$, $c_{\pm1}=O(T^{-1})$ and
$W(0)=V(0)/d_T=1+O(T^{-3/2})$. For the last estimate use quartic
decay. Also $\widehat V$ is supported on $[-A,A]$ and
$|\widehat V(v)|\ll\min(T,1/|v|)$ by the box transform.

For $u\ge3L$ all three centers $s=u+2jL$ satisfy $s\ge L>A$
eventually. The terms at $s+u_p$ and their prime-power counterparts
then vanish. Define

$$
 B_m(s)=\sum_p\frac{\log p}{p^{m/2}}
   \widehat V\left(s-\frac{m\log p}{2\pi}\right),\qquad
 G(s)=\widehat{gV}(s)
$$

with $g$ the gamma density of the previous note. The exact remainder is

$$
 S(u)+1/2-P(u)=\frac{1-W(0)}2
 +\sum_{j=-1}^1 c_j\left[
 G(s)-\frac{B_2(s)-\pi V(0)+\sum_{m\ge3}B_m(s)}{2\pi}
 \right],\qquad s=u+2jL.                                      \tag{2}
$$

This only expands the formula for $W$. One must not insert separate
zero sums for $V$ without the pole terms.

### The square term on a unit frequency interval

Fix $U\ge L$, $I=[U,U+1]$, $X=e^{2\pi U}$, $Z=\sqrt X$.
Use a fixed smooth compactly supported function $\phi$ on $(0,\infty)$
equal to one on $[e^{-\pi A},e^{\pi(1+A)}]$. Under RH one has,
uniformly for real $t$,

$$
 D(t)=\sum_p\frac{\log p}{p}\phi(p/Z)p^{2it}
   -\int_0^\infty\phi(x/Z)x^{2it}\frac{dx}{x}
 \ll Z^{-1/2}\log^2(2Z(2+|t|)).                               \tag{3}
$$

For clarity, choose an even test $b$ by prescribing for $y>0$

$$
 \widehat b(y)=\pi e^{-\pi y}\phi(e^{2\pi y}/Z)e^{4\pi i t y}.
$$

The support stays away from zero for large $Z$. Its inverse transform
is entire and rapidly decreasing in fixed strips for fixed parameters.
On the real axis translation and integration by parts give
$|b(v)|\ll Z^{-1/2}\sum_\pm(1+|v\pm2t|)^{-3}$.
The zero sum under RH and the gamma integral are each
$O(Z^{-1/2}\log(2+|t|))$ by the unit zero count and Stirling.
The pole sum $2b(i/2)$ is the integral in (3) plus
$\int_0^\infty\phi(x/Z)x^{2it}dx/x^2=O(1/Z)$.
The arithmetic term uses $\Lambda(n)n^{-1+2it}\phi(n/Z)$.
Discarding proper powers costs $O(Z^{-1/2}\log^2(2Z))$ by counting
their bases, proving (3).

For $s\in I$, the support of $\widehat V$ makes insertion of $\phi$
exact in both the square sum and its integral. The latter becomes
$\pi\int\widehat V(v)dv=\pi V(0)$. Hence $B_2(s)-\pi V(0)$ is
the Fourier transform of $V(t)D(t)$ there. Plancherel and the
pointwise integral estimate give

$$
 \|B_2-\pi V(0)\|_{L^2(I)}\ll \sqrt T X^{-1/4}\log^2(TX),\qquad
 \|B_2-\pi V(0)\|_{\infty,I}\ll T X^{-1/4}\log^2(TX).            \tag{4}
$$

Indeed $V\le1$ and outside the box it is
$O((1+|t|-Y)^{-3})$, which absorbs the extra logarithms in (3).

### Higher powers and the gamma term

Only $m\ll\log X$ occur. For each $m\ge3$ the centers that can
meet $I$ number $O(X^{1/m})$, their separation is
$\gg X^{-1/m}$ by the mean value theorem, and their coefficients
are $O(X^{-1/2}\log X)$. For sup norms sum the bound for
$\widehat V$ starting at the nearest center. For squared norms
each self-product has integral $O(T)$ and each distinct pair of
centers $a,b$ contributes $O(\log T/|a-b|)$ before coefficients.
This follows by splitting where one distance is at least half
the separation. Summing the resulting harmonic series gives

$$
 \left\|\sum_{m\ge3} B_m\right\|_{L^2(I)}
 \ll (\sqrt T X^{-1/3}+X^{-1/6})\log^4(TX),\quad
 \left\|\sum_{m\ge3} B_m\right\|_{\infty,I}
 \ll (T X^{-1/2}+X^{-1/6})\log^4(TX).                         \tag{5}
$$

For $G$, extend the real part of the digamma function by the average
of its two values at $1/4\pm it/2$. Shift to $\Im t=-5/12$.
Both arguments stay in a right half-plane, and $V$ has the same
integrable tail there by the quartic strip estimate for $\rho$.
Thus $|G(s)|\ll T\log T\,X^{-5/12}$ on $I$.

### Uniform route to the Lean criterion

For $u\ge9L$ use $X\ge T^9$ in the central term of (2).
For shifted terms use $X\ge T^7$ and the factor $O(1/T)$.
The same bounds hold for negative $u$ by evenness. Equations
(2)–(5) imply

$$
 \sup_{|u|\ge9L}|S(u)+1/2-P(u)|\ll T^{-5/4}\log^4 T.            \tag{6}
$$

Here the negative exponents of $X$ absorb the logarithms uniformly
above the respective lower cutoffs. The unit zero count gives
$\|S\|_\infty\le\sum_\gamma W(\gamma)\ll T\log T$ under RH.
Thus the cost of replacing the shifted squared row by $Q_9^2$ is
$o(1)$ even in sup norm. The rows are continuous by the integral
formulas and local finiteness of the prime sums. These facts give
the continuity and error inputs in the Lean criterion, with
$M\asymp T\log T$ and $\eta\asymp T^{-5/4}\log^4 T$ for sufficiently
large implied constants.

### Moving the transition down to three

On any unit interval $I$, uniformly in its location,
$\|S\|_{L^2(I)}\ll\sqrt T\log^2 T$. Indeed expand the absolute
square and bound each oscillatory integral by
$O(\min(1,1/|\gamma-\gamma'|))$, taking one at ties. For a fixed
first label, on distances through $4T$ the weighted inner sum is
$O(\log(2+|\gamma|+4T)\log T)$ by unit shells. Beyond $4T$ use
the total mass bound divided by $4T$. Sum the outer weights using
the quartic packet tail.

For $u\in[3L+j,3L+j+1]$, $j\ge0$ integral, write $X=T^3 e^{2\pi j}$.
In the central term use (4), (5) and the bound on $G$ with this $X$.
In each shifted term replace $X$ by $T^{\pm2}X$ and multiply by
$O(1/T)$. Each factor $X^{-a}$ has $a\le1/2$, so this shift never
increases the order. After removing the constant $(1-W(0))/2$ from
(2), the remaining error has unit interval $L^2$ norm at most

$$
 E_j\ll(\sqrt T X^{-1/4}+\sqrt T X^{-1/3}+X^{-1/6}
            +T X^{-5/12})\log^4(TX)
 \ll T^{-1/4} e^{-\pi j/3}(\log T+j)^4 .
$$

Consequently the integrated absolute error in the square from
these terms is at most a constant times

$$
 h\sum_{j\ge0}(E_j\sqrt T\log^2 T+E_j^2)
 \ll h T^{1/4}\log^6 T=o(1).
$$

The constant in (2) costs $O(T^{-3/2}(1+T\log T))=o(1)$ by the
sup bound on $S$ and unit weight mass, treating it before the
other errors. These bounds hold with any measurable mixing
coefficient in $[0,1]$ supported on $|u|\ge3L$.

### Sign and absolute size

Under RH the linear mean is

$$
 \int w(u) S(u)\,du=\sum_\gamma W(\gamma) F(\gamma/h)
 \ll h^4\sum_\gamma |\gamma|^{-4}=O(h^4).
$$

It is nonnegative. Here we used the absence of a real nontrivial
zero, the unit zero count and the uniform boundedness of $W$.
Combining this with the integrated estimate gives

$$
 \mathcal P_k(T)=\mathcal E_T+\int w S+1/4+o(1).
$$

Since $C_T-\mathcal L_T=o(1)$, this proves (1). The sign of the
quarter comes from the shifted trace including its cross term.
Discarding squares outright in the high band changes the constant
in the question.

## A second sufficient estimate using only adjacent gaps

This paper argument addresses the constant four directly. It is
independent of the prime replacement. As in (5) of the
[previous note](THEOREM_CATALOG_PRIME_PACKET_ENERGY_20261222.md),
take $R=T+\sqrt T+\log^2 T$. List **all** positive occurrences through
$R$, preserving ties. Define

$$
 x_i=\frac{\pi A(\gamma_{i+1}-\gamma_i)}{15^{1/4}h},\qquad
 m_i=(1+x_i^4)^{-1}.
$$

The following finite condition on that list would suffice at
arbitrarily large heights:

$$
 \sum_i m_i\le5/6
 \quad\Longrightarrow\quad
 \mathcal H_T+C_T\le 23/6+o(1).                                  \tag{7}
$$

In particular one could take $\epsilon=1/8$ after discarding bounded
heights. No estimate of the left side by $5/6$ is proved here.

### A rational majorant

For all real $z$,

$$
 F(z)\le M(z)=\frac{15}{15+(\pi A z)^4}.
$$

Write $u=(\pi A z)^2$. For $0\le u\le9$ the degree two lower and
degree four upper Taylor bounds on cosine in the integral for $f$
give $0\le1-u/10\le f(z)\le 1-u/10+u^2/280$. To check the
majorization let

$$
 P_0(u)=[1-(1+u^2/15)(1-u/10+u^2/280)^2]/u
$$

with the removable value at zero. The coefficients, in ascending
order, of $(1+t)^5P_0(9t/(1+t))$ are
$1/5,43/175,169/1400,17803/392000,4699/196000,41/12250$.
This proves positivity, including the endpoint by continuity.
For $u\ge9$ the explicit sine and cosine formula for $f$ and
Cauchy–Schwarz give $F(z)\le9(1+u)/u^3$.
Multiplying by $1+u^2/15$ gives a decreasing expression
already below one at $u=9$.

### From adjacent to all pairs

Suppose the hypothesis in (7) holds. Then every gap is positive.
For any two distinct gap indices with values $x,y$ and scores $m,n$
put $a=(m+n)/2\le5/12$. Direct calculation gives

$$
 x^4y^4=1+\frac{1-2a}{mn}\ge\frac{(1-a)^2}{a^2},\qquad
 \left(\frac{x+y}{2}\right)^{-4}\le\frac{a}{1-a}\le\frac{12}7a .
$$

For a block of $q\ge2$ consecutive gaps, form all cyclic pairs
of neighbors within the block, including the last with the first.
Their pair means average to the block mean. Jensen's inequality
for $x^{-4}$ therefore gives

$$
 \frac1{1+(\sum_{\rm block} x_i)^4}
 \le\frac{12}{7q^4}\frac1q\sum_{\rm block}m_i .
$$

Each score enters at most $q$ blocks for fixed $q$. Including
the adjacent contribution gives

$$
 \sum_{i<j\le N(R)} M((\gamma_j-\gamma_i)/h)
 \le \left(1+\frac{12}7\sum_{q\ge2}q^{-4}\right)\sum_i m_i
 \le (1+3/20)\frac56=\frac{23}{24}.
$$

Here $\sum_{q\ge2}q^{-4}\le 1/16+1/81+\int_3^\infty x^{-4}dx
=113/1296<7/80$. The finite localization of the previous note,
$W\le1+O(1/T)$, and $C_T-\mathcal L_T=o(1)$ give (7).

For calibration only, the quadratic sine coefficient for $M$ is
$\frac{\pi^2}{3}\int_0^\infty z^2 M(z)dz
=15^{3/4}/(6\sqrt2 A^3)<5/6$. This follows by the change of
variables $x=\pi A z/15^{1/4}$ and the beta integral. This
calculation is about a deterministic kernel. Establishing the actual
score estimate would already exclude every tie in the tested prefix.
Neither density-one simplicity nor a limit for bounded tests at
fixed unfolded scale gives that exclusion.

## An upper bound without a spacing hypothesis

The following paper bound for the actual signed quantity follows
under RH. It shows the loss of scale in using a bounded frequency
range:

$$
 0\le\liminf_{T\to\infty}\frac{\mathcal H_T+C_T}{N(T)}
 \le\limsup_{T\to\infty}\frac{\mathcal H_T+C_T}{N(T)}
 \le \sqrt2\cot(1/\sqrt2)-1 .                                    \tag{8}
$$

The coefficient comes from the classical Montgomery–Taylor test
(see the historical account in [Conrey, Ghosh and Gonek](https://doi.org/10.1112/S0024611598000306)).
We give the transfer to these windows. This is a bound of order
$N(T)$, far larger than a fixed constant.

Let $p(x)=\cos(\sqrt2 x)/(\sqrt2\sin(1/\sqrt2))$ on $[-1/2,1/2]$
and zero outside. It is even, nonnegative and has mass one. Put
$K=|\widehat p|^2$ and $q=p*p$. For fixed $0<\lambda<1$ consider

$$
 U_\lambda=\frac1{\lambda L}\int q(u/(\lambda L))\,S(u)^2du-B.
$$

This is exactly the sum over different signed labels with weights
$W_iW_j K(\lambda L(\gamma_i-\gamma_j))$. All terms are nonnegative.
Since $K(0)=1$ and $K$ is continuous, its minimum for arguments of
size at most $\lambda L T^{-1/12}$ tends to one. Also $F\le1$.
Therefore (5) of the previous note gives
$\mathcal E_T\le(1+o(1))U_\lambda+o(1)$, retaining ties.

To evaluate $U_\lambda$, repeat the low-band calculation of (3)
of the previous note with the test $q(u/(\lambda L))$. This is
uniformly bounded and Lipschitz since $p$ is bounded and of bounded
variation. It vanishes for $|u|>\lambda L$. The same distinct-center
overlap and pole estimates therefore cost
$O_\lambda(T^\lambda\log^6 T)$ before division by $\lambda L$.
In the diagonal integrals the error on freezing the test is again
$O(\log^3 T)$ at the central bump and $O(\log T)$ per unweighted
prime-power center, by exactly the Lipschitz and support estimates.
Using $\int q=1$ gives

$$
 U_\lambda=\frac{q(0)}{\lambda L}\int_{-Y}^Y g^2
 +\frac{Y}{\lambda L\pi^2}\sum_{2\le n\le T^\lambda}
       \frac{\Lambda(n)^2}{n}q\left(\frac{\log n}{\lambda\log T}\right)
 -B+o(N(T)).
$$

We have $B\sim2YL$ and $N(T)\sim YL$. Partial summation of
$\sum_{n\le x}\Lambda(n)^2/n\sim(\log x)^2/2$ now gives

$$
 \lim_{T\to\infty}\frac{U_\lambda}{2N(T)}
 =q(0)/\lambda+\lambda\int |s|q(s)ds-1 .
$$

Let $\lambda$ increase to one **after** taking the limit superior.
The sum $q(0)+\int |s|q(s)ds$ is the integral against $p(x)dx$ of

$$
 p(x)+\int |x-y|p(y)\,dy .
$$

On the open support this even function has second derivative
$-2p+2p=0$. Its inside endpoint value is
$\cot(1/\sqrt2)/\sqrt2+1/2$. This gives (8) since
$\mathcal H_T+C_T=\mathcal E_T+o(1)$ and $\mathcal E_T\ge0$.

An isolated double zero would only force a contribution of at least
four to the unnormalized statistic. It can therefore be invisible
in (8). The unresolved estimate is a saving down to an absolute
level, with a strict margin below four along an unbounded sequence.
