# The exact gcd-six sum and a comparison of two positive energies

Assume RH in the contour arguments. Use the [continuous Möbius energy](THEOREM_CATALOG_MOBIUS_CONTINUOUS_20261221.md)
with $L=k^2$, $I_k=(e^{L/2},e^{3L/2}]$ and the real weights
$$
 a_n=\frac{\mu(n)}{k\sqrt n} e^{-8(\log n-L)^2/L}{\bf1}_{I_k}(n).
$$
Fix $H>0$ off the ordinates, then let the positive integer $k$ tend to infinity.
Write $M=\max(\{1\}\cup\{m_\gamma:0<\gamma<H\})$, where $\rho_\gamma=1/2+i\gamma$
and $m_\gamma$ is its order, and $r=M-1$. Counts over $\gamma$ below are over distinct ordinates.
For any set $S$ of indices let
$$
 E(S)=k\int_0^H\left|\sum_{n\in S} a_n n^{-it}\right|^2\,dt,\qquad
 E_q=E(\{n:q\mid n\}),\quad R_j=E(\{n:6\mid n,\ (n,j)=1\}).
$$

## Results and the open inequality

The requested quantity and a simpler signed difference are
$$
 Q=k\!\sum_{(n,m)=6}a_na_m K_H(\log(n/m)),\qquad
 B=R_5/5-E_{30},\qquad K_H(z)=\int_0^H\cos(tz)\,dt.
$$
In $B$ each of the two energies is nonnegative and imposes only individual membership conditions.
For $F=Q,B$ we obtain
$$
 F=\begin{cases}O_H(e^{-c_H L}),&r=0,\\
 b_F(H)L^{2r-1}+O_H(L^{2r-2}),\quad b_F(H)>0,&r\ge1.
 \end{cases} \tag{1}
$$
Consequently at fixed $H$ both lower-limit tests $\liminf F/k^2\le0$
are equivalent to simplicity through $H$. One can use arbitrarily large fixed regular
heights to test all positive zeros. Conjugation takes care of negative ordinates.

**Open.** Prove independently at such heights, for every $\epsilon>0$ and arbitrarily large $k$,
$$
 R_5\le 5E_{30}+\epsilon k^2 . \tag{2}
$$
Under RH this alone would prove the desired result. For a fixed set of sieving primes $p\ge5$ the leading coefficient in the ordinary
sieve has factors $1-1/(p|1-p^{-\rho}|^2)>0$, so the full exponent $2r$ survives
at every peak. Centering eliminates this term.

An [independent estimate for small additive gaps](MOBIUS_GCD_SIX_SHORT_GAPS.md)
removes a growing portion of the original sum on the required scale.

## The full remainder and an independent tail estimate

For any integer $D\ge1$ write
$$
 B_D=\sum_{j\le D}\mu(j)\big(E_{6j}-R_j/j\big).
$$
Thus $B_5=B$. The term $j=1$ is zero, as are $j=2,3,4$, by squarefree support and coprimality.
Möbius inversion gives $Q=\sum_{j\le N}\mu(j)E_{6j}$ for $N$ covering the support.
For $D\le N$ this gives **exactly**
$$
 Q-B_D=\sum_{j\le D}\frac{\mu(j)}j R_j+\sum_{D<j\le N}\mu(j)E_{6j}. \tag{3}
$$
Neither part of the right side is dropped. We show that their sum satisfies
$$
 |Q-B_D|\ll_H D^{-1/5}
 \begin{cases}e^{-c_H L},&r=0,\\L^{2r-1},&r>0\end{cases}
 +O_H(e^{-c_H L})\qquad(1\le D\le e^L). \tag{4}
$$
The exponent $1/5$ is chosen for convenience. In particular any $D(k)\to\infty$
in this range, however slowly, suffices for the same normalized leading term.
For the uncompensated sum the analogous bound has $L^{2r}$ in place of
$L^{2r-1}$ for $r>0$ and $1$ for $r=0$. The sharp exponent in the latter tail
can be taken to be $1/2-\epsilon$ by shrinking the contour shift.
Thus $D=k^{4+\delta}$ with any fixed $\delta>0$ suffices even without centering.

### Proof of tail cancellation

Put $z=s+w$, $C_j(s,w)=\prod_{p\mid j}[(1-p^{-s})(1-p^{-w})]^{-1}$
and $A(s,w)=6^{-z}C_6(s,w)$. The two-variable Dirichlet factors for $E_{6j}$
and $R_j/j$ for squarefree $j$ with $(j,6)=1$ are respectively
$$
 \frac{A}{\zeta(s)\zeta(w)} C_j j^{-z},\qquad
 \frac{A}{\zeta(s)\zeta(w)} C_j j^{-1}.
$$
These follow by removing the prime factors of $6j$ from the reciprocal series.
Only $j$ prime to 6 can contribute. Define $b_j={\bf1}_{(j,6)=1}\mu(j)C_j$.
Uniformly for $\Re s,\Re w\ge 1/2-\alpha$ with $0<\alpha<1/12$,
$$
 \sum_{j\le x} b_j\ll_{\alpha,\epsilon} x^{1/2+\alpha+\epsilon}. \tag{5}
$$
Indeed the series in an independent variable $v$ is
$$
 \sum_j b_j j^{-v}=\frac{P(v;s,w)}{\zeta(v)},\qquad
 P=\prod_p\frac{1-c_p p^{-v}}{1-p^{-v}},\qquad
 c_2=c_3=0,\quad c_p=C_p\ (p\ge5).
$$
Since $c_p=1+O(p^{-1/2+\alpha})$ for $p\ge5$, the coefficients of $P$ have uniformly bounded absolute sum at $\Re v=1/2+\alpha+\epsilon$.
Convolve with $\mu$ and use the RH Mertens bound $M_\mu(x)\ll_\epsilon x^{1/2+\epsilon}$
(for instance [Balazard and de Roton, p. 1](https://arxiv.org/pdf/0810.3587)).
This step uses no multiplicity bound or asymptotic for $Q$.

Partial summation and $1/\zeta(1)=0$ now give $\sum b_j/j=0$.
Thus the analytic factors for $Q,B_D,Q-B_D$, after removing $1/(\zeta(s)\zeta(w))$, are
$$
 P_Q=A\sum_j b_j j^{-z},\qquad
 P_D=A\sum_{j\le D} b_j(j^{-z}-j^{-1}),\qquad
 P_Q-P_D=A\sum_{j>D} b_j(j^{-z}-j^{-1}). \tag{6}
$$
The last series converges locally uniformly, by (5) and summation by parts. It vanishes on $z=1$.
On bounded rectangles its size is $O(D^{-1/2+3\alpha+\epsilon})$.
This follows by applying (5) separately at $v=z$ and $v=1$.
For example $\alpha=1/16$ and $\epsilon=1/32$ give a stronger power than $1/5$.
The same estimate holds for any fixed derivatives on smaller rectangles by Cauchy's formula.
The uncompensated tail omits the $-j^{-1}$ in (6) and no longer vanishes on $z=1$.

### Contour, diagonal residue and sign

The following argument proves (1) and (4). First extend the Gaussian sums beyond $I_k$.
The unsigned one-variable mass is $O(e^{3L/4}/k)$ and its omitted part is
$O(e^{-5L/4}/k)$, by the elementary bounds in the continuous note.
For multiples of $q\le 6e^L$ both estimates gain a factor $1/q$ by summing over $n=qa$
(the lower tail is empty when $q>e^{L/2}$). Thus extending $Q$ costs $O_H(e^{-L/2}/k)$.
For $B_D$ the two costs together are $O_H((1+\log D)e^{-L/2}/k)$ by summing $j^{-2}$ and $j^{-1}$.

Let $P_*$ denote any of the multipliers in (6), $b=\sqrt{2\pi}/4$,
$u=s-1/2-it$, $v=w-1/2+it$, and $f(u)=u+u^2/32$.
The [Euler series](https://dlmf.nist.gov/27.4) give the extended sum exactly
$$
 \frac{k b^2}{(2\pi i)^2}\int_0^H
 \int_{\Re s=3/2}\int_{\Re w=3/2}
 \frac{P_*(s,w)e^{L(f(u)+f(v))}}{\zeta(s)\zeta(w)}\,dw\,ds\,dt.
$$
Here Gaussian inversion applies to each index and the original double series converge absolutely.
For $Q$ this follows by starting with the actual gcd condition and expanding by divisibility.
On the initial vertical lines the multipliers are bounded independently of $D$ by (5) at $v=1$
and absolute convergence at $\Re z=3$.
Cut at $|\Im s|,|\Im w|\le T$ for a fixed regular $T>H+12$.
An omitted Gaussian has real exponent at most $(33-144)L/32$ while the other costs
at most $33L/32$. The resulting tails are exponentially small.
Shift both lines to $1/2-\alpha/2$.
On the left the exponent is at most $(-\alpha/2+\alpha^2/128)L$.
On a horizontal segment the omitted-tail estimate still applies.
Expand the product of both contour decompositions into moved sides and residues.
On these compact sets (5) controls $P_*$ and all needed derivatives.
Every term with at least one moved side is exponentially small, since the remaining residue
costs at most a fixed power of $L$ under RH.

The Gaussian of a residue pair $(\rho_\gamma,\bar\rho_{\gamma'})$ is bounded by
$e^{-L(\gamma-\gamma')^2/64}$ for $\gamma\ne\gamma'$. Equal ordinates outside the
interval also give exponentially small terms. This uses only finitely many ordinates.
For an interior equal pair put $x=s-\rho$, $y=w-\bar\rho$, $q=x+y$,
$\kappa=\pi^{3/2}/2$ and $U_\rho(x)=x^m/\zeta(\rho+x)$ at a zero of order $m$.
Extending the single Gaussian in $t$ to the real line gives the contribution
$$
 \kappa [x^{m-1}y^{m-1}]\,
 U_\rho(x)U_{\bar\rho}(y)P_*(\rho+x,\bar\rho+y)
 \exp(Lq+Lq^2/64). \tag{7}
$$
Indeed $k\int_{\mathbb R}\exp(-L\Delta^2/16+iL\Delta(x-y)/16)\,d\Delta
=4\sqrt\pi\,e^{-L(x-y)^2/64}$ for $\Delta=\gamma-t$.
Multiplication by $e^{L(x^2+y^2)/32}$ gives (7) and $4\sqrt\pi b^2=\kappa$.

For any multiplier vanishing on $s+w=1$, write its Taylor expansion at the pair
as $a_*(\rho)q+$ terms of total degree at least two.
All simple-zero terms in (7) vanish. For $r\ge1$ the leading coefficient of $L^{2r-1}$ is
$$
 b_*(H)=2r\kappa\sum_{m_\gamma=M,\ 0<\gamma<H}
 \left|\frac{M}{\zeta^{(M)}(\rho_\gamma)}\right|^2 a_*(\rho_\gamma).
$$
This uses $[x^ry^r]q^{2r}/(2r-1)!=2r/(r!)^2$ and $U_\rho(0)=m!/\zeta^{(m)}(\rho)$.
Every additional degree of the multiplier or a use of $Lq^2/64$ loses at least one power of $L$.
The derivative bound for the tail therefore proves (4). Without vanishing the highest degree
is $2r$, giving the stated uncompensated estimate. To reach $D=k^{4+\delta}$ choose
$\alpha,\epsilon>0$ so $(4+\delta)(1/2-3\alpha-\epsilon)>2$.

Finally at $(s,w)=(\rho,\bar\rho)$,
$$
 a_Q=A P(1;\rho,\bar\rho),\qquad a_5=A C_5\frac{\log 5}{5}.
$$
The first equality uses the [unit residue of zeta at 1](https://dlmf.nist.gov/25.2), and the second uses
$P_5=A C_5(1/5-5^{-z})$.
Both are strictly positive. In the product for $P(1)$ the denominators are positive,
and for $p\ge5$, $c_p/p\le(\sqrt p-1)^{-2}<1$. The factors for $p=2,3$ are positive as well.
Absolute convergence makes the product nonzero. This proves (1). For any $D(k)\to\infty$
as above it also proves the bound in the formal relative transfer, since
$|Q-B_D|/|Q|\to0$ for $r\ge1$, while both terms vanish exponentially for $r=0$.
Multiplying (2) by $1/5$ gives the one-sided test for $B$.

### Recover the largest multiplicity from two blocks

One can avoid all derivative constants in the final limit. For $R_5$ the multiplier
in (7) is $A C_5$, without the vanishing factor. For $r\ge1$ its leading coefficient at
$L^{2r}$ is therefore
$
 c_R=\kappa\sum_{m_\gamma=M,\ 0<\gamma<H}
 \left|\frac{M}{\zeta^{(M)}(\rho_\gamma)}\right|^2
 A(\rho_\gamma,\bar\rho_\gamma) C_5(\rho_\gamma,\bar\rho_\gamma)>0.
$
The expansion of $5B$ has leading coefficient $2r(\log 5)c_R$ at $L^{2r-1}$.
For $r=0$ the difference is exponentially small. Hence
$
 \boxed{\lim_{k\to\infty}
 \frac{k^2(R_5-5E_{30})}{2(\log 5)(1+R_5)}=M-1.}
$
This includes the empty interval. Thus an equivalent open target is the relative
inequality $5E_{30}\ge R_5-(\log 5)(1+R_5)/k^2$ for arbitrarily large $k$
at arbitrarily large fixed regular heights. The right side uses half the limiting
threshold forced by a double zero. This ratio calculation is on paper.

## Why a Mertens bound and the diagonal alone do not finish (2)

The following comparison is a limitation of a class of arguments. It says nothing
about logical independence for the actual zeta function. We can preserve Möbius signs,
multiplicativity, every prescribed finite initial segment, the limiting squarefree diagonal,
the normalized pole at one and critical-line location in a strip while forcing the wrong
answer to the quadratic test. The coefficient magnitudes at some large primes change.

Choose $\tau>0$ small with $\zeta(1/2+i\tau)\ne0$, possible by nonvanishing at $1/2$.
Let $f(n)=\mu(n)\prod_{p\mid n}b_p$ where initially $b_p=1$ except that for all
sufficiently large primes
$$
 b_p=1-4p^{-1/2}\cos(\tau\log p).
$$
For $\Re s>1$ set $F(s)=\sum f(n)n^{-s}$. We have
$$
 F(s)=\frac{\zeta(s+1/2+i\tau)^2\zeta(s+1/2-i\tau)^2}{\zeta(s)}E(s),
$$
where $E$ extends to a nonvanishing holomorphic function on $\Re s>1/4$.
Indeed the first-degree log correction relative to $1/\zeta(s)$ is
$4\cos(\tau\log p)p^{-s-1/2}$, exactly that of the shifted factors.
The remaining terms are $O(p^{-2\Re s-1/2}+p^{-2\Re s-1})$, locally summable.
Choose the threshold large enough that $0<b_p<p^{1/4}$ and $2b_p<\sqrt p$ for all altered primes.
Under RH, $1/F$ in this strip has only the pole at one and zeros on the critical
line, including extra double zeros at $1/2\pm i\tau$.

One can impose the two normalizations
$$
 \prod_p\frac{1-1/p}{1-b_p/p}=1,\qquad
 \prod_p\frac{1+b_p^2/p}{1+1/p}=1.
$$
Fix two distinct primes above the prescribed initial segment, both at least 11.
The log constraints have Jacobian columns $(1/(p-1),2/(p+1))$ at those two
$b_p=1$, with nonzero determinant. As the starting threshold tends to infinity,
the log discrepancies are $O(\sum_{p>\text{threshold}}p^{-3/2})$. The inverse function theorem
therefore gives two small adjustments, preserving the strict local inequalities.
The first product sets the residue of $1/F$ at 1 to one. The second sets the density
of $f^2$ to $6/\pi^2$: the quotient by the squarefree Dirichlet series is absolutely
convergent for $\Re s>1/2$, so convolution with the squarefree counting function
gives $(6/\pi^2)x+O_\epsilon(x^{1/2+\epsilon})$. Partial summation gives the same limiting
Gaussian diagonal. Also $F\zeta$ has absolute coefficient sum through $x$, weighted
by $n^{-1/2}$, at most
$\prod_{p\le x}(1+|1-b_p|/(\sqrt p-1))\ll(1+\log x)^C$.
Convolution with $\mu$ thus preserves the RH Mertens bound above up to a power of the logarithm.

The actual gcd-six double series for these coefficients is
$6^{-s-w}\prod_{p\ge5}(1-b_p p^{-s}-b_p p^{-w})$ since $b_2=b_3=1$.
Factor out $F(s)F(w)/\zeta(s+w)$. The remaining Euler product converges
locally absolutely on $\Re s,\Re w\ge3/8$ by the degree-three estimate
$O(p^{-9/8})$ and the extra term $O(|b_p^2-1|p^{-3/4})$.
At conjugate pairs every local quotient is positive. Since $|f(n)|\ll_\epsilon n^\epsilon$,
the Gaussian truncations still have exponentially small errors (use any sufficiently small $\epsilon$).
The same residue calculation, with $x^m F(\rho+x)$ in place of $U_\rho(x)$,
therefore gives a positive quadratic or higher leading term for every regular $H>\tau$.
The missing step must exploit information that separates the actual Möbius coefficients
from this class of perturbations.

## Verification scope

[HankelMobiusGCD.lean](Analysis/HankelMobiusGCD.lean) contains the exact inversion,
the signed remainder (3) and the conditional transfer from the leading-term inputs.
The estimates (1), (4), the perturbation example and the identification of $B_5$
with the difference $B$ are on paper. The [catalog](THEOREM_CATALOG_MOBIUS_CONTINUOUS_20261221.md)
records the open assumptions.
