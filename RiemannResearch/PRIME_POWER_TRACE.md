# Prime-power Parseval tests for every zeta multiplicity

**Status.** The transfer theorems use RH and the linear explicit formula.
The estimates at arbitrarily small steps remain open. The proof below of
the linear formula and the converse approximation arguments are on paper.
No independence of ordinates, pair correlation conjecture, or simplicity
hypothesis enters the transfer.

## 1. What is counted

Index the distinct nontrivial zeros by $\rho=1/2+i\gamma$, with both
signs included, and let $m_\gamma$ be the analytic order. Write
$d_\gamma=1/4+\gamma^2$, $a_\gamma=m_\gamma/d_\gamma$, and
$C=2+\gamma_E-\log(4\pi)$. Hadamard's product gives

$$
 C=\sum_{\text{occurrences}}\frac1{d_\gamma}
  =\sum_{\gamma\ {\rm distinct}}a_\gamma
  =2\sum_{\gamma>0\ {\rm distinct}}\frac{m_\gamma}{d_\gamma}.
$$

Indeed the logarithmic derivative of $(s-\rho)^m$ has residue $m$.
The last factor two accounts for conjugation. Even a hypothetical triple
zero contributes three copies of $1/d_\gamma$ at its own ordinate.
This product identity does not restrict $m$ to the set $\{1,2\}$.

To separate the implications, consider the order-one entire function

$$
 F(s)=\frac12\left(\frac{\cosh(a(s-1/2))}{\cosh(a/2)}\right)^3 .
$$

It has $F(s)=F(1-s)$, $F(0)=F(1)=1/2$, and all zeros are on the
critical line with multiplicity three. Its paired Hadamard product gives

$$
 \sum_{\gamma\ {\rm distinct}}\frac{3}{1/4+\gamma^2}
 =2F'(1)/F(1)=6a\tanh(a/2),
 \qquad \gamma=(k+1/2)\pi/a,\quad k\in\mathbb Z.
$$

The right side increases continuously from zero to infinity for $a>0$.
Choosing it equal to $C$ matches even the scalar normalization. This
example tests the product, symmetry, location and constant alone. It
does not have the zeta Euler product or its zero counting asymptotic.

For a fixed ordinate the square of the sum of $m$ coincident amplitudes
counts $m^2$ ordered pairs. Deleting the $m$ identical-index pairs
leaves $m(m-1)$. Our target is

$$
 \Delta=\sum_\gamma m_\gamma(m_\gamma-1)/d_\gamma=0.
$$

### Equidistribution can coexist with a triple zero

The classical [Hlawka theorem, as reviewed by Ford and Zaharescu, §1](https://arxiv.org/abs/math/0405459)
says that for fixed $\alpha\ne0$ and an interval $I\subseteq[0,1)$,

$$
 \frac{\sum_{0<\gamma\le T}m_\gamma
       \mathbf1_I(\{\alpha\gamma\})}
      {\sum_{0<\gamma\le T}m_\gamma}\longrightarrow |I|.
$$

One can preserve **all** these limits and the exact constant simultaneously.
Choose three consecutive positive simple ordinates $a<b<c$, for example
within the verified range in §6. Put $w(t)=1/(1/4+t^2)$ and take the unique
$g\in(a,c)$ satisfying

$$
 3w(g)=w(a)+w(b)+w(c),\qquad
 g=\sqrt{\frac{3}{w(a)+w(b)+w(c)}-\frac14}.
$$

Replace $a,b,c$ by $g,g,g$ and reflect this change on the negative side.
This preserves $N(T)$ for every $T\ge c$ and changes any numerator above by
a fixed constant of absolute value at most 3. Thus all the limiting frequencies
remain the same, even simultaneously for any fixed finite set of phases on a
torus. The Hadamard sum is exactly preserved. The excess **increases** by
$12w(g)>0$ across both signs. Even if the distinct ordinates alone are
equidistributed, finite changes preserve that property too.

There is a corresponding order-one entire function. For $z=s-1/2$ set

$$
 \widetilde\xi(s)=\xi(s)
 \frac{(z^2+g^2)^3}{(z^2+a^2)(z^2+b^2)(z^2+c^2)}
 \frac{(1/4+a^2)(1/4+b^2)(1/4+c^2)}{(1/4+g^2)^3}.
$$

The apparent poles cancel, reflection and conjugation remain valid,
and the normalization at $s=0,1$ is unchanged. This is a comparison
function. Its construction does not preserve the zeta prime formula.
The point is to distinguish what follows from equidistribution and
Hadamard's scalar identity from what requires additional arithmetic.

## 2. The prime-power basis and one linear identity

For each prime work in the square-summable exponent coordinates. The unit
Euler logarithm has entries $v_k=c/k$, $c=\sqrt6/\pi$. For $x\ge1$ set

$$
 d_{p,k}(x)=k\log p\,(p^{-k}-x^{-1})_+,\qquad
 P(x)=c^{-1}\sum_p\langle d_p(x),v\rangle
     =\sum_{n\le x}\Lambda(n)(1/n-1/x).
$$

These are finite vectors. Completing $v$ to a local orthonormal basis
preserves every local norm by Parseval. The sum of the first coordinates
still has cross terms between different primes. Local orthogonality supplies
no operation for discarding them.

Let $x=e^{|t|}$ and $J(r)=(r-1)\log(1-r)+(r+1)\log(1+r)-2r$
with $0\log 0=0$. Define

$$
 B(t)=\sqrt x\,(1+\gamma_E+P(x)-|t|)
     -\frac{\log(2\pi)}{\sqrt x}-\frac{\sqrt x}{2}J(1/x).
 \tag{1}
$$

At zero this gives $C$. Under RH,

$$
 B(t)=\sum_\gamma a_\gamma e^{i\gamma t}
     =\sum_\gamma a_\gamma\cos(\gamma t).
 \tag{2}
$$

In Lean the equivalent real statement with phase offset $\alpha$ is
$\sum a_\gamma\cos(\gamma t+\alpha)=B(t)\cos\alpha$.

Here is a derivation using a smoothed version of
[von Mangoldt's explicit formula, §13](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=200).
For $x>1$, Perron inversion for $P(x)$ uses
$-(\zeta'/\zeta)(s)x^{s-1}/[s(s-1)]$ on $\Re s=2$.
The weight vanishes at the moving endpoint, including when $x$ is a prime power.
The residue at 1 is $\log x-1-\gamma_E$, the residue at 0 is
$\log(2\pi)/x$, and each nontrivial zero gives $a_\gamma x^{\rho-1}$.
The trivial zeros contribute
$-\sum_{k\ge1}x^{-2k-1}/[2k(2k+1)]=J(1/x)/2$.
For fixed left edge $-2K-1$, take horizontal edges tending to infinity
at distance $\gg1/\log T$ from zero ordinates, possible by the local
zero count. The standard local partial-fraction estimate gives
$O_K(\log^2 T)$ for the logarithmic derivative there, so the horizontal
integrals disappear. On the left edge the functional equation gives
$O(\log(2+K+|t|))$. The remaining integral vanishes as $K$ grows.
The zero series is absolutely convergent by the zero count. Rearrangement
and conjugation now give (2), including $t=0$ by continuity. See also the
[completed product normalization](https://maths-people.anu.edu.au/brent/pd/Brent-NTDU9.pdf#page=4).

## 3. A finite Parseval calculation

A row consists of finitely many prime powers $q$ and weights $w_q\ge0$,
$\sum_q w_q=1$. The unit vectors $(\sqrt{w_q}q^{iu})_q$ have squared
overlap

$$
 K_r(u-v)=\left|\sum_q w_q q^{i(u-v)}\right|^2
  =\sum_{q,l}w_qw_l\cos((u-v)\log(q/l)).
$$

Thus $0\le K_r\le1$ and $K_r(0)=1$. Conjugating the vectors by any
blockwise unitary change of the prime-power basis preserves these overlaps.

Use $h>0$ and put

$$
 B_h(t)=\frac14 B(t)+\frac{2B(t)-B(t+h)-B(t-h)}{h^2},
 \quad
 b_h(g)=\frac{1/4+g^2\operatorname{sinc}^2(gh/2)}{1/4+g^2},
$$

where $\operatorname{sinc}(z)=\sin(z)/z$ by continuous extension.
Then $0<b_h\le1$, $b_h(g)\to1$ at each fixed $g$, and the mass of
$B_h$ at $\gamma$ is $m_\gamma b_h(\gamma)$. Its total mass is at most
$(1/4+4/h^2)C$.

Write $t_{ql}=\log(q/l)$. Define two tests using finite prime-power sums.

$$
 \begin{aligned}
 P_{r,h}(u)&=\sum_{q,l} w_qw_l B_h(t_{ql})\cos(ut_{ql}),\\
 T_{r,h}&=\sum_{q,l} w_qw_l B(t_{ql})B_h(t_{ql}).
 \end{aligned}
$$

For example $h=\log(1+1/H)$ with $H\ge1$ and sites at most $X$
requires only prime powers through $2X$ in (1). Applying (2) once and
then twice gives

$$
 \begin{aligned}
 P_{r,h}(u)&=\sum_\lambda m_\lambda b_h(\lambda)K_r(\lambda-u),\\
 T_{r,h}&=\sum_\gamma a_\gamma P_{r,h}(\gamma)\\
 &=\sum_\gamma \frac{m_\gamma^2 b_h(\gamma)}{d_\gamma}
 +\sum_{\gamma\ne\lambda}a_\gamma m_\lambda b_h(\lambda)K_r(\lambda-\gamma).
 \end{aligned}\tag{3}
$$

All terms in these spectral sums are nonnegative. For fixed $h$ the
double sum converges absolutely by the two total-mass bounds. Equivalently
$T_{r,h}$ is the trace of the product of the two Gram matrices with entries
$\sqrt{w_q w_l}B(t_{ql})$ and $\sqrt{w_q w_l}B_h(t_{ql})$.

The uniform bound on the peak can also be written as a finite-dimensional
optimization. Give each prime in the row a phase $\omega_p$ on the unit
circle and put $\omega_{p^k}=\omega_p^k$. Then

$$
 \sup_{u\in\mathbb R}P_{r,h}(u)=
 \max_{\omega}\sum_{q,l}w_qw_l B_h(t_{ql})\Re(\omega_q\overline{\omega_l}).
$$

Unique factorization gives rational independence of the distinct prime
logarithms. The continuous Kronecker theorem makes the phases
$(p^{iu})_p$ dense in this finite torus. Continuity proves the equality.
In particular different powers of the same prime share one free phase.

## 4. How much do we have to prove?

Each of the following arithmetic estimates, at arbitrarily small positive
$h$ with the row allowed to change, implies simplicity under (2) and RH.

* **TraceCap** asks for a row with $T_{r,h}\le C$.
* **PeakCap** asks for a row with $P_{r,h}(u)\le3/2$ for every real $u$.

For the first test restrict the diagonal of (3) to an arbitrary finite
set $F$ of ordinates and let $h\to0$. This yields
$\sum_{\gamma\in F} m_\gamma^2/d_\gamma\le C$.
A single repeated zero in $F$ forces the partial sum of the linear
masses below $C$ by at least $m_\gamma(m_\gamma-1)/d_\gamma$ for
every larger set. This contradicts (2) at zero. For the second test,
$P_{r,h}(\gamma)\ge m_\gamma b_h(\gamma)$ forces
$m_\gamma\le3/2$ for each fixed ordinate. Integrality finishes the proof.
Both arguments avoid assuming a mean-square formula or even convergence
of the series of squared multiplicities.

In particular, writing $\tau_h=\sum_\gamma a_\gamma(1-b_h(\gamma))$,
we obtain the exact comparison

$$
 T_{r,h}-C=
 \sum_\gamma\frac{m_\gamma(m_\gamma-1)b_h(\gamma)}{d_\gamma}
 -\tau_h+
 \sum_{\gamma\ne\lambda}a_\gamma m_\lambda b_h(\lambda)K_r(\lambda-\gamma).
$$

The allowance $\tau_h$ tends to zero by dominated convergence. The last
sum can be made arbitrarily small at each fixed $h$, as shown below.
The first term is independent of the row.

## 5. What optimizing the row achieves

Take the sites through $X$ with $w_q=(\Lambda(q)/q)/L_X$,
$L_X=\sum_{n\le X}\Lambda(n)/n$. The RH prime number theorem gives
$\psi(x)=x+O(\sqrt{x}\log^2(2x))$. Partial summation against
$x^{-1+id}$ gives $L_X=\log X+O(1)$ and, for fixed real $d\ne0$,

$$
 \sum_{n\le X}\Lambda(n)n^{-1+id}
   =\int_1^X x^{-1+id}\,dx+O_d(1)=O_d(1).
$$

Indeed the boundary error is bounded and the integrated error is
majorized by a constant times $(1+|d|)\int_1^\infty x^{-3/2}\log^2(2x)\,dx$.
Thus $K_{r_X}(d)\to0$ at every nonzero difference. For fixed $h>0$,
dominated convergence in (3) gives the sharp identity

$$
 \lim_{X\to\infty}T_{r_X,h}=\inf_r T_{r,h}
    =\sum_\gamma m_\gamma^2 b_h(\gamma)/d_\gamma .
$$

As $h\downarrow0$ the right side tends to $C+\Delta$ by the bound
$b_h\le1$ and approximation by finite subsums, even as an extended limit.
Changing bases cannot reduce this diagonal.

We can also optimize uniformly in the real probe.

$$
 \lim_{X\to\infty}\sup_{u\in\mathbb R}P_{r_X,h}(u)
   =\inf_r\sup_{u\in\mathbb R}P_{r,h}(u)
   =\sup_\gamma m_\gamma b_h(\gamma).
 \tag{4}
$$

The lower bound uses the probe at each ordinate. For the upper bound
discard a tail of total smoothed mass less than $\varepsilon$ at fixed
$h$. On a fixed head of $k$ distinct frequencies, the Gram matrix of the
unit vectors has diagonal 1 and off-diagonal modulus at most $\eta_X\to0$.
Its largest eigenvalue is at most $1+(k-1)\eta_X$ by the row-sum bound.
The sum of squared overlaps with **any** unit probe is therefore at most
$1+(k-1)\eta_X$. Apply this to the probe at $u$, multiply by the
largest smoothed mass, and add back at most $\varepsilon$ for the tail.
Then take $X\to\infty$ followed by $\varepsilon\downarrow0$.

If every zero is simple, $b_h(\gamma)<1$ at each ordinate for $h>0$
since $\gamma\ne0$ (the alternating eta series at $1/2$ is positive).
Consequently the limiting trace is strictly less than $C$ and (4) is
at most one. Both tests then hold for some finite common row at every
fixed $h>0$. This proves the converses on paper. Using that conclusion
to justify either bound in the forward proof would be circular.

## 6. How far can we bound the tests?

The elementary bound from (3) is
$P_{r,h}(u)\le(1/4+4/h^2)C$. For $h\ge1/2$ this is at most
$65C/4<1$ because $C<1/20$, hence $T_{r,h}\le C$ for every row.
This calculation is formalized with the numerical bound on $C$ explicit.

Here is a stronger **finite range result on paper**. Use the published
[Platt–Trudgian verification, Bull. Lond. Math. Soc. 53 (2021)](https://doi.org/10.1112/blms.12460)
of simplicity through $H=3\cdot10^{12}$. For $t=|\gamma|\ge H$ we first prove under RH that

$$
 m_\gamma\le M(t):=\frac{7}{10}\left(\frac12\log t+3.8\right).
 \tag{5}
$$

Take $\sigma=6/5$ and $s=\sigma+it$. The paired product of the
[completed function](https://dlmf.nist.gov/25.4.E4) gives

$$
 \frac{m_\gamma}{\sigma-1/2}
 \le\sum_\lambda\frac{(\sigma-1/2)m_\lambda}
 {(\sigma-1/2)^2+(t-\lambda)^2}
 =\Re\frac{\xi'}{\xi}(s).
$$

Here are explicit estimates for the right side.

* The absolute value of $\zeta'/\zeta(s)$ is bounded by
  $-\zeta'/\zeta(\sigma)$ by the von Mangoldt series. Convexity on
  each unit interval gives $\zeta(\sigma)\ge 1/(\sigma-1)+1/2=11/2$.
  Also, on $[n-1,n]$ for $n\ge2$, $\log n\le\log x+1/x$.
  Hence $-\zeta'(\sigma)\le\int_1^\infty(\log x+1/x)x^{-\sigma}dx
  =25+5/6$. Their quotient is at most $155/33<4.7$.
* Put $a=3/5$, $y=t/2$, $f(x)=x/(x^2+y^2)$. The
  [digamma expansion](https://dlmf.nist.gov/5.7.E6) gives
  $\Re(\Gamma'/\Gamma)(a+iy)=\lim_N(\log N-\sum_{n=0}^{N-1} f(n+a))$.
  Replacing the sum by $\int_a^{N+a} f(x)\,dx$ costs at most the
  total variation of $f$ on $[0,\infty)$, equal to $1/y$. The upper
  bound is $\tfrac12\log(a^2+y^2)+1/y\le\log(t/2)+0.001$.
* The two rational terms $1/s+1/(s-1)$ have total modulus below
  $0.001$. Including the $-\tfrac12\log\pi$ term gives
  $\Re(\xi'/\xi)(s)\le\tfrac12\log t+4.7+0.0015-\tfrac12\log(2\pi)
   <\tfrac12\log t+3.8$.

This proves (5). In particular $\Delta$ is finite by the usual zero
count. Now $M(3H/2)<12.88$ since $\log(3H/2)<29.2$, so integrality
gives $m_\gamma\le12$ for $H\le t\le3H/2$. If $v=th/2$ then
$b_h(t)\le\operatorname{sinc}^2(v)+1/(4t^2)$. The sinc function
decreases on $[0,\pi]$ and has absolute value at most $1/4$ for
$v\ge\pi$ (use $|\sin v|\le v-\pi$ up to 4 and then $|\sin v|\le1$).
Thus on this height interval we have the following two bounds.

* At $h\ge1.6\cdot10^{-12}$ we have $v\ge2.4$ and
  $m_\gamma b_h(\gamma)\le12((0.68/2.4)^2+1/(4H^2))<1$.
* At $h\ge1.5\cdot10^{-12}$ we have $v\ge2.25$ and
  $m_\gamma b_h(\gamma)\le12((0.783/2.25)^2+1/(4H^2))<3/2$.

The sine bounds follow by applying $z-z^3/6+z^5/120$ at
$z=22/7-2.4$ and $22/7-2.25$ respectively, using $\pi<22/7$.
For $t\ge3H/2$ the decreasing majorant
$(1/4+4/h^2) M(t)/t^2$ gives the same strict bounds at the left
endpoint since $12.88/3.6^2<0.994$ and $12.88/3.375^2<1.14$.

Below $H$ all the smoothed masses are strictly less than one. By (4),
a finite row satisfies the peak inequality at every fixed
$h\ge1.5\cdot10^{-12}$. For each $h\ge1.6\cdot10^{-12}$ we can get
$\sup_u P_{r,h}(u)<1$ and hence $T_{r,h}<C$ on the same row.
The row size may depend on $h$. This argument uses the external
finite-height verification and does not supply arbitrarily small steps.

## 7. Why a character average does not immediately close the gap

Consider an ERH approach using Dirichlet characters modulo $Q$.
Let $S$ consist of $r\ge1$ distinct prime powers coprime to $Q$, and take any
probability weights $\nu_\chi$ on the characters, with principal weight
$\nu_0$. For $A(n,l)=\sum_\chi\nu_\chi\chi(n)\overline{\chi(l)}$,

$$
 \nu_0 r^2+\sum_{\chi\ne\chi_0}\nu_\chi
     \left|\sum_{n\in S}\chi(n)\right|^2
 =r+\sum_{n\ne l\in S}\Re A(n,l).
$$

If every off-diagonal real part is at most $\delta$, then
$\nu_0\le1/r+(1-1/r)\delta$. Exact orthogonalization thus leaves
at most $1/r$ of the principal character in this positive average.
Recovering a sharp bound for the principal character requires further
information about the nonprincipal terms. This algebraic loss persists
under ERH. It concerns this averaging argument only.

## 8. Verification boundary

[PrimePowerTrace.lean](Analysis/PrimePowerTrace.lean) uses the actual
nontrivial zeta zeros and their analytic orders from
[SelbergSharp.lean](Analysis/SelbergSharp.lean). It proves the copy
identities, preservation of a limiting frequency under a constant count
change, the scalar triple collision, overlap formula, spectral expansions, diagonal inequalities,
conditional vanishing and simplicity, and the coarse bound in §6.
The linear identity (2) is the explicit hypothesis named `Explicit`.
The derivation of (2), row optimization, converse, finite-height
improvement, and character calculation are paper arguments.
An independent proof of either arithmetic inequality at arbitrarily
small steps is still required.
