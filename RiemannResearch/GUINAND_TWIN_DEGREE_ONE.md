# The signed mixed lower bound at degree one

The test is equation (3) of the user-provided *GuinandTwinBand.pdf*.
Write $M_X=M_{X,X^2}(1)$. The question is whether $M_X>1/2$ on arbitrarily large windows.
**This strict lower bound remains open.** We give an absolute comparison,
a lower bound approaching zero, and an independent evaluation of the
small-divisor contribution. The exact term whose cancellation would suffice
is identified below.

## 1. Fourier coordinates and signs

Put $T=X^2$, $h=1/(8X)$, $\omega=3T/2$. Take any fixed smooth complex
$\phi$ supported in $[-1,1]$ with $\phi(0)=1$. This includes the even cutoff
$b(1-v^2)/(b(1-v^2)+b(v^2-1/4))$ where $b(t)=e^{-1/t}$ for $t>0$
and $b(t)=0$ otherwise. For $X<n\le 2X+2$ use
$$
 H_X(s)=\int_{\mathbb R}\phi(v/h)e^{sv}\,dv,\qquad
 w_{i,n}=-\frac{\Re(n^{\rho_i}H_X(\rho_i-i\omega))}{\log n}
 \mathbf 1_{T<\gamma_i\le2T}.
$$
Use occurrence labels through $2T$, so each nontrivial zero has its analytic
multiplicity. Write $I_X$ for `CalibratedTwins.sites X`, with both endpoints
free of proper powers and prime divisors $q$ for which $q^{16}\le X$.
Define $R_n=\sum_i w_{i,n}$ and $S_X=\sum_{n\in I_X} R_n R_{n+2}$.
Under RH the weights use only ordinates since $n^{\rho_i}=\sqrt n\,e^{i\gamma_i\log n}$.

The [Pareto transform](Analysis/PrimeParetoInversion.lean) gives
$$
 1-\ell_T(d)=\frac{T^2}{T^2+d^2}
  =\int_{\mathbb R} e^{iud/T}\frac{e^{-|u|}}{2}\,du.
$$
The first equality is `kernel_eq` via `phaseLoss_eq` at log ratio one.
For the inverse representation expand the finite sums of real weights
$W_n(u)=\sum_i w_{i,n}\exp(iu(\gamma_i-\omega)/T)$.
Then
$$
 M_X=\int_{\mathbb R}\sum_{n\in I_X}W_n(u)\overline{W_{n+2}(u)}
              \frac{e^{-|u|}}2\,du
     =\sum_{n\in I_X}\sum_{i,j}w_{i,n}w_{j,n+2}(1-\ell_T(\gamma_i-\gamma_j)).
$$
Here $M_X=M_{X,X^2}(1)$, including identical and tied labels.
The positive measure gives a nonnegative **square** when the two channels
are equal. For the shift-two cross term the integrand can have either sign
in real part. In particular, a kernel positivity argument alone does not
supply a lower bound. The normalized raw Fourier means have their own
height limit. See [GuinandTwinBand](Analysis/GuinandTwinBand.lean)
for the separate $N(T)/T$ and $(N(T)/T)^2$ scalings.

## 2. The moving-window comparison in Lean

Let $C_X$ count actual twin starts in $(X,2X]$. Every such start survives.
For $P_n=\mathbf1_{n\text{ prime}}$, put $e_n=R_n-P_n$. The exact error is
$$
 M_X-C_X=\sum_{n\in I_X}
 (e_n P_{n+2}+P_n e_{n+2}+e_n e_{n+2})
 -\sum_{n\in I_X}\sum_{i,j}w_{i,n}w_{j,n+2}\ell_T(\gamma_i-\gamma_j).
$$
This follows from `exact_split` and `CalibratedTwins.signed_error`.
The unconditional [localized jump theorem](Analysis/LocalizedTwins.lean)
bounds the first sum in modulus by $|I_X|/X$ eventually.

For the last sum put $Q_i=1+((\gamma_i-\omega)/(8X))^2$. The sixth
derivative estimate and the zeroth-order Fourier bound give a constant
$A>0$ with $|\widehat\phi(z)|(1+(\Re z)^2)^2\le A$ for $|\Im z|\le1$
in the repository's angular convention. Under RH,
$$
 |w_{i,n}|Q_i^2\le L_X=\frac{2\sqrt X\,h A}{\log X},\qquad
 \ell_T(\gamma_i-\gamma_j)\le\frac{128}{X^2}Q_i Q_j.
$$
Because each unit interval has $O(\log T)$ occurrences in this cutoff,
grouping into cells of width $8X$ and summing the Cauchy profile yields
$\sum_i Q_i^{-1}\le C X\log X$. Thus the contribution per site is at most
$$
 \frac{128 L_X^2}{X^2}\left(\sum_i Q_i^{-1}\right)^2
 \le \frac{8 A^2 C^2}{X}.
$$
For each fixed primorial $P=\prod_{p\le Y}p$ and sufficiently large $X$,
quotient and residue counting gives $|I_X|\le(2X/P+1)\varphi(P)$.
First let $X\to\infty$, then $Y\to\infty$. Euler's product gives $|I_X|/X\to0$.
This proves, independently of any pair lower bound,
$$
 |M_X-C_X|\le (1+8 A^2 C^2)\frac{|I_X|}{X}=o(1),\qquad
 M_X\ge -(1+8 A^2 C^2)\frac{|I_X|}{X}.
$$
Consequently $M_X>1/2$ exactly when $C_X>0$ for each sufficiently large
window. Even a fixed $\epsilon>0$ with $M_X>\epsilon$ cofinally suffices.
The proof needs no uniform exchange of limits in the calibration degree.
It proves the absolute comparison needed for detection. The much sharper
expansion in the supplied PDF uses a separate shifted-test proof.

## 3. The strict sign as a comparison of two divisor sums

Let $m=p+2$ and let $\mathcal P_X^*$ consist of primes $X<p\le 2X$
with $m$ not a proper prime power. This removes all prime-power leakage.
Write $v_+=\max(v,0)$ and
$$
 U(m)=\sum_{d\mid m}\mu(d)\left(\tfrac12\log m-\log d\right)_+,\qquad
 V(m)=\sum_{d\mid m}\mu(d)\left(\log d-\tfrac12\log m\right)_+.
$$
For $m>1$, subtraction cancels the centering term because
$\sum_{d\mid m}\mu(d)=0$. The remaining sum is
$-\sum_{d\mid m}\mu(d)\log d=\Lambda(m)$. Define
$$
 A_X=\sum_{p\in\mathcal P_X^*}\frac{U(p+2)}{\log(p+2)},\qquad
 B_X=\sum_{p\in\mathcal P_X^*}\frac{V(p+2)}{\log(p+2)}.
$$
Here $B_X$ is signed. The exact finite identity is $A_X-B_X=C_X$.
Thus $M_X+B_X-A_X=o(1)$ under RH. For every sufficiently large
window the desired strict bound holds if and only if $B_X<A_X$.
See [GuinandTwinDivisors](Analysis/GuinandTwinDivisors.lean).

## 4. The independent small-divisor main term (paper proof)

Assume RH and Dirichlet GRH. Put $L=\log X$, $\ell=\log L$,
$D=\sqrt X/L^{10}$, $Q=\sqrt{2X+2}$ and
$$
 C_2=\prod_{p>2}\left(1-(p-1)^{-2}\right),\quad
 H_X=\sum_{X<p\le2X}\frac1{\log(p+2)},\quad E_X=\frac{X\ell^4}{L^4}.
$$
Here $H_X$ denotes a scalar prime sum, separate from the transform $H_X(s)$.
We obtain
$$
 A_X=2C_2 H_X+O(E_X),\qquad
 M_X=2C_2 H_X-B_X+O(E_X).
$$
In particular, $A_X\sim 2C_2 X/L^2$ by the prime number theorem. This
calculation does not assume the existence of any large prime pair.

**Removing the restriction on $p+2$.** For $m=q^j$ with $q$ prime,
only the divisors $1,q$ can contribute to $U(m)$. The normalized cost
is at most one. There are $O(\sqrt X\log X)$ such powers with $j\ge2$.
For $X>2$ all $m=p+2$ are odd. After restoring these exceptional rows,
the contribution is
$$
 \sum_{\substack{d\le Q\\d\ \mathrm{odd}}}\mu(d)
 \int_{(X,2X]} f_d(t)\,d\pi(t;d,-2),\qquad
 f_d(t)=\left(\tfrac12-\frac{\log d}{\log(t+2)}\right)_+.
$$
Each $f_d$ is nondecreasing and absolutely continuous on the interval.
We replace $d\pi(t;d,-2)$ by $d\pi(t)/\varphi(d)$.

**Up to $D$.** The usual GRH progression estimate gives discrepancy
$\pi(t;d,-2)-\pi(t)/\varphi(d)\ll\sqrt X L^2$ for $X\le t\le2X$ and
odd $d\le D$. The modulus one discrepancy is zero. See
[Ernvall-Hytönen and Palojärvi, Theorem 1](https://arxiv.org/abs/2003.01925).
Since $\sup f_d\le1/2$, partial summation costs $O(D\sqrt X L^2)=O(X/L^8)$
in total here.

**From $D$ to $Q$.** The fixed-residue theorem of
[Bombieri, Friedlander and Iwaniec as stated in Fiorilli, Theorem 1.2](https://arxiv.org/pdf/1108.0439#page=2)
gives, for every common $t\in[X,2X]$,
$$
 \sum_{\substack{D<d\le Q\\d\ \mathrm{odd}}}
 \left|\pi(t;d,-2)-\frac{\pi(t)}{\varphi(d)}\right|
 \ll \frac{X\ell^3}{L^3}.
$$
Indeed $\log Q/\log t=1/2+O(1/L)$ and
$\sum_{D<d\le Q}1/\varphi(d)\ll 1+\log(Q/D)\ll\ell$.
For the last bound, expand $d/\varphi(d)=\sum_{k\mid d}\mu^2(k)/\varphi(k)$
on each dyadic block and use $\sum_k\mu^2(k)/(k\varphi(k))<\infty$.
In this range $f_d(t)\ll\ell/L$ and $|f_d'(t)|\ll1/(XL)$ almost everywhere.
Integrate by parts at the common endpoints and sum absolute errors inside
the derivative integral. The total is $O(X\ell^4/L^4)$, with no maximum
over $t$ taken separately for each modulus.

**Main term.** For each prime row set $R=\sqrt{p+2}$. By
[Goldston and Yıldırım, Lemma 2.1 and (2.9)–(2.12)](https://emis.de/ft/19680#page=16)
with $j=1,k=2$,
$$
 \sum_{\substack{d\le R\\d\ \mathrm{odd}}}
       \frac{\mu(d)}{\varphi(d)}\log(R/d)
   =2 C_2+O(e^{-c\sqrt{\log R}}).
$$
Division by $\log(p+2)$ and summation over the prime rows proves the estimate.

**Dependence on GRH.** We used GRH only up to $D$. One may
replace it by Bombieri–Vinogradov in this paper argument. Here are details
to track the moving endpoint. Change $D$ to $\sqrt X/L^{20}$ everywhere,
which leaves the estimates for $D<d\le Q$ unchanged in order. For
$X/L^{12}\le s\le 2X$ apply (1) in the same paper of Fiorilli with
exponent $6$, since $D\le \sqrt s/(\log s)^{11}$. This bounds the sum of
absolute discrepancies for $\psi(s;d,-2)$ from $s/\varphi(d)$ by
$O(X/L^6)$ over odd $d\le D$. Replacing $\psi$ by the prime-only log sum
costs at most
$\sum_{q^j\le2X,\ j\ge2}\log(q)\tau(q^j+2)\ll X^{3/4}L^2$
over these moduli, by the elementary divisor bound $\tau(n)\ll n^{1/4}$.
Partial summation to $\pi$ at $t\in[X,2X]$ therefore gives total
absolute error $O(X/L^6)$ from the common main term
$\int_{X/L^{12}}^t ds/\log s$ divided by $\varphi(d)$. The discarded
initial counts cost $O((X/L^{12})\log X+D)$ by counting integers in
each progression. The modulus-one estimate converts the common main term
to $\pi(t)$ at an extra factor $O(L)$ from $\sum_{d\le D}1/\varphi(d)$.
The resulting $O(X/L^5)$ is enough after the same integration against
$f_d$. Thus the estimates for $A_X$ and the removed range of $B_X$
also hold unconditionally. The comparison with $M_X$ here still uses RH.

## 5. What is missing

A sufficient arithmetic saving, weaker than a fixed proportional saving, is
$$
 B_X\le 2C_2H_X-\eta(X) E_X
$$
on some sequence tending to infinity with $\eta(X)\to+\infty$.
The error above would then leave a positive main term tending to infinity.
This sufficient condition is stronger than the original requirement
$B_X<A_X$ on arbitrarily large windows. It is open here.

The single divisor $d=m$ contributes $\mu(m)/2$ to the normalized
large-divisor sum. Cancellation of this single term would still leave the
other divisors $\sqrt m<d<m$. Even an error of order $o(\pi(X))$ for the
single term need not be smaller than $X/L^2$. Inverting the Pareto multiplier
controls the accuracy of $M_X$ as a count, and does not control that signed
large-divisor sum independently.

## 6. Removing an entire range beyond the square root (paper proof)

Fix $0<\beta<1/2$, for instance $\beta=1/4$, and set
$Y=\sqrt X\exp(L^\beta)$. Define $B_X^{>Y}$ by restricting the divisors
in $B_X$ to $d>Y$. Then
$$
 M_X=2C_2 H_X-B_X^{>Y}+O_\beta(X L^{4\beta-4}).
$$
In particular, for $\beta=1/4$ we need only bound
$$
 B_X^{>Y}=
 \sum_{p\in\mathcal P_X^*}
 \sum_{\substack{k\mid p+2\\ k<(p+2)/Y}}
 \mu((p+2)/k)\left(\frac12-\frac{\log k}{\log(p+2)}\right).
$$
The contribution with $k=1$ remains. The other cofactors have size at most
$(2X+2)/Y$. A saving $B_X^{>Y} \le 2 C_2 H_X-\eta(X)X/L^3$
cofinally with $\eta(X)\to\infty$ would be enough. The saving is open.

To prove the estimate, restore the omitted prime powers as in section 4.
The moduli with nonzero weight for $B_X-B_X^{>Y}$ are odd and lie in
$(\sqrt X,Y]$. At a common $t$ the same fixed-residue theorem bounds
their total absolute discrepancy by $O_\beta(X L^{3\beta-3})$, since
$\theta-1/2=O(L^{\beta-1})$ and the reciprocal-totient sum is
$O(L^\beta)$. The positive-part weights now have sup norm
$O(L^{\beta-1})$ and derivative bounded a.e. by $O(1/(XL))$.
The replacement therefore costs $O_\beta(X L^{4\beta-4})$.

For the main term of each row write
$$
 F(R)=\sum_{d\le R,\ d\ \mathrm{odd}}\frac{\mu(d)}{\varphi(d)}\log(R/d),
 \qquad G(R)=\sum_{d\le R,\ d\ \mathrm{odd}}\frac{\mu(d)}{\varphi(d)}.
$$
At $R=\sqrt{p+2}$ the unnormalized main term of the removed range is exactly
$F(R)-F(Y)+\log(Y/R)G(Y)$. The first two constants cancel. Equations
(2.11)–(2.13) in the same Goldston–Yıldırım lemma make the remainder
$O((1+L^\beta)e^{-c'\sqrt L})$ uniformly. This proves the claimed cutoff
and leaves only the explicitly displayed signed correlation.

In particular for $\beta=1/4$, the comparison gives the one-sided bound
$
 \frac{B_X^{>Y}}{H_X}\le 2 C_2+O(1/L).
$
This follows already from $C_X\ge0$. If there were only finitely many twins,
the quotient would equal $2C_2+O(1/L)$ for all sufficiently large $X$.
Thus a strict deficit in its limit inferior would suffice. Conversely,
a sparse sequence with just one pair in a window would only change the
quotient by $1/H_X$, below the resolution of this asymptotic estimate.
The exact comparison in section 3 retains that resolution.
