# The shared-height curvature test and extra primes

**Scope.** This note continues equations (15)–(22) of *Zeta ordinates and
Pareto Fredholm determinants* (26 December 2026). It does not assume GUE.
There is a positive lower bound for every fixed nonzero test, and agreement
to every algebraic order for broad tests after the height limit. Neither gives
the required sharp inequality for a general fixed test. Section 5 identifies
the missing signed prime products. The results below use RH, so also hold
under RH, GRH and simplicity. No step here extracts a new correlation estimate
from GRH or simplicity.

[TwoScaleCurvature.lean](TwoScaleCurvature.lean) proves the analytic
implication from the scaled lower test for probability laws with converging
first moments. Its assumptions are explicit. The zero and prime estimates
and use of external correlation theorems below are paper arguments.

## 1. Normalization and exact signed terms

Write $D=\log T$, $L=D^2$, $Y$ uniform on $[T,2T]$, and
$\Xi_T=\sum_\gamma\delta_{D(\gamma-Y)/(2\pi)}$, with both signs and analytic
multiplicity. Use $\widehat h(u)=\int h(x)e^{-2\pi iux}\,dx$ and
$S(x)=\sin(\pi x)/(\pi x)$ with $S(0)=1$. For real $h$ of bounded Fourier
bandwidth put

$$
 P_T(h;y)=\widehat h(0)-\frac{2}{D}\Re\sum_p
  \frac{\log p}{\sqrt p}\widehat h(\log p/D)\,p^{-iy}.
$$

The polynomial in equation (17) uses $h=f*\kappa_D$. Here $f\ge0$ is smooth
and compactly supported, $m=\lceil D\rceil$, and
$\kappa_D=c_D D S(Dx/4)^4 S(Dx/(2m))^{2m}$ has integral one. Its support in
frequency is $[-D,D]$, so the cutoff is $X=e^L$. Let $V_T=[P_T(h;Y)]_+$.
For $\eta_D(v)=\kappa_D(v/D)/D$ the identity

$$
 \Xi_T(h)=D\int f(x)\sum_\gamma\eta_D\left(
   \frac{L}{2\pi}(\gamma-Y-2\pi x/D)\right)\,dx
$$

uses the same height in all summands. The theorem **smoothing** checks the
finite version with arbitrary labels. Tonelli gives the nonnegative infinite
version.

For clarity, the exact [Guinand–Weil formula, Lemma 4](https://arxiv.org/abs/1008.4970)
applied to $H(r)=h(D(r-y)/(2\pi))$ gives under RH

$$
 \Xi_{T,y}(h)-P_T(h;y)=H(i/2)+H(-i/2)
 +\frac1D\int h(u)\left[\Re\frac{\Gamma'}{\Gamma}
    \left(\frac14+\frac i2(y+2\pi u/D)\right)-\log\pi-D\right]du
 -\frac2D\Re\sum_{p,\ell\ge2}
 \frac{\log p}{p^{\ell/2}}p^{-i\ell y}\widehat h(\ell\log p/D).
$$

The last sum ranges over all primes and exponents $\ell\ge2$. The squared
norm of the complex square contribution $\sum_p b_p p^{-2iY}$ is exactly

$$
 \sum_p |b_p|^2+\sum_{p\ne q} b_p\overline{b_q}
 W_T(2\log(p/q)),\qquad
 W_T(v)=\frac1T\int_T^{2T} e^{-iyv}dy,\quad
 b_p=\frac{\log p}{Dp}\widehat h(2\log p/D).
$$

The diagonal is $O_f(D^{-2})$. For $N=\sqrt X$ the absolute off-diagonal is
$\ll_f (TD^2)^{-1}\sum_{n\le N}\log^2(2n)\sum_{j<n}1/(j(n-j))
\ll_f D^6/T$, using $|W_T(v)|\le\min(1,2/(T|v|))$.
Higher powers cost $O_f(1/D)$ absolutely. The gamma term is $O_f(1/D)$ by
Stirling and bounded first absolute moments. At the poles the two sinc powers
give the bound $O_f(D e^{D^2/2}(C/(D^2T))^4(Cm/(D^2T))^{2m})$.
Finally $\kappa_D(x)\ll D(1+D|x|)^{-4}$, so $\|h-f\|_1\ll_f1/D$.
For all integrable probes with a first absolute moment, Riemann–von Mangoldt
and center averaging give
$\mathbb E\Xi_T(|a|)\ll\int |a(u)|(1+\log(2+|u|)/D)\,du$.
Thus $\mathbb E|V_T-\Xi_T(f)|\ll_f 1/D$.

For **fixed** real Schwartz $h$ with $\operatorname{supp}\widehat h\subset[-B,B]$
one gets $\|P_T(h;Y)-\Xi_T(h)\|_r=o(1)$ for every fixed finite $r\ge1$.
The pole terms are $O_{h,j}(T^{B/2}(TD)^{-j})$ by integration by parts
with $j>B+2$. The square contribution has the vanishing second moment just
estimated and is bounded uniformly by Mertens' first theorem, since now
$\log N=O_B(D)$. Interpolation proves the claim. The fixed-band argument
does not justify high moments for the growing cutoff.

## 2. The exact conditional implication

For a real probability law $\nu$ let $Z=x_+$, $C_\nu(s)=\int Z^2 e^{-sZ}d\nu$
and $M_\nu=\int Z\,d\nu$. For a second such law $\rho$ the identities are

$$
 \int_0^\infty C_\nu=M_\nu,\quad
 1-\mathbb E_\nu e^{-Z}=\int_0^\infty\min(1,s)C_\nu(s)\,ds,\quad
 \|C_\nu-C_\rho\|_1=M_\nu-M_\rho+2\int(C_\rho-C_\nu)_+.
$$

The first two follow by integrating the scalar exponential and using
Tonelli. The third is the positive-part identity. The Laplace difference
is bounded by the left side of the last identity. If $M_{\nu_T}\to M_\rho$
and $\liminf_T C_{\nu_T}(s)\ge C_\rho(s)$ for each $s>0$, then dominated
convergence with majorant $C_\rho$ kills the final integral.

Take $\nu_T$ to be the law of the signed polynomial and $\rho$ the law of
$\Xi_{\sin}(f)$. For the finite determinant in the question, the centered
$\log p/p$ weights on $0<\log p\le L$ have distribution function within
$O(1/L)$ of uniform in $\log p/L$, by Mertens. Coupling by inverse CDF,
the coupled unit-band waves on any bounded window differ by $O_W(1/L)$ in
$L^2$. The trace norm of the difference of their rank-one products is
bounded by the sum of their norms times their distance. Integrating and
using locally uniform Fredholm continuity for complex $s$ gives convergence
of the second derivative for the multiplier $1-e^{-sf}$ by Cauchy's formula.
Hence the comparator for $sf$ converges to $s^2 C_\rho(s)$.
The first moments match by the preceding estimate and Riemann–von Mangoldt.
The theorem **laplace_of_scaled_deficit** handles this moving comparator.
The theorem **prime_laplace_of_deficit** specializes this result to the
signed sum at $y=T(1+u)$ for uniform $u\in(0,1]$. The cutoff $N(T)$ and
Fourier transform $H_T$ are parameters. Here take $N(T)=\lfloor e^{D^2}\rfloor$
and $H_T=\widehat{f*\kappa_D}$.
The final process interpretation uses the Laplace criterion, see also
[Arias de Reyna and Rodgers](https://arxiv.org/abs/2311.13441).
The lower estimate in this application is still required.


## 3. A positive lower bound at fixed width

Write $F(v)=v_+^2e^{-v_+}$. It is bounded by $4/e^2$ and Lipschitz
by differentiation on the positive axis. For $a,v\ge0$ and any real $b$,

$$
 F(v)-e^{-b}((2a+ab)v-av^2-a^2)
 =(ve^{-v/2}-ae^{-b/2})^2+
  2av e^{-b}(e^{(b-v)/2}-1-(b-v)/2)\ge0.
$$

The theorems **quadratic_minorant**, **positive_floor** and **prime_floor**
prove the inequality and its integrated versions, the last with the actual
finite prime sum and dyadic height. In particular for $Z\ge0$ with mean
$a>0$ and second moment at most $ab$, one has $\mathbb EF(Z)\ge a^2e^{-b}$.

For nonzero $f$ let $a=\int f$ and choose nonnegative real Schwartz
$G\ge f$ with $\operatorname{supp}\widehat G\subset(-1,1)$. A sufficiently
broad rescaling of a squared band-limited bump nonzero at zero, times a
large constant, works. The restricted two-point theorem applied to
$f(x)G(y)$ gives

$$
 \limsup_T \mathbb E\Xi_T(f)^2
 \le \lim_T \mathbb E[\Xi_T(f)\Xi_T(G)]
 = K(f,G)=a\int G+\int |\xi|\,\widehat f(\xi)\overline{\widehat G(\xi)}\,d\xi .
$$

Indeed the diagonal is $\int fG$, and the factorial contribution integrates
$f(x)G(y)(1-S(x-y)^2)$. Use $\widehat{S^2}=(1-|\xi|)_+$.
One can first truncate $\widehat f$ smoothly at arbitrarily large radii.
On the zero-total-frequency plane only frequencies inside the support of
$\widehat G$ occur. The moment bounds below justify removing this cutoff.
Section 1 and the Lipschitz estimate now give

$$
 \liminf_T \mathbb E F(P_T(f*\kappa_D;Y))
 \ \ge\ a^2\exp(-\inf_{G\ge f} K(f,G)/a)>0
$$

with the indicated bandwidth restriction on the infimum. This does not
establish the sharp sine value. The moment estimate is applied to the zero
statistic before transferring the bounded response to the prime sum.

### Justification for restricted moments in these coordinates

Use [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123)
under RH. Here are details accounting for the different unfolding. For any
fixed integer $r\ge1$ and all unit cells $[j,j+1]$,
$\|\Xi_T([j,j+1])\|_r\ll_r 1+\log(2+|j|)$.
For $|j|\le T$ dominate the count by a translate of a nonnegative Schwartz
function at least one on $[0,1]$, of bandwidth $\delta<1/(4r)$.
The explicit formula at the shifted center has $O_r(1)$ non-prime terms
uniformly, since the center stays comparable to $T$. For the prime part its
$r$th complex power is a Dirichlet polynomial of length $M\le T^{r\delta}$.
Unique factorization bounds the squared coefficient sum by
$r!(\sum |a_p|^2)^r=O_r(1)$, with $a_p$ the prime coefficients from
Section 1, by Mertens. The off-diagonal for the mean square is
$O((M/T)(\sum |a_n^{(r)}|)^2)=O_r(M^2/T)$ by the spacing of integer
logarithms. For $|j|>T$ the ordinary unit-height zero count suffices.

These bounds give uniform integrability of fixed products of Schwartz probes
and uniform tail truncation by summing over cells. In the coordinates
$\theta(t)=t\log|t|/(2\pi)$ of the cited paper, a unit cell around
$\theta(Y)+j$ for $|j|\le T$ is covered by boundedly many ordinary cells
near the center $\theta^{-1}(\theta(Y)+j)$. This center has density $O(1/T)$
on an interval of comparable heights, so the same argument applies.
For larger $|j|$ use the ordinary unit-height bound away from the origin
and local finiteness near it. On compact sets
$\theta(\gamma)-\theta(Y)=D(\gamma-Y)/(2\pi)+O_W(1/D)$ and
$\theta'(Y)=(D+O(1))/(2\pi)$. Dyadic summation gives the cumulative
averages from the stated dyadic theorem, and subtraction gives the average
between $\theta(T)$ and $\theta(2T)$. Uniform integrability controls the
Jacobian error. This transfers the restricted factorial correlations.
For ordinary moments partition the labels by equality, multiplying the
probes on each block. The sum of the Fourier bandwidths cannot increase.

## 4. Agreement to every algebraic order for broad compact tests

Set $f_A(x)=A^{-1}f(x/A)$ for $A\ge1$. For every fixed $N\ge1$,

$$
 \limsup_{T\to\infty}\left|\mathbb E F(P_T(f_A*\kappa_D;Y))
     -\mathcal D_{L,f_A}''(1)\right|\ll_{f,N} A^{-N}.
$$

Here $\mathcal D$ is the weighted spatial determinant from (10) in the
source note. First take the height limit for each fixed $A$.

Choose an even integer $k\ge2N$. Let $\chi$ be real, even, smooth, equal to
one near zero and supported inside $(-1/k,1/k)$. Define
$\widehat g_A(\xi)=\widehat f(A\xi)\chi(\xi)$.
Fourier inversion with two integrations by parts gives for every fixed $M$
$$
 |g_A(x)-f_A(x)|\ll_{f,k,M} A^{-M}(1+|x|)^{-2}.
$$
The derivative losses in $A$ are absorbed by rapid decay away from zero.
The cell bounds in Section 3 and Minkowski transfer this estimate to
$L^k$ for both processes, uniformly in large $T$. The $L^k$ norms of the
original statistics are bounded in the height limsup uniformly in $A$.
For this last assertion each fixed cell has a bound independent of its
index once $T>|j|$, and $f_A$ occupies $O_f(A)$ cells with size $O_f(1/A)$.

The moments of the signed $g_A$ statistic through order $k$ converge to
the sine moments by the preceding restricted theorem, including all
partitions. The total bandwidth is at most one. Hence all moments of the
original $f_A$ statistic through $k$ agree to $O_{f,k,M}(A^{-M})$ in the
height limsup by telescoping products and Hölder.

For $Z=\Xi_{\sin}(f_A)$, the determinantal exponential formula and
$\log(1+u)\le u$ give
$$
 \log\mathbb E e^{t(Z-a)}
 \le\int(e^{tf_A}-1-tf_A)
 \le \tfrac12 t^2e^{|t|\|f_A\|_\infty}\int f_A^2 .
$$
For negative $t$ use the positive compression with multiplier $1-e^{tf_A}$.
Putting $t=\pm\sqrt A$ gives $\mathbb E|Z-a|^k\ll_{f,k} A^{-k/2}$.
The same bound holds in the height limsup for $\Xi_T(f_A)$ by the
moment comparison and evenness of $k$. Taylor expansion of $v^2e^{-v}$
about $a$ through order $k-1$ has remainder at most $C_k|v-a|^k$ on
$v\ge0$. Subtract expectations and use Sections 1–2 to obtain the claim.
This argument supplies no limit at $A=1$.


## 5. A fixed-polynomial-length arithmetic criterion

Fix one real nonnegative Schwartz probability density $\psi$ with
$\operatorname{supp}\widehat\psi\subset[-1/2,1/2]$, for instance a normalized
square of a real Schwartz function of bandwidth $1/4$. For integer $m\ge1$
and integer $n$ set $h_{m,n}(u)=\psi(mu-n)$. Poisson summation gives
$\sum_n h_{m,n}(u)=1$. For pairwise distinct $x_1,\ldots,x_k$ set
$n_j=\lfloor mx_j\rfloor$, $P_j=P_T(h_{m,n_j};Y)$.
Each polynomial uses only primes through $T^{m/2}$. A sufficient and
necessary target for the point-process conclusion, under RH, is

$$
 \liminf_{m\to\infty}\liminf_{T\to\infty}
 m^k \mathbb E\prod_{j=1}^k P_j
 \ \ge\ \det[S(x_i-x_j)]_{i,j\le k}
 \qquad(k\ge 2,\ \text{almost every such tuple}). \tag{A}
$$

**Proof.** Section 1 and Hölder replace the prime polynomials by zero
statistics in the inner limit. The local bounds in Section 3 imply tightness
of the translated point measures by the usual compact exhaustion criterion.
Take any subsequential law $\Xi$. The same bounds and truncation give
convergence of all fixed Schwartz mixed moments along this subsequence.
They also give the restricted factorial correlations of $\Xi$.

For a nonnegative continuous $F_0$ compactly supported off the diagonals,
integrating the $m$-level zero expression for $\Xi$ against $F_0(x)\,dx$
amounts to testing its ordinary moment measure against
$$
 \sum_{\mathbf n\in\mathbb Z^k}
  \left(m^k\int_{\prod_j[n_j/m,(n_j+1)/m)}F_0(x)\,dx\right)
  \prod_j\psi(mu_j-n_j).
$$
This tends to $F_0(u)$ by the partition of unity and uniform continuity.
For domination, outside a fixed enlarged box in any coordinate the
one-dimensional sum over $|n|\le Cm$ is $O_{C,r}((1+|u|)^{-r})$ uniformly
in $m$, for any $r>1$, by summing the Schwartz tail. Inside the box use one.
The cell bounds justify dominated convergence. Fatou and (A) then give
domination of the sine factorial measure off the diagonals, hence everywhere
since the sine factorial measure gives them zero mass. This includes any
coincident distinct labels in $\Xi$.

For each compact box choose a nonnegative product of sufficiently broad
squared Schwartz bumps, positive on that box and with total Fourier
bandwidth less than two. Its integral against the difference is zero by
restricted correlations. The nonnegative difference therefore vanishes
on every box. The factorial measures determine the law here by the
sine Hadamard bound $\rho_k\le1$, which makes the inclusion-exclusion
series absolutely integrable on compact sets. Thus every subsequential
law is sine. Conversely, sine convergence and the moment bounds give
the sine ordinary moment for fixed $m$. In the outer limit all partitions
with a repeated index vanish by separation and Schwartz decay, even after
multiplication by $m^k$. The all-distinct term converges by the approximate
identity to the continuous sine determinant. This proves necessity.

### Exact signed remainder

Write $P_j=1/m+\sum_{p,\epsilon=\pm1} c_{jp\epsilon}p^{-i\epsilon Y}$
where $c_{jp,+}=-(\log p)\widehat h_{m,n_j}(\log p/D)/(D\sqrt p)$ and
$c_{jp,-}=\overline{c_{jp,+}}$. Expand the product over all choices, allowing
the constant term at any site. For each choice let $P,Q$ be the products
of primes with sign $+$ and $-$ respectively, with empty product one.
Its exact expectation is the coefficient product, including constants,
times $W_T(\log(P/Q))$ from Section 1. Let $O_{m,T}$ be the sum of all
terms with $P\ne Q$, **before** multiplication by $m^k$.

The balanced terms have exactly the independent uniform phase expectation.
At each fixed $m$ the largest coefficient is $O_m(1/D)$ and the sum of
squared coefficients is bounded by Mertens. Thus terms containing any prime
at least three times cost $o(1)$ in the balanced part, by bounding a higher
power sum by the squared sum times a power of the maximum. Unique
factorization leaves opposite-sign pairs. Dropping the distinctness
restriction between pairs costs the same vanishing error. Each pair has
limiting contraction
$$
 C(n_i-n_j)=\int_{\mathbb R}|u||\widehat\psi(u)|^2
                  e^{2\pi i(n_i-n_j)u}\,du .
$$
This follows by partial summation in $\sum_{p\le e^v}\log p/p=v+O(1)$.
The derivative jump at zero of $|u||\widehat\psi(u)|^2$ is two. Two
integrations by parts on the two half-lines and Riemann–Lebesgue on the
regular second derivative give
$C(d)=-1/(2\pi^2d^2)+o(d^{-2})$ as $|d|\to\infty$.
Consequently the scaled balanced part tends in the prescribed order to
$$
 W_k(x)=\sum_{\text{partial matchings }M}
           \prod_{\{i,j\}\in M}\frac{-1}{2\pi^2(x_i-x_j)^2}.
$$
The empty matching contributes one. The exact remaining lower target in
(A) is therefore $\det S-W_k(x)$ for $m^k O_{m,T}$. In particular, at
$k=2$ with $d=x_1-x_2\ne0$ it is
$$
 \liminf_m\liminf_T m^2 O_{m,T}
       \ge \frac{\cos(2\pi d)}{2\pi^2 d^2}. \tag{B}
$$
**pair_correction** verifies this trigonometric subtraction. The signed
inequality (B) is open. Higher orders are also required. Simplifying
$W_T$ to its value on equal products would lose exactly the effect being
sought.

## 6. Why restricted tests alone cannot settle (22)

The randomly translated half-lattice process in
[Lagarias and Rodgers, Theorem 4.7](https://arxiv.org/abs/1905.12123)
is simple, stationary of intensity one and matches the restricted correlations.
Choose a nonzero nonnegative smooth $f$ supported in an interval shorter
than $1/2$. There is at most one point there. Thus for this model
$\mathbb E F(\varepsilon\Xi(f))\le\varepsilon^2\int f^2$. For sine the
same quantity is at least
$$
 \varepsilon^2\left(\int f^2+
 \iint f(x)f(y)(1-S(x-y)^2)\,dx\,dy\right)
 -\varepsilon^3\mathbb E\Xi_{\sin}(f)^3 .
$$
The double integral is strictly positive, so for sufficiently small positive
$\varepsilon$ the model violates the lower bound. This example concerns
the statistical inputs alone. It does not satisfy a postulated arithmetic
identity with the zeta primes, and gives no counterexample to the proposed
implication from RH, GRH and simplicity.

**Verification boundary.** In addition to the results identified above,
**observed_det** proves (7) given a left inverse in finite coordinates.
The application still uses the analytic construction of those coordinates.
The Lean file does not formalize the explicit formula estimates, raw Mellin
limit, external correlation theorem, or the arguments of Sections 4–6
apart from the indicated algebra. No provider of (22) is asserted.
