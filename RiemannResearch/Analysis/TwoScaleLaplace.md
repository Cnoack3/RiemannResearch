# Comparing the two Laplace functionals

## Results

Assume RH. Write $L=\log T$, $\delta=2\pi/L$, and take $Y$ uniform on
$[T,2T]$. Use the actual zeta configuration $Z_T=\sum_\gamma
\delta_{(\gamma-Y)/\delta}$ with multiplicities. Independently of any
choice of coupling, let $M_T$ denote the prime Mellin projection process
from [the unfolding note](../RH/PrimeMellinUnfolding.md), centered at
$Y$, with $X=\exp(L^2)$ and **prime** spacing $2\pi/L^2$. Write $S$ for
the unit-intensity sine process. For a random measure $P$ put

$$
 {\cal L}_P(f)=\mathbb E \exp(-\int f\,dP).
$$

The expectations include the random center and, for $M_T$, conditional
projection sampling. All statements about $M_T$ use the paper proof of
the prime-scale sine limit in the preceding note. No zero statistics
conjecture is used.

1. For every integer $q\ge1$, $t\ge0$, and
   $f_q(x)=q^{-1}(\sin(\pi x/q)/(\pi x/q))^2$ with value $1/q$ at zero,

$$
 \limsup_{T\to\infty}|{\cal L}_{Z_T}(tf_q)-{\cal L}_{M_T}(tf_q)|
 \le \frac{1}{q!}\left(\frac{t^2}{12q^2}\right)^q.                 \tag{1}
$$

2. A different, fixed-width family consists of products of squared
   completed-zeta ratios. The mixed moments at all finite lists of
   rational shifts, for **one** positive width, determine the full
   limiting process. For one shift the sine prediction and a two-sided
   arithmetic bound are explicit. The residual is a positive mean square.
3. The fixed-test equality for all compact probes is open. Sending $q$
   to infinity changes $f_q$. A one-point ratio estimate does not specify
   mixed ratios.

[TwoScaleLaplace.lean](TwoScaleLaplace.lean) checks the signed Taylor
comparison, the limit implication with finite moment hypotheses, the
exact remaining-term criterion and the numerical budget.
[ReflectedRatio.lean](ReflectedRatio.lean) checks the projection algebra,
bounds on the remaining target and the conditional equivalence. The
number theory, operator limits and process reconstruction below are paper
arguments. GRH and simplicity are unnecessary for these results.

## 1. Signed comparison at finite order

For $x,c\le0$ and $n=2q-1$, the exact remainder at an intermediate
$y$ between $x$ and $c$ is

$$
 R_n(x)=e^x-e^c\sum_{j=0}^n (x-c)^j/j!
       =e^y(x-c)^{2q}/(2q)!.
$$

Consequently $0\le R_n(x)\le(x-c)^{2q}/(2q)!$. For two random
logarithms $x_1,x_2$ let $P_i$ be the expected Taylor polynomial and
$B_i=\mathbb E(x_i-c)^{2q}/(2q)!$. Then

$$
 \mathbb E e^{x_1}-\mathbb E e^{x_2}
   =P_1-P_2+\mathbb E R_n(x_1)-\mathbb E R_n(x_2),\qquad
 |\mathbb E e^{x_1}-\mathbb E e^{x_2}|\le |P_1-P_2|+\max(B_1,B_2).
$$

This is the single remainder budget in `one_budget`. If the first
$2q$ centered moments of the first law converge to the second law's,
the limiting upper bound is $B_2$. The second Laplace value may be
replaced by any sequence tending to it. Only bounded Laplace convergence
is needed on this third side. The exact equality of the remaining
expectations in the limit is necessary and sufficient.

### Transfer to the actual zeros

First take an even nonnegative Schwartz function $f$ with smooth Fourier
transform supported strictly inside $(-1/q,1/q)$. Use the convention
$e^{-2\pi i x u}$. Put $m=\int f$, $v=\int |u||\widehat f(u)|^2\,du$.
[Hughes and Rudnick, Theorem 1.1 and equations (1)–(2)](https://arxiv.org/abs/math/0208220)
give the following inputs at order $2q$.

* The zeta statistic $\sum f((\gamma-Y)/\delta)$ has moments through
  $2q$ tending to those of $N(m,v)$ under their height averaging with
  $H=T$. RH makes the observed statistic real and nonnegative.
* The corresponding CUE moments have the same limit. To pass to sine,
  unfold one period to $[-N/2,N/2)$ and periodize $f$ with period $N$.
  The unfolded CUE determinant densities on this period are bounded by
  one by Hadamard, and converge locally to the sine determinants.
  The periodized function there is bounded by $C_k(1+|x|)^{-k}$ uniformly
  in $N$ for $k>1$, by summing its translates. Expand a power by partitions
  of its indices and use dominated convergence on each distinct-index
  integral. Thus the sine statistic has these exact moments through $2q$.

Apply the comparison with $x=-t\int f\,dP$ and $c=-tm$.
The common limiting budget is $(t^2v/2)^q/q!$. For the uniform center,
take the Hughes–Rudnick weight to be $\mathbf1_{[0,1]}*\kappa_\epsilon$
where $\kappa_\epsilon$ is a Schwartz probability approximate identity
with compact Fourier support, obtained by squaring a real band-limited
Schwartz function and normalizing. The difference of Laplace averages
is at most the $L^1$ difference of the center densities. Take the height
limit first, then let $\epsilon\downarrow0$. This avoids any unproved
replacement of a high moment by a sharply cut off one.

### Endpoint and tails

The transform of $f_q$ is $(1-q|u|)_+$, so $m=1$, $v=1/(6q^2)$.
Approximate this tent by the convolution square of even nonnegative
smooth functions supported strictly inside $(-1/(2q),1/(2q))$
approaching $\sqrt q\,\mathbf1_{[-1/(2q),1/(2q)]}$ in $L^2$ and
with uniformly bounded total variation. The physical tests are squares
and converge in $L^1$ by Plancherel. They are dominated by
$C_q/(1+x^2)$ by integration by parts. The variances converge by uniform
convergence of the Fourier transforms on a fixed compact interval.

For completeness, the expected zeta counting density in these
coordinates is, almost everywhere,
$\delta\,\#\{\gamma\in[T+\delta x,2T+\delta x]\}/T$.
By the Riemann–von Mangoldt bound on unit intervals it is at most
$C(1+\log(2+|x|))$ for $T\ge3$. This controls the tails uniformly.
The prime model has a bounded expected density by (2) of the unfolding
note, and sine has density one. Since $|e^{-a}-e^{-b}|\le |a-b|$ for
$a,b\ge0$, truncation and dominated convergence now transfer the
Laplace bound to the endpoint $f_q$ and the prime model. This proves (1).

For $t=1$ the bounds for $q=1,2,3$ are respectively $1/12$,
$1/4608$ and $1/7558272$. These are upper bounds on limiting
discrepancies for three different statistics.

### A sharper paper bound

There is a useful improvement obtained by interpolating at several
points. For the approximants just used let $a_j$ be the $q$ roots of
the monic Gaussian orthogonal polynomial for mean $m$ and variance
$v$. The roots lie within $2\sqrt{qv}$ of $m$ by the row sum
bound on the Hermite Jacobi matrix with successive off-diagonals
$\sqrt{jv}$, $1\le j<q$. Hence all roots are positive for sufficiently
close approximants, since $2\sqrt{q/(6q^2)}<1$.

Take the degree at most $2q-1$ polynomial interpolating $e^{-t x}$ and
its first derivative at each root. For $x\ge0$, repeated Rolle's theorem
bounds its signed remainder between zero and
$t^{2q}\prod_j(x-a_j)^2/(2q)!$. The polynomial in the numerator has
Gaussian expectation $q!v^q$ by the monic Hermite norm, also obtained
recursively from the same three-term recurrence. Only the first $2q$
moments enter, so the same approximation argument gives

$$
 \limsup |{\cal L}_{Z_T}(tf_q)-{\cal L}_{M_T}(tf_q)|
 \le \frac{q!}{(2q)!}\left(\frac{t^2}{6q^2}\right)^q.             \tag{2}
$$

For $q=3,t=1$ this is $1/18895680$. The Hermite interpolation step
is on paper. The one-center Taylor version in (1) is the one formalized.

## 2. A determining family at one fixed width

Write $\xi(s)=P(s)\zeta(s)$ for the completed entire function with
$P(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)/2$. Fix $A>0$ and set
$b=A/(2\pi)$, $a=A/L$, $p=e^{-A}$, $s=1/2+iY$. Define

$$
 H(s)=\frac{\xi(s)}{\xi(s+a)},\qquad Q(s)=\frac{\xi(s-a)}{\xi(s+a)}.
$$

Under RH the even Hadamard product, paired at opposite ordinates, gives

$$
 |H(s+i\delta x)|^2
   =V_{Z_T}(x),\qquad
 V_\mu(x)=\prod_{u\in\mu}\frac{(x-u)^2}{(x-u)^2+b^2}.                \tag{3}
$$

Products include multiplicity. This is a bounded Laplace test with
$f_x(u)=\log(1+b^2/(x-u)^2)$, extended to $+\infty$ at $x$.
The product has value zero if a point coincides with $x$.
The complex phases also give $|Q(s)|=1$, $H(s)\overline{Q(s)}=\overline{H(s)}$
by the functional equation. For background on ratios and zero statistics
see [Rodgers](https://arxiv.org/abs/1502.05658). We do not take a
ratios conjecture as an input.

**Criterion.** For this one $b$, the sine point-process limit is equivalent
to the following family of limits for all finite rational lists, including
repetitions,

$$
 \mathbb E\prod_{j=1}^m |H(s+i\delta x_j)|^2
 -\mathbb E\prod_{j=1}^m V_{M_T}(x_j)\longrightarrow0.           \tag{4}
$$

Here is a proof. The first-intensity bound above gives tightness of
$Z_T$ in the vague topology on locally finite point measures, by applying
Markov to local counts on an increasing sequence of compact intervals.
Every limit has finite $\int(1+u^2)^{-1}d\mu(u)$ almost surely by the
same bound and compact truncation. On each compact set of $x$ the omitted
tail in the product is bounded by a constant times
$\int_{|u|>R}(1+u^2)^{-1}d\mu(u)$ for large $R$. The expectations of
these tails vanish uniformly by the density bound, and the same holds
for $M_T$ and sine. To use continuous compact truncations replace each
factor by $1-\chi_R(u)b^2/((x-u)^2+b^2)$ with a continuous cutoff equal
to one on $[-R,R]$. The product is continuous for vague convergence of
point measures, including collisions, by labeling the finitely many points
inside a larger interval whose endpoints are not atoms of the limit.
Thus (4) passes to every subsequence limit, and sine supplies the reference
moments by the preceding prime-scale limit.

The rational evaluations take values in $[0,1]$. Their mixed moments
determine every finite-dimensional law by polynomial approximation.
The function $V_\mu$ is continuous, is positive away from the atoms,
and has a zero of order $2m$ at each atom of multiplicity $m$.
Indeed the remaining product there is continuous and strictly positive
by summability of the omitted defects. Hence the rational evaluations
recover the whole measure. Formally the map to the countable cube is
Borel by truncation and injective on the Borel set of measures satisfying
the weighted summability condition. Its inverse on its image is measurable
by Lusin–Souslin. This proves both directions of the criterion.

For a single shift the sine target can be computed directly. Under
Fourier transform the compressed multiplier $1-e^{-f_0}$ on the
unit frequency interval has kernel $(A/2)e^{-A|u-v|}$. The Fredholm
determinant agrees with the spatial one by the product determinant
identity. On an interval of length $l$, use the ordered simplex in
its Fredholm series. Row elimination gives the determinant of the
exponential matrix as $\prod_{j=2}^n(1-e^{-2A(u_j-u_{j-1})})$.
Taking the Laplace transform in $l$ with parameter $z$ gives, initially
for large positive $z$ where absolute convergence is immediate,

$$
 \frac1z-\frac{A}{2z^2}
 \frac{1}{1+(A/2)(1/z-1/(z+2A))}
 =\frac{z+3A/2}{(z+A)^2}.
$$

The two free endpoint gaps each supply $1/z$.
Inverting and taking $l=1$ yields $\mathbb E V_S(0)=p(1+A/2)$.

## 3. One ratio from actual Dirichlet coefficients

The upper and lower errors in the next comparison differ.
Write $N=\lfloor T/L^{20}\rfloor$ and on $\Re s>1+a$ put

$$
 R(s)=\frac{\zeta(s)}{\zeta(s+a)}=\sum h_n n^{-s},\quad
 W(s)=\frac{\zeta(s-a)}{\zeta(s+a)}=\sum k_n n^{-s},
 \quad h_n=\prod_{\ell\mid n}(1-\ell^{-a}),\quad
 k_n=n^a\prod_{\ell\mid n}(1-\ell^{-2a})
$$

where $\ell$ ranges over prime divisors. Let $D,J$ be the truncations
of these series to $n\le N$. All line norms and real inner products use
the dyadic average in $Y$ (equivalently the fixed real Hilbert space of
complex functions on $[1,2]$ after $Y=T u$). Put

$$
 U=H/\sqrt p-D,\qquad K=Q-pJ.
$$

The following arithmetic estimates imply

$$
 \lim_{T\to\infty}\left(\frac{\mathbb E V_{Z_T}(0)}p-1-\frac A2
       -\|U-\lambda K\|^2+G(p)\right)=0,                          \tag{5}
$$

where

$$
 \lambda=\frac{2(1-p^3)}{3(1-p^4)},\qquad
 G(p)=\frac{(1-p)^4(1+4p+p^2)}{36(1-p^4)}.
$$

### Extracting the head

The completed ratios $H,Q$ contract on
$\sigma=\Re s\ge(1-a)/2,1/2$ respectively. This follows factor by
factor from the paired product under RH. Stirling on the bounded strip
through $\sigma_R=1+a+1/L$ gives $H=\sqrt p\,R(1+O_A(1/L))$,
$Q=p W(1+O_A(1/L))$ uniformly over the dyadic heights. Thus $R,W$
are bounded there on their respective strips.

Here are details of the short polynomial extraction. For $B=R,W$ with
coefficients $b_n$, and $C(s)=\sum_{n\le N}c_n n^{-s}$ with
$|c_n|\ll_A 1$, on either permitted line $\sigma=1/2$ or
$\sigma=(1-a)/2$,

$$
 \mathbb E B(\sigma+iY)\overline{C(\sigma+iY)}
 =\sum_{n\le N} b_n\overline{c_n} n^{-2\sigma}+o(1).
$$

Shift the integral of $B(z)\sum_{n\le N}\bar c_n n^{z-2\sigma}$
to $\sigma_R$. There are no poles in this rectangle. The horizontal
contribution is $O_A(N/T)$ since $N^{O_A(1/L)}=O_A(1)$.
On the right the off-diagonal integral costs at most a constant times

$$
 T^{-1}\sum_{n\le N}n^{\sigma_R-2\sigma}
 \sum_{m\ne n} m^{a-\sigma_R}/|\log(m/n)|.
$$

Outside $[n/2,2n]$ the inner sum is $O(L)$, and inside use
$|\log(m/n)|^{-1}\ll n/|m-n|$ for the same bound. This proves the
claim. It applies also to a truncated series in place of $B$ by
direct integration. The far pairs cost $O_A(N/T)$ and the near pairs
$O_A(NL/T)$.
In particular $\mathbb E H=\sqrt p+o(1)$ by $C=1$.

### Euler limits

Give $\log n/L$ mass $h_n^2/n$, $h_n k_n/n$, or $k_n^2/n$.
Their Laplace transforms converge, for real $z>2A$, to

$$
 \frac{(z+A)^2}{z(z+2A)},\qquad
 \frac{z(z+A)}{(z-A)(z+2A)},\qquad
 \frac{z^2}{(z-2A)(z+2A)}.
$$

For example the first Euler product has the same linear terms as
$\zeta(1+z/L)\zeta(1+(z+2A)/L)/\zeta(1+(z+A)/L)^2$.
For the second the exponents in the linear term are $z-A,z,z+A,z+2A$
with signs $+,-,-,+$, and for the third they are $z-2A,z,z+2A$
with signs $+,-2,+$. Each quotient of local factors is $1+O(\ell^{-2})$
uniformly and tends to one at every fixed prime. This follows by geometric
expansion since $z>2A$ and the coefficients at prime powers grow at most
as $\ell^{2ja}$ at $\ell^j$. Dominated convergence and the simple pole
of zeta prove the formulas. After damping by $e^{-z_0 u}$ for any
$z_0>2A$, the continuity theorem for finite-measure Laplace transforms
applies. The limiting measures are an atom of mass one at zero plus
the respective densities

$$
 A e^{-Au}\sinh(Au),\qquad
 \tfrac{2A}{3}(e^{Au}-e^{-2Au}),\qquad
 2A\sinh(2Au).
$$

They have no atom at one. Integrating to $\log N/L\to1$ gives

$$
 F=1+A/2-(1-p^2)/4,\qquad B=(2/p+p^2)/3,\qquad C=\cosh(2A).
$$

In particular the left-line $h_n^2$ sum, with extra factor $e^{Au}$,
tends to $\cosh A$. These bounded second moments justify replacing
uncompleted ratios by their completed versions in all cross averages.

### Projection and exact residual

The preceding extraction gives
$\|D\|^2\to F$, $\langle D,U\rangle\to0$ and
$\|K\|^2\to1-p^2C=(1-p^4)/2$. Further,
$\langle H/\sqrt p,Q\rangle\to1$ by reflection, and both mixed
head projections agree with $pB$ up to $o(1)$.
Consequently $\langle U,K\rangle\to1-pB=(1-p^3)/3$.
Put $r=(1-p^3)/3$, $d=(1-p^4)/2$. The exact identity is

$$
\begin{aligned}
 \|D+U\|^2-1-A/2
  &=\|U-\lambda K\|^2-G(p)\\
  &\quad+\|D\|^2+2\langle D,U\rangle-F\\
  &\quad+2\lambda(\langle U,K\rangle-r)-\lambda^2(\|K\|^2-d).
\end{aligned}
$$

Here $\lambda=r/d$ and $G=(1-p^2)/4-r^2/d$.
The last two lines tend to zero, proving (5). The Lean theorems
`energy_identity`, `defect_tends`, `match_iff` and `cost_bounds`
verify this calculation given the limiting entries and prove $0<G<1/36$.
Thus matching (3) at one point is equivalent to
$\|U-\lambda K\|^2\to G(p)$. Positivity already gives a lower bound
of $-pG(p)$ on the limiting inferior of the signed Laplace difference
between the zeros and the prime model.

### Complementary upper bound

For the *uncompleted* ratio write $G_0(z)=R(z)-D(z)$ and put
$\sigma_0=(1-a)/2$. On the strip $[\sigma_0,\sigma_R]$ define

$$
 B(z)=N^{z-\sigma_0}G_0(z),\qquad
 F_0(\sigma)=\frac1T\int_T^{2T}|B(\sigma+it)|^2\,dt.
$$

Here $B$ and $F_0$ are local to this argument. The exact second derivative is

$$
 F_0''(\sigma)=4\mathbb E |B'(\sigma+iY)|^2-
 \frac{1}{T}\left[\partial_t|B(\sigma+it)|^2\right]_{T}^{2T}.
$$

Uniformly on the strip the boundary term is $o(1)$. To see this,
differentiate the paired product for $H$. Every undifferentiated factor
contracts. The sum of absolute derivatives is bounded by
$\sum_\gamma a/|z+a-\rho|^2\ll_A L^2$, since $\Re(z+a)-1/2\ge a/2$
and the number of ordinates per unit interval is logarithmic.
Stirling then gives $R'=O_A(L^2)$.
The polynomial and its derivative are bounded in modulus by
$O(L^2 N^{\max(1-\sigma,0)})$. Thus both $B$ and $B'$ are
$O_A(\sqrt N L^3)$, and $NL^6/T=o(1)$.

On the left boundary $|H|=1$ by reflection, so the preceding extraction
gives $F_0(\sigma_0)\to p^{-1}-\cosh A$. On the right $G_0$ is the
absolutely convergent tail. Its mean square is $O(N^{-1}+L^2/T)$.
Indeed the diagonal is bounded by $\sum_{n>N} n^{-2}$, far pairs
by $O(L^2/T)$ from absolute convergence, and near pairs by
$O(T^{-1}\sum_n n^{-1-2/L}\log(2n))$ by summing inverse gaps.
Hence $F_0(\sigma_R)=O_A(1)$ since $N^{2(\sigma_R-\sigma_0)}\ll_A N$.

Add an $o(1)$ multiple of $\sigma^2$ to make $F_0$ convex.
The chord weight of the right endpoint at $1/2$ tends to zero.
The exact corrected chord inequality is `tilted_chord`.
As $N^{-a}\to p$, this proves

$$
 \limsup\|U\|^2\le p(p^{-1}-\cosh A)=(1-p^2)/2 .
$$

Combining with (5) gives the two signed bounds, for
$\Delta_T=\mathbb E V_{Z_T}(0)-\mathbb E V_{M_T}(0)$,

$$
 -pG(p)\ \le\ \liminf\Delta_T\ \le\ \limsup\Delta_T\
 \le\ p(1-p^2)/4.                                                  \tag{6}
$$

These are genuine fixed-width estimates. Even the single-shift equality
would require further control of the mean-square residual in (5).

## 4. The remaining arithmetic problem for a determining family

For a list in (4) define $R_{\boldsymbol x}(s)=\prod_j R(s+i\delta x_j)$.
Stirling and contraction reduce the zeta side of (4) to
$p^m\mathbb E |R_{\boldsymbol x}(s)|^2+o(1)$.
The Dirichlet coefficients are the multiplicative convolution of the
sequences $h_n n^{-i\delta x_j}$. The sine target is the Fredholm
determinant with mark

$$
 g_{\boldsymbol x}(u)=1-\prod_j\frac{(x_j-u)^2}{(x_j-u)^2+b^2}.
$$

In particular no analytic continuation in the amplitudes or in the
number of shifts is needed. It remains to match these second
moments for all rational lists at one width. A one-point mean square
provides only one member of this family.

### Extracting the common part for every list

The projection step can also be carried out for every fixed nonempty list.
Here are explicit formulas to avoid assuming the mixed moments inside
the reduction. Put $P_*=p^m$, and use a subscript $\boldsymbol x$ to
denote products over the same shifts for $H,Q,R,W$. Write $D,J$ for
the polynomials of $R_{\boldsymbol x},W_{\boldsymbol x}$ respectively
up to $N=\lfloor T/L^{20+6m^2}\rfloor$. Define

$$
 U=H_{\boldsymbol x}/\sqrt{P_*}-D,\qquad K=Q_{\boldsymbol x}-P_*J.
$$

Let $\Phi(u)=|\sum_j e^{-2\pi i x_j u}|^2$, $h(u)=1-e^{-Au}$,
$k(u)=2\sinh(Au)$. For $v,w$ chosen from $h,k$, form the positive
locally finite measure on $[0,\infty)$

$$
 \mu_{vw}=\sum_{j=0}^\infty\frac{\nu_{vw}^{*j}}{j!},\qquad
 d\nu_{vw}(u)=\Phi(u)v(u)w(u)\frac{du}{u},\qquad
 \nu_{vw}^{*0}=\delta_0 .
$$

Here convolution is additive. The density is $O(u)$ at zero. On
$[0,1]$ truncating this series after degree $j$ costs at most the ordinary
exponential tail with argument $\nu_{vw}([0,1])$. Define

$$
 F=\mu_{hh}([0,1]),\quad B=\mu_{hk}([0,1]),\quad C=\mu_{kk}([0,1]),
 \qquad r=1-P_* B,\qquad d=1-P_*^2 C .
$$

Then in the same dyadic Hilbert space,

$$
 \|D\|^2+2\langle D,U\rangle\to F,\quad
 \langle U,K\rangle\to r,\quad \|K\|^2\to d.                       \tag{7}
$$

To verify these entries, first consider either polynomial coefficient
sequence $c_v(n)$ before truncation. At a prime $\ell$, with
$u=\log\ell/L$, the coefficient is exactly
$v(u)\sum_j e^{-2\pi i x_j u}$. At $\ell^j$ it is bounded by
$\binom{j+m-1}{m-1}\ell^{ja}$ in modulus and tends to zero for each
fixed $\ell$ and $j\ge1$. Thus for sufficiently large fixed $z>2A$
the Laplace transform of the discrete, possibly complex, cross measure
with weights $c_v(n)\overline{c_w(n)}/n$ at $\log n/L$ tends to

$$
 \exp\!\left(\int_0^\infty e^{-zu}\,d\nu_{vw}(u)\right).
$$

Indeed the logarithmic terms beyond first degree are dominated at large
primes by $O_m(\ell^{-2})$ and vanish separately at each fixed prime.
The first-degree sum converges by the prime number theorem, first on
compact subintervals of $(0,\infty)$. At zero its omitted part is
$O_m(\epsilon^2)$ for $u<\epsilon$, by partial summation of
$\sum_{\ell\le x}(\log\ell)/\ell\ll\log x$. At infinity use exponential
decay and the same bound on unit blocks in $u$. The displayed transform
is that of $\mu_{vw}$. For the diagonal measures this proves convergence
after damping as above. Cross measures after damping have bounded variation
and tight tails by Cauchy–Schwarz using both diagonal measures. Uniqueness
of the Laplace transform gives their weak convergence. The same domination
controls neighborhoods of the moving endpoint at one, where the limiting
diagonals have no atom. This proves the three head formulas.

For the contour extraction the coefficients in absolute value are at
most $n^a\tau_m(n)$, where $\tau_m$ counts ordered factorizations into
$m$ factors. The horizontal error is $O_m(N L^m/T)$ since $n^{O_m(1/L)}$
is bounded for $n\le 2N$. The far-pair error is $O_m(N L^{2m}/T)$
by absolute summation on the right. Near pairs are bounded by

$$
 \frac{O_m(1)}{T}\sum_{1\le j\le 2N}\frac1j
   \sum_{n\le 2N}\tau_m(n)\tau_m(n+j)
 \ll_m \frac{N L^{m^2+1}}T .
$$

Use Cauchy–Schwarz and $\tau_m(n)^2\le\tau_{m^2}(n)$, seen at each
prime power by realizing every pair of compositions as row and column
sums of a nonnegative integer matrix. The elementary partial sum bound
$\sum_{n\le x}\tau_k(n)\le x(1+\log x)^{k-1}$ suffices. The same near
estimate and direct absolute summation for far pairs work for head
against head. All errors tend to zero for this $N$. Stirling and
contraction hold for the fixed product. Reflection still gives
$H_{\boldsymbol x}\overline{Q_{\boldsymbol x}}=\overline{H_{\boldsymbol x}}$,
and the constant polynomial extracts $\mathbb E H_{\boldsymbol x}\to
\sqrt{P_*}$. This proves (7).

Let $W_*=\det(I-\sqrt{g_{\boldsymbol x}}S\sqrt{g_{\boldsymbol x}})/P_*$
where $S$ in this expression denotes the sine projection.
Choose $\lambda=r/d$ if $d>0$, otherwise zero. When $d=0$,
$r=0$ by Cauchy–Schwarz and boundedness of $\|U\|$.
The identity and equivalence `joint_identity` and `joint_match_iff`
now give the following **remaining criterion** for GUE under RH, at
one fixed $A>0$. For every finite rational list prove

$$
 \boxed{\quad
 \mathbb E |U-\lambda K|^2
 \longrightarrow W_*-F-2\lambda r+\lambda^2d .
 \quad}                                                            \tag{8}
$$

Every Dirichlet coefficient, cutoff and constant in (8) has been specified.
The exact finite-height identity keeps the three defects in (7).
In particular the right side of (8) cannot be set to zero by a projection
argument. For one shift it equals the strictly positive $G(p)$.
