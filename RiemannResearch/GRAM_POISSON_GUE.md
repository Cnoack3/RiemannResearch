# Poisson smoothing of the zeta Gram and the pair comparison

## Status and conventions

These are reductions and bounds. The signed high-frequency comparison for actual
zeros and the higher factorial comparisons remain open under RH and GRH in
this work. Every pair of distinct occurrence labels survives the factorial
test, including labels with coincident ordinates.

Write $L=\log T/(2\pi)$, $H=TL$ and let $U$ be uniform on $[T,2T]$.
The unfolded measure is $\nu_T=\sum_\gamma\delta_{L(\gamma-U)}$.
Use $S(x)=\sin(\pi x)/(\pi x)$, $S(0)=1$ and
$P_a(x)=a/(\pi(a^2+x^2))$, $a>0$. Write $Y_{T,a}(x)=(P_a*\nu_T)(x)$.
The transform convention has phase $-2\pi i ux$. The sine projection has
kernel $S(x-y)$ and Fourier interval $[-1/2,1/2]$.

## 1. The pair level comes first

The covariance target at width $a$ is

$$
 C_a(h)=\int_{\mathbb R} e^{-4\pi a|u|}\cos(2\pi h u)\min(1,|u|)\,du
 =2\Re\frac{1-e^{-z}}{z^2},\qquad z=4\pi a-2\pi i h .
$$

The diagonal supplies the constant one in the structure factor and the distinct
pairs subtract the transform of $S^2$, namely $(1-|u|)_+$. In particular
$C_a(0)=(1-e^{-4\pi a})/(8\pi^2 a^2)$. The requested (P2) uses $a=1$.
Let $x_j=L(\gamma_j-T)$ for the occurrence labels $T<\gamma_j\le2T$.
The finite uncentered form is

$$
 D_{T,a}(h)=H^{-1}\sum_{i,j} P_{2a}(x_i-x_j+h)
 = \int e^{-4\pi a|u|}\cos(2\pi h u)\,d\mu_T(u),
 \qquad
 d\mu_T(u)=H^{-1}\left|\sum_j e^{2\pi i u x_j}\right|^2 du .
$$

These are exact equalities by the Poisson Fourier transform. In particular
the diagonal is $N(T,2T)P_{2a}(h)/H$. Removing all zero gaps instead of
the self-labels would also remove multiple-zero contributions.

**Boundary justification on paper.** By the local zero-count bound, each
unfolded interval of length one in $[-2H,3H]$ contains $O(\log T)$ occurrences,
and more generally the count in interval $[k,k+1]$ is
$O(\log(T+|k|+3))$. For $v\in[0,H]$, the full smoothed sum at either of
the two fixed offsets is $O_{a,h}(\log T)$ by summing the unit intervals.
The error from deleting ordinates outside the block is
$O_{a,h}(\log T/(1+\min(v,H-v)))$. Indeed within distance $3H$ one sums
the inverse-square tail from the nearer endpoint, and beyond $3H$ the
logarithmic weight costs $O(\log T/H)$. Integrating the product error and
dividing by $H$ gives $O_{a,h}((\log T)^2\log(2+H)/H)$. Extending the two
block sums to centers outside the interval costs $O_{a,h}((\log T)^2/H)$
since the product decays quadratically in the distance to the interval.
Convolution of the two Poisson densities gives $P_{2a}$. The same deletion
and integration for one factor gives mean $N(T,2T)/H+o(1)=1+o(1)$.
Consequently

$$
 \mathbb E[(Y_{T,a}(0)-1)(Y_{T,a}(h)-1)] = D_{T,a}(h)-1+o(1).
$$

Under RH the paired product for the entire completed xi function identifies
$Y_{T,a}(x)$ exactly with $(\pi L)^{-1}\Re(\xi'/\xi)(1/2+a/L+i(U+x/L))$.

## 1a. One xi reading per anchor by reciprocal substitution

The second kernel disappears after integrating the common center. Put
$D=a^2+b^2$ and $F(t)=P_a(t-b)P_a(t+b)$. The exact substitution is
$t\mapsto D/t$, or $u\mapsto u^{-1}$ for $u=t/\sqrt D$.
Expanding the two quadratics gives

$$
 a^2+(D/t\pm b)^2=\frac{D}{t^2}\big(a^2+(t\pm b)^2\big).
$$

The absolute Jacobian is $D/t^2$. Therefore, away from zero,

$$
 \frac D{t^2}F(D/t)=\frac{t^2}D F(t),\qquad
 F(t)+\frac{t^2}D F(t)=
 \frac{a}{2\pi D}\big(P_a(t-b)+P_a(t+b)\big).
$$

The two terms on the left have equal integrals over the whole line.
Every single kernel has unit mass. Consequently

$$
 \boxed{\int_{\mathbb R}P_a(t-b)P_a(t+b)\,dt
 =\frac{a}{2\pi(a^2+b^2)}=P_{2a}(2b).}
$$

No division by the separation occurs. This also holds for a repeated zero.
At a single pole the reciprocal law is
$P_a(u)=u^{-2}P_{1/a}(1/u)$ for $u\ne0$. A simple substitution of
$1/u$ in a discrete sum would miss the weight and the contribution at zero.

Apply the integral identity at each pair midpoint with $2b=x_i-x_j+h$.
The sum over the other endpoint can be extended to all zeros. To check the
error, sort the inside ordinates into unit unfolded intervals by their
distance $k$ from the nearer boundary. Each such group contains $O(\log T)$
labels and the omitted sum per label is $O_{a,h}(\log T/(1+k))$, by the
same tail bound as above. The normalized change is $o(1)$.
Thus under RH

$$
\boxed{\displaystyle
 \mathbb E[(Y_{T,a}(0)-1)(Y_{T,a}(h)-1)]
 =
 \frac1{\pi T L^2}
 \sum_{T<\gamma\le2T}
 \Re\frac{\xi'}{\xi}
 \left(\frac12+\frac{2a}{L}+i\left(\gamma+\frac hL\right)\right)
 -1+o(1).}
$$

The sum is over occurrence labels. For $a=1,h=0$ the one-reading
target, before subtracting one, is $1+(1-e^{-4\pi})/(8\pi^2)$.
If the self term is removed, subtract $N(T,2T)P_{2a}(h)/H$ exactly.
The diagonal of coincident but distinct labels remains. To obtain a
reading at width one instead of two, one may start with two widths of
one half. That changes the tested variance and its predicted value.
If it is the physical sample $U$ that is inverted, keeping the original
expectation requires the density $1/(T v^2)$ on $[1/(2T),1/T]$ for $v=1/U$.

The full-line identity and the scaled xi expansion are verified separately
in [XiPoissonInversion.lean](Analysis/XiPoissonInversion.lean), where
$K_a=\pi P_a$. The dyadic boundary estimates and the combination above
are paper deductions.

### Inverting the observation height and keeping xi

For $W=U+x/L$ and $\sigma=a/L$, invert the point in the upper
half-plane by $W+i\sigma\mapsto 1/(W-i\sigma)$. Set
$$
 W_*=\frac W{W^2+\sigma^2},\quad
 \sigma_*=\frac{\sigma}{W^2+\sigma^2},\quad
 \eta_*=\sum_{\rho\ \mathrm{distinct}}\frac{m_\rho}{\gamma^2}\delta_{1/\gamma}.
$$

Here $\gamma=\Im\rho$ and $m_\rho$ counts the copies. There is no zero
at ordinate zero. The measure has finite mass by comparison with
$\sum_\rho m_\rho/(1+\gamma^2)$ and the zero-free region at low heights.
The identity
$$
 \sigma_*^2+(W_*-1/\gamma)^2
 =\frac{\sigma^2+(W-\gamma)^2}{(W^2+\sigma^2)\gamma^2}
$$
gives, under RH, an exact one-kernel representation
$$
 \boxed{Y_{T,a}(x)
  =\frac{1}{\pi L}\Re\frac{\xi'}{\xi}(1/2+\sigma+iW)
  =\frac1L\int P_{\sigma_*}(W_*-v)\,d\eta_*(v).}
$$

One may keep the original height average or change variables with its
Jacobian. Simply taking $W_*=1/W$ while leaving the width fixed does not
give this equality. On the dyadic block the transformed width is of order
$1/(T^2 L)$ for fixed $a$. This is also the reciprocal-ordinate spacing
scale. Finiteness of the measure by itself supplies no microscopic limit.

### Literal inversion of the random center at fixed width

There is also a direct way to retain the same width and use $1/U$ exactly.
Reflect the reciprocal axis and use the spacing scale $1/(LU^2)$. Define

$$
 z_\gamma=LU^2(1/U-1/\gamma),\qquad
 Z_T(x)=\sum_\gamma (U/\gamma)^2P_1(x-z_\gamma),\qquad
 E=\frac{1+x^2}{LU}.
$$

All sums here count occurrences. The following deterministic estimate holds
for all $L,U>0$ under RH, simultaneously for every real $x$.

$$
 \boxed{(1-E)Y_{T,1}(x)\le Z_T(x)\le (1+E+E^2)Y_{T,1}(x).}
$$

Indeed put $q=1/(LU)$, $y=L(\gamma-U)$, $z=z_\gamma$, $c=1+x(x-z)$
and $D=1+(x-z)^2$. Then $U/\gamma=1-qz$, $z=(U/\gamma)y$ and
$z^2+c^2=(1+x^2)D$. The ratio of the new summand to the original one is

$$
 R=\frac{(1-qz)^2+(x(1-qz)-z)^2}{D}
  =1+\frac{-2qzc+q^2z^2(1+x^2)}D .
$$

Both differences have exact nonnegative numerators,
$$
 D(R-1+E)=q(z-c)^2+q^2(1+x^2)z^2,\qquad
 D(1+E+E^2-R)=q(z+c)^2+q^2(1+x^2)c^2.
$$

The atom estimate and its summation against all zeros are formalized by
`literal_atom` and `literal_reciprocal` in [XiPoissonInversion.lean](Analysis/XiPoissonInversion.lean).
For bounded $x$ on the dyadic block the local count estimate gives
$Y_{T,1}(x)=O(\log T)$ uniformly. Thus $Z_T(x)-Y_{T,1}(x)=O(1/T)$
uniformly, and fixed pair products change by $O((\log T)/T)$.
Products of finitely many negative exponentials have the same limits as
well. These last consequences are paper estimates. The inverse-square
weight is essential since the unweighted inverse ordinates accumulate at zero.

If $u$ denotes Fourier frequency instead, ordinary reciprocal substitution
gives the target
$$
 C_a(h)=2\int_0^\infty e^{-4\pi a/v}\cos(2\pi h/v)
       \min(1,1/v)\,\frac{dv}{v^2}.
$$
The unknown spectrum at $u\ge1$ becomes its pushforward to $0<v\le1$.
The pushforward is a different measure from the known low-frequency law.

### Using a single xi ratio for each Laplace probe

There is an alternative bounded observable for the all-order problem.
For fixed $x$ set $s_x=1/2+1/L+i(U+x/L)$ and $0<\delta\le1$. Then

$$
 \left|\frac{\xi(s_x)}{\xi(s_x+\delta/L)}\right|^{1/(\pi\delta)}
 =\exp\left(-\frac1\delta\int_1^{1+\delta}Y_{T,a}(x)\,da\right).
$$

For $1\le a\le1+\delta$, the ratio $P_a(u)/P_1(u)$ lies between
$1/(1+\delta)$ and $1+\delta$. Hence a product over any list of shifts
approximates the exponential of minus the sum of the width-one readings
with absolute error at most $2\delta$ for $\delta\le1/2$, independently
of the point count. This uses the same relative exponential bound as the
Gram comparison. Thus (G) is also equivalent to the corresponding
bounded mixed xi-ratio limits for any chosen $\delta_T\downarrow0$.
This is a reformulation. A single shifted mean does not supply the
required joint limits.

## 2. A quantitative interval at width one under RH

Here we use the restricted Fourier-support theorem in
[Montgomery, The pair correlation of zeros of the zeta function, theorem and first corollary](https://websites.umich.edu/~hlm/paircor1.pdf).
The following argument on the dyadic block is a paper deduction.

On the open band $(-1,1)$ every vague limit of $\mu_T$ agrees with
$\delta_0+|u|\,du$. To justify the assertion, first test against a smooth
compactly supported function inside the open band. Its inverse transform
is Schwartz. In the cumulative formula the factor $4/(4+d^2)$ at physical
gap $d$ may be replaced by one. The absolute change per row is at most
$O(\log T/L^2)\sum_k(1+|k|)^{-2}$ using unit unfolded intervals and
four powers of transform decay. Subtracting the two cumulative formulas
leaves the dyadic block and the two cross rectangles. Each rectangle
costs $O(\log^2 T)$ before normalization by summing over unit unfolded
distances to the common endpoint. At $2T$ dilate the Fourier test by
$\log(2T)/\log T$, which tends to one and keeps the support in a fixed
compact subinterval of the open band. Positivity and a fixed smooth
majorant on that subinterval justify this moving test. The normalizing
coefficients tend to two and one.

For the tent $\tau(u)=(1-|u|)_+$, positivity of its inverse Fourier
transform gives
$\int \tau(u-y)d\mu_T(u)\le\int\tau(u)d\mu_T(u)$ by the finite pair sum.
The same works for a tent of width $1/2$ whose mass is bounded by the
open-band result and continuous approximation. This proves uniform local
mass bounds independent of translation, vague subsequential compactness,
and uniform integrable tails for the exponential tests. In particular the
unit tent integral tends to $4/3$, since it vanishes at both endpoints.
For each limiting measure $\mu$ the positive half-tail satisfies

$$
 \int_{[1,\infty)}\tau(u-1)\,d\mu
 \le 4/3-\int_0^1 u^2du=1 .
$$

Put $c=4\pi$, $b=e^{-c}$. Convexity on every unit interval gives
$e^{-cu}\le\sum_{n\ge1} b^n\tau(u-n)$ for $u\ge1$. Hence

$$
0\le 2\int_{[1,\infty)}e^{-cu}\,d\mu
\le B:=2b\left(1+\frac{4b}{3(1-b)}\right).
$$

Thus every subsequential variance limit lies in

$$
\boxed{\left[C_1(0)-2b/c,\quad C_1(0)-2b/c+B\right]} .
$$

The endpoints are approximately $0.01266454876$ and $0.01267152348$.
The target is $0.01266510379$. For general fixed $h$ every limiting
covariance differs from $C_1(h)$ by at most $B+2b/c$. More precisely the
signed difference is exactly

$$
 2\int_{[1,\infty)}e^{-cu}\cos(2\pi h u)\,(d\mu-du).
$$

No endpoint atom has been discarded. Vanishing for all shifts is precisely
the flat high-frequency measure condition, by Fourier uniqueness for the
even finite exponentially weighted difference. An inequality for a cumulative
form factor cannot just be subtracted at two heights to prove a dyadic
lower bound. This is one reason a one-sided GRH input alone is insufficient
for that particular argument.

## 3. The prime projection gives a test of the proposed transfer

Section 4 of the user's prime-power paper uses $r=p^{-1/2}$,
$K_r(i,j)=r^{|i-j|}$ and $B_p=-(\log p)(K_r-I)/(2\pi)$.
The Poisson density is the symbol of the Gram operator. The negative spectral
projection of $B_p$ selects the arc $\cos\theta>r$ in the bulk. This can
be seen from the half-line tridiagonal inverse of $K_r$: after multiplying
by $1-r^2$ its diagonal is $1,1+r^2,\ldots$ and its off-diagonal is $-r$.
The normalized sine modes are proportional to
$(\sin k\theta-r\sin((k-1)\theta))/\sqrt{1-2r\cos\theta+r^2}$.
The reflected cosine term vanishes on translation to infinity, leaving
the discrete sine kernel of density $\arccos r/\pi$.

In the limit of large primes this density becomes $1/2$. Unfold to a lattice
of spacing $1/2$ and randomize its origin uniformly in one cell. This
stationary process has intensity one. Its centered covariance measure is

$$
 \delta_0-\tfrac12\sum_{n\in\mathbb Z} S(n/2)^2\delta_{n/2}
 +\tfrac12\sum_{n\in\mathbb Z}\delta_{n/2}-dx .
$$

The last two terms are essential for the randomized lattice. Fourier
transformation gives the centered structure measure

$$
 \left(1-\sum_{k\in\mathbb Z}\tau(u-2k)\right)du
 +\sum_{k\ne0}\delta_{2k}.
$$

It agrees with the sine prediction on the open unit band. Its width-one
variance differs from the sine value by

$$
2\sum_{k\ge1}e^{-2kc}
 \left(1-\int_{-1}^{1} e^{-cv}\tau(v)\,dv\right)
=\frac{2b^2}{1-b^2}
 -\frac{2b(1-b)}{c^2(1+b)}<0.
$$

The inequality follows from $\sinh(c/2)>c/2$. Thus even the projected
prime bulk with a randomized origin gives a different answer to (P2).
This is a check on a proposed deduction, not a counterexample involving
actual zeta zeros. The projection on the phase circle has a continuous sine
limit, but its sites have no automatic identification with the ordinates.

## 4. Same-center tests suffice for all shifts

The arithmetic variance comparison can be restricted to a sequence of widths
converging to one. In particular, it is enough to establish

$$
 \lim_{T\to\infty}D_{T,w}(0)=1+\frac{1-e^{-4\pi w}}{8\pi^2 w^2}
 \quad\text{for }w=1,\quad w=\sqrt{1+1/j}\ (j=1,2,\ldots).
 \tag{V}
$$

Here is the reduction. The reference difference measure is
$\lambda=\delta_0+(1-S(d)^2)\,dd$, and the actual difference measure
is $\lambda_T=H^{-1}\sum_{i,j}\delta_{x_i-x_j}$. Put $x=d/2$ and
$s=(1+x^2)^{-1}$. For $f$ continuous on $[0,1]$, define

$$
 F_T(f)=\int P_2(d) f(s)\,(d\lambda_T-d\lambda).
$$

This is an instance of the signed comparison in [PoissonPairWidths.lean](Analysis/PoissonPairWidths.lean).
The bound for the constant test on each positive measure, obtained at $w=1$,
bounds the difference uniformly in the sup norm. At $w=\sqrt{1+a}$,

$$
 P_{2w}(d)=wP_2(d)/(1+a s).
$$

Therefore (V) gives convergence to zero for $F_T(1/(1+a s))$ at zero
and at a sequence of positive $a$ tending to zero. Write
$m_k(a,s)=s^k/(1+a s)$. Then

$$
 m_{k+1}(a,s)=(m_k(0,s)-m_k(a,s))/a,\qquad
 |m_{k+1}(a,s)-s^{k+1}|\le a .
$$

First take the height limit at fixed $a$, then approximate the monomial by
letting $a$ decrease. Induction and Weierstrass approximation give convergence
against every continuous probe. In particular, for $r=h/2$ use

$$
 \frac{P_2(d+h)+P_2(d-h)}2
 =P_2(d)\frac{1+r^2s}{(1-r^2s)^2+4r^2s^2}.
$$

Symmetry of both gap measures now gives (P2) at every real shift.
The formal proof establishes this transfer for a signed scan with explicit
linearity, boundedness and scalar limit inputs. The construction from the
gap measures and the boundary passage above are paper arguments.

## 5. Relative approximation on the growing window

Use $\rho_T=(1+1/L)/2$, and $y=L(\gamma-U)$. Define

$$
 g_T(u)=\frac1\pi
 \left|\frac{\zeta(1+(1+iu)/L)}{\zeta(1+1/L)}\right|^2,\qquad
 A_T(x)=\sum_{|y|\le\sqrt L}g_T(x-y),\qquad
 R_T(x)=\sum_{|y|\le\sqrt L}P_1(x-y).
$$

The bar on the second factor matters. Write $d=x-y$ and let $R_L(d)$
denote the complex zeta ratio in $g_T$. It has the expansion
$R_L(d)=C(d)+e_L(d)$, with $C(d)=1/(1+id)$ and $e_L=O_B(1/L)$
on the indicated window. Then

$$
 \overline{C(d)}=\frac1{1-id},\qquad
 |C(d)|^2=\frac1{(1+id)(1-id)}=\frac1{1+d^2}=\Re C(d).
$$

Here $i^2=-1$, and the product of opposite signs contributes $-i^2d^2=+d^2$.
The ordinary square would have denominator $1-d^2+2id$.
At finite height the exact identity is

$$
 \pi g_T(d)=R_L(d)\overline{R_L(d)}
  =\frac1{1+d^2}+2\Re\frac{e_L(d)}{1-id}+|e_L(d)|^2.
$$

Thus the limiting Poisson density can also be read as $\Re C(d)/\pi$
without any squaring. For a finite zeta ratio $\Re R_L$ and $|R_L|^2$
need not agree. The $+i$ in the separate $\xi'/\xi$ expression denotes
the height in the upper half-plane. Taking its real part gives each
Poisson summand by the same rationalization.

For any fixed $B$, $g_T(u)/P_1(u)\to1$ uniformly for
$|u|\le B+\sqrt L$. In fact it is the squared modulus of a ratio of the
regularized functions $(s-1)\zeta(s)$ at two arguments approaching one.
The Laurent expansion gives an $O_B(L^{-1/2})$ relative bound on paper.
The proof of uniform convergence in [GramPoissonWindow.lean](Analysis/GramPoissonWindow.lean)
needs only the residue limit. Relative control survives summation over
arbitrarily many points, with all multiplicities. For a relative error
at most $\epsilon\le1/2$, it gives the pointwise bounds

$$
 |A_T(0)A_T(h)-R_T(0)R_T(h)|\le(2\epsilon+\epsilon^2)R_T(0)R_T(h),
$$

$$
 \left|\exp(-\sum_j A_T(x_j))-\exp(-\sum_j R_T(x_j))\right|\le2\epsilon
$$

for each fixed finite list of shifts, including repeated shifts.
The last inequality is independent of any moment bound. For the full
Poisson field the mean omitted tail is $O_x(1/\sqrt L)$ by integrating
the expected unit-interval count
$O(1+\log(2+|k|)/\log T)$ against the inverse-square decay.
This estimate follows by allowing each ordinate at most $1/L$ possible
length in the center interval and counting the ordinates in the corresponding
height range. For second moments the full field has uniformly bounded fourth
moment under RH by [Rodgers, Theorem 1.1](https://arxiv.org/abs/1502.05658).
The tail then tends to zero in $L^2$ by interpolation with its $L^1$ bound.
Thus the variance interval and signed residual of Section 2 also hold for
the corresponding Gram fields on paper.

## 6. The all-order arithmetic obligation

Let $s$ be any finite list of locations $1/j$, $j\ge1$, with repetitions.
Put $f_s(y)=\sum_{x\in s}P_1(x-y)$, $b_s(y)=1-\exp(-f_s(y))$,
$Q=\int b_s$, and $\eta=b_s(y)\,dy/Q$ for a nonempty list.
For $Q=0$ the Laplace comparison is immediate. The required limit (G) is

$$
 \mathbb E_U\exp\left(-\sum_{x\in s}A_T(x)\right)
 \longrightarrow
 \det(I-\sqrt{b_s}K_{\rm sine}\sqrt{b_s}) .
$$

The two Laplace limits for $A_T$ and $R_T$ are equivalent by the uniform
estimate, and the full Poisson limit is the same by the mean tail bound.
At physical height $U$ attach the mark
$\mathbf 1_{|y|\le\sqrt L}\, b_s(y)$ to each occurrence.
For each fixed $k$ let $e_k$ sum products over unordered sets of $k$
different occurrence labels. A sufficient arithmetic comparison is

$$
 \mathbb E_U e_k \ \longrightarrow\
 \frac{Q^k}{k!}\int\det[S(y_i-y_j)]_{i,j=1}^k
 \prod_{i=1}^k d\eta(y_i). \tag{F}
$$

The theorem `gram_laplace_of_coefficients` in
[GramPoissonLaplace.lean](Analysis/GramPoissonLaplace.lean)
applies the weighted Bonferroni theorem to the actual translated labels,
with $Q$ and $\eta$ supplied as parameters, and returns convergence to
the sine series given (F). Its analytic interpretation as the Fredholm
determinant uses the trace-class sandwich and the bound of one for each
sine correlation determinant. The trace is $Q$, so the series is absolutely
convergent. No convergence of the empirical series is assumed.

**Why this family determines the process.** The local first-moment bounds
give vague tightness. Tail truncation passes each Poisson reading to a
subsequential limit. For each positive measure with finite integral of
$(1+y^2)^{-1}$, the readings at $1/j$ determine the horizontal Poisson
profile by analyticity in $|\Im z|<1$. Poisson composition then gives
all widths above one. Analyticity in the width on the right half-plane
and the approximate identity recover the measure. The map to the countable
list of exponentiated negative readings is Borel and injective on this
Borel class, hence admits a measurable inverse on its image. Repetitions
encode every mixed integer moment on each finite cube. Polynomial density
determines these laws. Therefore (G) identifies every subsequential limit
with the sine process. Under RH the same zero-count tail bound gives uniform
integrability for each compact factorial test, yielding the correlation
formulation as well. These last process-identification steps are on paper.

## What remains open

The comparison (V) has not been proved for the actual zeros. Neither the
prime projection nor the residue estimate supplies the high-frequency
pair measure. Even (P2) alone only gives the second-order law. A proof of
(G) still needs joint information such as (F) beyond the pair level.
