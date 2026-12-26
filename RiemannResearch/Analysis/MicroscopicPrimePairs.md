# Microscopic prime pairs and the fractional phase

This continues [TwoScaleCurvature, §§1–5](TwoScaleCurvature.md) and equations
(17) and (22) of *Zeta ordinates and Pareto Fredholm determinants*. There
are three different questions. Does the raw signed measure converge against
compact tests? What is its leading local limit after normalization? Does the
remaining fluctuation give the Fredholm curvature bound? We prove divergence for the first question and an explicit continuum
law under RH for the second. The third remains open.

## 1. Specify the measure first

Put $D=\log T$, $L=D^2$, $\alpha_p=\log p/D$, $\beta_p=\alpha_p/D$,
$v_{pq}=T\log(p/q)$, $a_p=(\log p)/(D\sqrt p)$ and
$W(v)=\int_1^2 e^{-iuv}\,du$. For fixed $d$, put $\theta_T=\{Dd\}$ on
$\mathbb R/\mathbb Z$. A natural raw joint measure from the opposite-sign
terms of the shared-height statistic is

$$
 \mu_T=\sum_{p\ne q} a_p a_q W(v_{pq})
       \delta_{(\alpha_p,v_{pq},\theta_T)} .
$$

The sum is over ordered primes. Compact tests in the first two variables
make it locally finite. Restricting both primes to the paper's cutoff
$e^L$ does not affect any fixed such test for large $T$.
A factor $e^{2\pi i d\alpha_p}$ can be incorporated by multiplying the test.
For any bounded moving $d_T\to d$ this modulation is uniformly close on
compact sets, but uniform closeness alone is not an error estimate for
a signed measure of growing variation.

Use a continuous cutoff $\chi(v)=\min(1,\max(0,2-8|v|))$ and a
continuous compactly supported $0\le b\le1$ equal to 1 on $[2,3]$ and
zero outside $[3/2,7/2]$. Take the test $b(\alpha)\chi(v)$ independent
of the last coordinate. On the support of $\chi$ we have
$\Re W(v)\ge1/2$, by $\cos(uv)\ge1-(uv)^2/2$. Every contribution to
the real part is nonnegative. Denote by $J_T$ the contribution with both
primes in $(T^2,T^3]$. Then eventually

$$
 (T/2)^2 \le (24T\log T+1)(6+2J_T).
 \tag{1}
$$

Indeed Mertens gives $\sum a_p/\sqrt p=1+O(1/D)$ on this band. Thus
$\sum a_p\ge T/2$ and $\sum a_p^2\le3\sum a_p/\sqrt p\le6$.
Group by $\lfloor8T\log p\rfloor$. In one bin $|v_{pq}|\le1/8$.
Cauchy–Schwarz bounds the squared total by the number of bins times
the sum of their squared masses. Removing the diagonal proves (1).

The same bound holds when $\Re W$ is replaced by
$\sum_j b_j\cos(u_jv)$ with $1\le u_j\le2$, $b_j\ge0$ and $\sum b_j=1$.
This includes empirical heights $u_j=\gamma_j/T$ and normalized positive
reweightings. The proof uses the same cosine estimate term by term.

Consequently $\Re\mu_T(b\chi)\to+\infty$ unconditionally. No finite
vague limit exists, even with $\theta_T$ replaced by an arbitrary phase.
The test also works with modulation $e^{2\pi i d_T\alpha_p}$ by inserting
$e^{-2\pi i d\alpha}$ in the test. The residual cosine on this compact
set stays positive uniformly for $d_T\to d$, since $|uv|\le1/2$.
This conclusion concerns a joint measure tested at bounded detuning.
It does not refute convergence of the original integral over all detunings.
For instance if a full sum on the band stays bounded above its complementary
real contribution must tend to $-\infty$.

## 2. The leading joint limit that does exist

For any fixed $A>1$, let $X=T^A$, $H=X/T$. For every continuous compactly
supported $F(s,v,\alpha,\theta)$ on $(0,\infty)\times\mathbb R^2\times
(\mathbb R/\mathbb Z)$, under RH we have, uniformly in $\theta$,

$$
 \frac{TD^2}{X}
 \sum_{p\ne q} a_pa_q W(v_{pq})F(p/X,v_{pq},\alpha_p,\theta)
 =
 \iint W(v)F(s,v,A,\theta)\,ds\,dv + o(1). \tag{2}
$$

More generally one may take $H/(\log X)^2\to\infty$ and
$\log X/D\to A$ for finite $A\ge1$.
A phase $\theta_T$ can therefore be frozen, passed along a convergent
subsequence, or retained on both sides. With no averaging or phase choice
the moving torus coordinate need not have a limit. In particular testing
against $e^{2\pi i\theta}$ detects distinct subsequential phases whenever
the other factors give a nonzero integral. If $\theta_T=\{Dd\}$ and one
also integrates in $d$ against a fixed compactly supported continuous
density, the phase becomes Haar in (2), by periodic averaging.

**Proof.** Use Selberg's RH mean square in the multiplicative form
recorded by Montgomery and Vaughan, [*Multiplicative Number Theory I*,
§13.4, p. 448](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf).
On any fixed dilate $cX<x<CX$ of a positive compact interval, for
$\delta=\epsilon/T$, $0<\epsilon<1$ fixed, it gives

$$
 \int_{cX}^{CX}|\psi((1+\delta)x)-\psi(x)-\delta x|^2
                 \frac{dx}{x^2}\ll_{c,C}\delta\log^2 X.
$$

The required range $1/(CX)\le\delta\le1/\log(CX)$ holds eventually.
The higher powers in that interval cost pointwise
$O((1+\delta\sqrt X)\log^2 X)$ by counting integers between successive
$k$th roots for each exponent $k\ge2$. After division by $\delta x$
this is $o(1)$. Thus spreading each prime mass $\log p$ on
$[p/(1+\delta),p)$ with density $1/(x\log(1+\delta))$ gives a density
$r$ with $\|r-1\|_2=o(\sqrt X)$ on the enlarged compact interval.
Here the square of the normalized error from Selberg is
$O(\log^2 X/(\delta X))=o(1)$.

For bounded $z$, Cauchy–Schwarz gives uniformly
$\int_{cX}^{CX}|r(x)r(x+Hz)-1|dx=o(X)$. It follows by substitution that
the product of the spread measures, divided by $XH$, pushed to
$(s,z)=(x/X,(y-x)/H)$, converges on compact tests to $ds\,dz$.
Undo the spreading. The change of variables for any affected pair moves
$(s,z)$ by $O(\epsilon)$ on an enlarged compact set. The original normalized
mass there is bounded by the spread mass on a further enlargement by
positivity and conservation of each atom. This bound is uniform in the
height limsup for $\epsilon\le1$. Uniform continuity and then
$\epsilon\downarrow0$ give the same limit on the unsmoothed prime masses.
Removing $p=q$ costs $O(\log X/H)$ by Chebyshev.

Finally $v=-z/s+O(1/T)$, $X/\sqrt{pq}=1/s+O(1/T)$ and
$\alpha_p=A+o(1)$ uniformly on those compacts. The Jacobian
$|dz|=s|dv|$ cancels $1/s$, proving (2). The errors use a common modulus
of continuity in the torus parameter.

For a smooth cutoff near $s=1$ and $v=0$ the leading mass is consequently
of order $H/D^2$, far larger than a bounded fluctuation when $A>1$.
The symmetric improper integral of $W$ over the whole line is zero,
since $\int_{-R}^R W(v)\,dv=2\int_1^2\sin(Ru)\,du/u\to0$.
One cannot extend (2) by testing against $1$ in $v$ and then undo its
normalization.

## 3. What the fractional phase and FMZ contribute

For every $0\le\theta\le1$, take
$d_{T,\theta}=(\lfloor Dd\rfloor+\theta)/D$. Then

$$
 |d_{T,\theta}-d|\le1/D,\qquad
 \cos(2\pi Dd_{T,\theta})=\cos(2\pi\theta).
$$

Taking $\theta=\{d\}$ preserves the requested cosine. Taking $\theta=0$
or $1/2$ gives opposite answers at the same limiting separation.
In a two-scale Fourier term the phase is
$\beta_p Dd_{T,\theta}=\alpha_p d_{T,\theta}$, not $Dd_{T,\theta}$.
The distinction survives summation as follows.

For $a,b\in C_c^\infty((0,\infty))$ write
$P_a(y)=\sum_p a_p a(\alpha_p)e^{-iy\log p}$ and
$a_d(\alpha)=a(\alpha)e^{2\pi i\alpha d}$. Set

$$
 R_T(d)=\frac1T\int_T^{2T}P_{a_d}(y)\overline{P_b(y)}\,dy
       -\sum_p a_p^2 a_d(\alpha_p)\overline{b(\alpha_p)}.
$$

For every compact $I$ and fixed $k$,
$\sup_{d\in I}|R_T^{(k)}(d)|=O_{I,a,b,k}(1)$ under RH.
Indeed differentiation replaces $a_d$ by $(2\pi i\alpha)^k a_d$,
in a bounded family of smooth profiles with common compact support.
The corresponding inverse transforms are bounded in Schwartz seminorms.
The fixed-band explicit formula and unit-cell bounds of
[TwoScaleCurvature, §§1,3](TwoScaleCurvature.md) give a uniform
second moment by Minkowski, also for complex probes by linearity.
The positive-frequency support leaves exactly the one signed polynomial.
Apply Cauchy–Schwarz and use Mertens for the diagonal. Hence

$$
 R_T(d_{T,\theta})=R_T(d)+O_I(D^{-1})
$$

uniformly in $\theta$ with the profiles fixed. For smooth $G(d,\theta)$
compact in $d$ and periodic in $\theta$, expansion in the second variable
and repeated integration by parts in $d$ also give

$$
 \int G(d,\{Dd\})R_T(d)\,dd =
 \iint G(d,\theta)R_T(d)\,dd\,d\theta+O_{G,a,b,N}(D^{-N})
$$

for every fixed $N$, with normalized Haar measure. No order-one signed
correction is specified by the choice of phase.

The same stability in mean holds directly in (22) for a moving translate
of a fixed smooth summand. For $f_d=f_1+f_2(\cdot-d)$ with nonnegative
compact smooth $f_j$, the first-moment comparison (18) is uniform on compact
translation ranges. The expected zero-statistic difference is
$O_I(|d-d'|)$ by the mean value theorem and the first moment of the
count on an enlarged compact set. The response $z_+^2 e^{-z_+}$ is
Lipschitz, so the change on the left is $O_I(1/D)$ for these locks.
For the sine comparator the same bound holds by intensity one, and the
finite determinant comparison is uniform by the common support and
supremum bound. These estimates do not permit taking growing bandwidth
and height limits in reverse order for the pointwise pair density.

[Ford, Meng and Zaharescu, Lemma 1](https://arxiv.org/pdf/1511.06814)
has resonance parameter $T\log(x/n_x)$ for the nearest prime power $n_x$.
For $x=\exp(|v|/T)$ with $0<|v|\le C$ the error
$O(\log(2T)/\log x)$ can be as large as the zero count or larger.
Here the near-resonance is at *one*. For a single bounded detuning,
partial summation against Riemann–von Mangoldt instead gives

$$
 W(v)=\frac{2\pi}{T}\sum_{T<\gamma\le2T}
       \frac{e^{-iv\gamma/T}}{\log(\gamma/(2\pi))}
       +O((1+|v|)/T).
$$

Indeed the main derivative is $\log(y/(2\pi))/(2\pi)$ and the counting
error is $O(D)$. The endpoint and integral error before dividing by $T$
are $O(1+|v|)$. For $p,q\le T^B$, $p\ne q$, $|v_{pq}|\le C$ there are
$O_C(p/T)$ possible integers $q$ per prime $p$. The coefficient product
is $O_B(1/p)$. Chebyshev bounds the total replacement error with bounded
multipliers by $O_{B,C}(T^{B-2}/D)$, hence $o(1)$ even at $B=2$.
This transfers the divergent main part as well. It does not evaluate the
bounded residual.

## 4. Recovering the right signed quantity

Two versions of microscopic localization are valid. Neither consists of
discarding the outer part of the original sinc kernel.

### Smooth FMZ-type transfer

Write $\Omega(y)=\Re(\Gamma'/\Gamma)(1/4+iy/2)-\log\pi$.
For $w\in C_c^\infty((1,2))$, $0<\eta<\log 2$ and $|\Delta|\le\eta$,
one has under RH, for each $N$,

$$
 W_w(T\Delta):=\int w(u)e^{-iT\Delta u}\,du
 =\frac{2\pi}{T}\sum_{T<\gamma<2T}
   \frac{w(\gamma/T)e^{-i\gamma\Delta}}{\Omega(\gamma)}
 +O_{N,w,\eta}(T^{-N}). \tag{3}
$$

To prove (3), take $g(y)=2\pi w(y/T)e^{-iy\Delta}/\Omega(y)$ on the
support, extended by zero. Cut its **angular** Fourier transform by a
fixed smooth function equal to one on a neighborhood of $[-\eta,\eta]$
and supported in $(-\log 2,\log 2)$. Stirling with derivatives gives
bounded rescaled amplitude seminorms. For derivatives of order $j\le2$
of the transform of $g$ the bound is
$O_{j,M}(T^{1+j}(1+T|\xi+\Delta|)^{-M})$. Inverting the discarded
part and integrating by parts twice gives
$O_N(T^{-N}(1+|y|)^{-2})$. The retained function is entire. At the two
poles it is $O_N(T^{-N})$ by convolution with the inverse cutoff, rapidly
decreasing on each fixed horizontal strip, and the original support near
$T$. Apply [Carneiro–Chandee, Lemma 4](https://arxiv.org/pdf/1008.4970),
using real and imaginary parts on the real axis by complex linearity.
The prime-power side is empty by the angular cutoff. The replacement on
the real line in the archimedean integral and zero sum is legitimate by
the error above and Riemann–von Mangoldt. Dividing by $T$ gives (3).

For each fixed product order $k$ and bandwidth $B$ the sum of absolute
coefficient products is at most polynomial in $T$. Thus for
$\Delta=\log(P/Q)$, (3) can be summed on $|\Delta|\le\eta$ with $o(1)$
error. Outside that range the original $W_w$ alone kills the sum by
rapid decay. For the sharp-height **whole moment**, one can approximate
$1_{[1,2]}$ in $L^2$ by such $w$ after fixing the bandwidth. The height
error is bounded by that norm times a uniform $2k$-moment bound via
Hölder. There is no analogous claim for arbitrary terms of the expansion
taken in absolute value.

### Compact detuning by compensating the continuous prime density

Keep the full signed polynomial $P_T(h;y)$ of the preceding note, including
its constant term, for a real Schwartz $h$ with smooth compact Fourier
support in $[-B,B]$. Set

$$
 P^c_T(h;y)=P_T(h;y)
 +\int_0^\infty T^{\alpha/2}\left(
   \widehat h(\alpha)e^{-iyD\alpha}
   +\widehat h(-\alpha)e^{iyD\alpha}\right)d\alpha .
$$

This replaces $\sum_p(\log p)\delta_p$ by
$\sum_p(\log p)\delta_p-1_{[1,\infty)}dx$ inside the signed polynomial.
Expanding the product includes every continuous and mixed term.
These contributions matter when the height approaches zero.

Let $\chi_0$ be even and smooth, supported in $[-1,1]$, with
$\chi_0(0)=1$. Let $k$ be its inverse angular Fourier transform,
$k_R(u)=Rk(Ru)$ and $w_R=1_{[1,2]}*k_R$. For fixed probes $h_1,\ldots,h_r$
and $R\ge1$,

$$
 \int_1^2\prod_j P_T(h_j;Tu)\,du =
 \int_{\mathbb R} w_R(u)\prod_j P_T^c(h_j;Tu)\,du
 +O_{h_1,\ldots,h_r}(R^{-1/2})+o_{T\to\infty}(1). \tag{4}
$$

On expansion, the right-hand kernel is precisely
$W(v)\chi_0(v/R)$ at $v=T\log(P/Q)$ with products allowed to include
continuous factors. This localizes to $|v|\le R$. Constants correspond
to unit factors.

**Proof of (4).** In the explicit formula of the preceding note the
integral added above is exactly the sum of the growing halves of the
two pole terms. The remaining halves are $O_h(1/D)$. At $|y|\ge\sqrt T$
the added integral itself is $o(1)$ uniformly. Integrate by parts on
each half-line $j>B+2$ times, retaining the boundary at zero of size
$O_h((D|y|)^{-1})$ and a remainder $O_{h,j}(T^{B/2}|y|^{-j})$.
The proper prime powers are uniformly bounded by Mertens and absolute
summability from the third power on. Unit-height zero counts, Schwartz
decay and the gamma integral therefore give
$|P_T^c(h;y)|\ll_h\log(2+|y|)$ on the whole real line.

On $\sqrt T\le Y\le T^2$, the normalized moments of every fixed order
on $Y\le |y|\le2Y$ are uniformly bounded. Indeed $\log Y/D$ stays in
a compact positive range. Rescale each probe by this ratio in the
zero statistic and apply the unit-cell estimates of the preceding note,
§3. The gamma term is bounded there as well. On $[1/2,4]$ in the $u$
variable, Young's inequality or translation of the two endpoints gives
$\|w_R-1_{[1,2]}\|_2\ll R^{-1/2}$, since
$\|1_{[1,2]}(\cdot-t)-1_{[1,2]}\|_2\le\sqrt{2|t|}$.
Apply Cauchy–Schwarz and the moment bounds. Outside this interval
$|w_R(u)|\ll_N R^{-N}(1+|u|)^{-N}$ for every $N$.
Sum the dyadic bounds on $T^{-1/2}\le |u|\le T$ against this majorant.
The remaining two tails are $o(1)$ by the global logarithmic bound.
Finally remove the compensation on $[1,2]$ using the integration by
parts estimate and Hölder. This proves (4).


### The shape of a possible compensated pair limit

A further constraint illustrates what still has to be evaluated. Fix a real
$a\in C_c^\infty((0,\infty))$. In logarithmic frequency $z$ define
the real signed measure

$$
 d\sigma_{T,a}=\sum_p a_p a(\alpha_p)\delta_{\log p}
   -1_{z>0}a(z/D)e^{z/2}\,dz/D.
$$

Let $M_T$ be its product with itself pushed to $v=T(z-z')$, with
the discrete diagonal $\sum_p a_p^2 a(\alpha_p)^2\delta_0$ subtracted.
If $M_T$ has a full distributional limit on compact smooth tests as
$T\to\infty$, that limit is $c(a)\delta_0$ for some real $c(a)$.

Indeed the angular Fourier transform of $M_T$ is

$$
 F_{T,a}(u)=\left|\int e^{-iTuz}\,d\sigma_{T,a}(z)\right|^2
              -\sum_p a_p^2 a(\alpha_p)^2 .
$$

It is even. The proof of (4) applies to the complex probe with only
positive frequencies by taking real and imaginary parts.
In particular $\int(1+|u|)^{-4}|F_{T,a}(u)|^2du$ is uniformly bounded,
using fourth moments on the dyadic ranges and the logarithmic bound
on the two tails. The diagonal is bounded by Mertens.
Thus compact-test convergence of $M_T$ extends to tempered-distribution
convergence by density and weighted Cauchy–Schwarz. Its Fourier limit
is locally $L^2$ by weak compactness.

For any fixed $b>0$ put $D'=\log(bT)$ and
$a_b(x)=(D'/D)a(D'x/D)$. Exactly
$F_{T,a}(bu)=F_{bT,a_b}(u)$ including the diagonal. The profiles
$a_b-a$ are $O_b(D^{-1})$ in every fixed smooth seminorm with common
compact support. The same estimates applied to $D(a_b-a)$ and
Cauchy–Schwarz show $F_{bT,a_b}-F_{bT,a}\to0$ on Schwartz tests.
A full Fourier limit is therefore dilation invariant. It is constant
on each open half-line, by translation invariance in log coordinates.
Evenness identifies the two constants and local $L^2$ excludes a term
supported just at zero. Fourier inversion proves the assertion.
The same conclusion holds if only $W M_T$ has a full compact-test
limit. Divide by $W$ near zero first. For a test $\varphi$ with
arbitrary compact support use $M_T(\varphi(b\,\cdot))=
M_{bT,a_b}(\varphi)$ with $b$ large enough to shrink the test support,
where $M_{bT,a_b}$ denotes the measure constructed with the changed
profile. The preceding continuity estimate then gives convergence for
$\varphi$ itself.

The sine prediction would identify the coefficient as

$$
 c(a)=-\int_1^\infty(\alpha-1)a(\alpha)^2\,d\alpha .
$$

Indeed one may test the Fourier limit on $1_{[1,2]}$ by the local
$L^2$ bound. The compensation there vanishes asymptotically. The
centered sine spectrum is $\min(|\alpha|,1)$ by the triangular transform
of $S^2$, and the removed prime diagonal tends to
$\int_0^\infty\alpha a(\alpha)^2d\alpha$ by Mertens. This explains the
prediction without assuming it in the shape argument. Neither existence
of this full compensated limit nor that coefficient is proved here.

## 5. The remaining arithmetic estimate

Apply (4) to the $h_{m,n_j}$ of
[§5 of the earlier note](TwoScaleCurvature.md), fixing $m$ first.
With $n_j=\lfloor mx_j\rfloor$, defining
$J_{m,R,T}=\int w_R(u)\prod_j P^c_T(h_{m,n_j};Tu)\,du$, the missing
sufficient and necessary test under RH becomes

$$
 \liminf_{m\to\infty}\lim_{R\to\infty}\liminf_{T\to\infty}
 m^r J_{m,R,T}\ \ge\
 \det[S(x_i-x_j)]_{i,j\le r}. \tag{5}
$$

The middle limit exists by (4) for each fixed $m$.
One needs every $r\ge2$ and almost every tuple of distinct positions.
For the equivalence, the prior note uses uniform moments, Fatou,
positivity, restricted correlation equality and determinacy of the
sine factorial moments. At order two subtracting the balanced part
leaves the target $\cos(2\pi d)/(2\pi^2 d^2)$ in those limits.
For $r=3$ the products already include $pq/r'$ with $r'$ prime.
No bound at those orders follows here from (2) or (3).

The [companion construction](PairCurvatureCountermodel.md) explains the
statistical gap. The all-order arithmetic lower bound (5), inequality
(22) and the zeta GUE limit remain open in this argument. No use of
GRH or simplicity supplies the missing signed estimate.

**Formal scope.** [MicroscopicPrimePairs.lean](MicroscopicPrimePairs.lean)
proves the lock identities and transfer under a Lipschitz bound, the
height-window estimates, (1), divergence and the exact signed split,
as well as the scalar and integrated curvature obstruction in the
companion note. The continuum limit, explicit-formula transfers and
point-process constructions here are paper proofs.
