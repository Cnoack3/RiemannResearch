# Mertens energy and the order of a zeta zero

The test polynomial was proposed by Christian Noack for the finite convolution in the
[sparse energy note](THEOREM_CATALOG_MERTENS_SPARSE_20261226.md).
Keeping the exact truncated kernels as the projection vectors gives a bound at every
large cutoff. All estimates below are unconditional. The arithmetic upper bound
needed for simplicity remains open.

## Theorem

Let $M(t)=\sum_{n\le t}\mu(n)$, $E(X)=\int_1^X |M(t)|^2\,dt/t^2$, and $Y=\log X$.
For any fixed finite set $F$ of distinct zeros $\rho=1/2+i\gamma$ of $\zeta$,
write $r_\rho=\operatorname{ord}_\rho\zeta$ and $d_\rho=2r_\rho-1$.
There is an explicit $C_F$ such that for $Y\ge1$,

$$
 E(e^Y) \ \ge\
 \left(1-\frac{C_F}{Y}\right)
 \sum_{\rho\in F}
 \frac{r_\rho^2\,Y^{d_\rho}}{d_\rho\,|\rho\zeta^{(r_\rho)}(\rho)|^2}.
 \tag{1}
$$

The finite-cutoff matrix formula (9) below retains the full projection and its
squared residual. The error in (1) is relative to the full sum. When orders differ,
(1) by itself does not identify lower terms in an asymptotic expansion.

For any $m\ge1$, with the sum taken over **all** distinct critical-line zeros
of exact order $m$, in the extended nonnegative reals,

$$
 \liminf_{X\to\infty}\frac{E(X)}{(\log X)^{2m-1}}
 \ \ge\ \frac{m^2}{2m-1}
 \sum_{\operatorname{Re}\rho=1/2,\ r_\rho=m}
 \frac{1}{|\rho\zeta^{(m)}(\rho)|^2}.
 \tag{2}
$$

Indeed apply (1) to each finite subset, then take the supremum. No interchange
of an infinite sum with a limit is needed. A single zero of higher order forces
the ratio in (2) to tend to infinity by (1) at its actual order. A zero strictly
to the right of the critical line gives the same conclusion at every fixed
logarithmic power by (11) below.

The coefficients for $m=1,2,3,4$ are $1,4/3,9/5,16/7$. A nonreal conjugate
pair gives twice the single-zero contribution. In particular a double pair
gives $8/(3|\rho\zeta''(\rho)|^2)$. The coefficients are the exact contributions
of these projections. No assertion of equality with the total energy is made.

## 1. The finite identity and its transforms

Extend the following functions by zero on the negative half-line. For $u\ge0$ put

$$
 f(u)=e^{-u/2}M(e^u),\qquad
 g(u)=e^{-u/2}\big(\lfloor e^u\rfloor-2\lfloor e^u/2\rfloor\big),\qquad
 q(u)=e^{-u/2}\big(u-2(u-\log 2)_+\big).
$$

Then $E(e^Y)=\int_0^Y|f(u)|^2du$, $|g(u)|\le e^{-u/2}$ and $|q(u)|\le u e^{-u/2}$.
In the causal convolution $(f*g)(u)$, the first floor after removal of $e^{-u/2}$
gives

$$
 \sum_{dn\le e^u}\mu(d)(u-\log(dn))
 =\sum_{k\le e^u}(u-\log k)\sum_{d\mid k}\mu(d)=u.
$$

The second gives $-2(u-\log 2)_+$ by the identical calculation with $u-\log2$.
Thus $f*g=q$ pointwise. All expansions here are finite.

Use $\mathcal L h(z)=\int_0^\infty h(u)e^{-zu}\,du$ and write $s=1/2+z$,
$D(s)=1-2^{1-s}$. Then

$$
 G(z)=\mathcal Lg(z)=D(s)\zeta(s)/s,\qquad
 Q(z)=\mathcal Lq(z)=D(s)/s^2,\qquad \Re s>0.
 \tag{3}
$$

For the first formula expand the two floors first on $\Re s>1$, where absolute
convergence holds. The integral is holomorphic on $\Re s>0$ by exponential
domination on compacta, and the singularity of $D(s)\zeta(s)$ at $1$ is
removable. The formula for $Q$ follows by direct integration. This argument
never takes the Laplace transform of $f$ on the critical line.

At a line zero of order $m$ set $\lambda=i\gamma$. The factor $D(\rho)$
is nonzero since $|2^{1-\rho}|=\sqrt{2}$. Differentiation in (3) gives

$$
 \int_0^\infty v^j g(v)e^{-\lambda v}\,dv=(-1)^j G^{(j)}(\lambda),\qquad
 G^{(j)}(\lambda)=0\quad(0\le j<m),\qquad
 G^{(m)}(\lambda)=\frac{D(\rho)}{\rho}\zeta^{(m)}(\rho)\ne0 .
 \tag{4}
$$

In particular **all** moments with indices $0,\ldots,m-1$ vanish. The
zeroth moment counts. The exponential bound on $g$ justifies every derivative.

## 2. A polynomial with the required endpoint conditions

Set $d=2m-1$ and use the polynomial

$$
 \phi_m(x)=d\int_x^1(t-x)^{m-1}t^{m-1}\,dt.
 \tag{5}
$$

At zero this is $d\int_0^1t^{2m-2}dt=1$. For $0\le j<m$ its $j$th derivative is
$(-1)^jd(m-1)!/(m-1-j)!$ times the integral in (5) with exponent $m-1-j$
on $t-x$, omitting the outside factor $d$. These derivatives vanish at $1$.
One more differentiation gives $(-1)^m d(m-1)!x^{m-1}$. The degree is $d$,
and uniqueness follows by subtracting two candidates and using the $m$
endpoint conditions. Expanding at the endpoint gives

$$
 \phi_m(1+w)=(-1)^m d\sum_{k=0}^{m-1}
 \binom{m-1}{k}\frac{(m-1)!\,k!}{(m+k)!}\,w^{m+k}.
$$

This also follows by integrating the binomial expansion of the $m$th
derivative $m$ times with zero initial data at $1$. In particular
$\phi_1=1-x$ and $\phi_2=1-3x/2+x^3/2$.

## 3. Uniform control including the last endpoint

For a zero as in (4), let $Y\ge1$, $0\le x\le1$, $T=Y(1-x)$ and define

$$
 K_{\rho,Y}(x)=\int_0^T g(v)e^{-i\gamma v}\phi_m(x+v/Y)\,dv,\qquad
 c_\rho=\frac d m G^{(m)}(i\gamma).
$$

Extending the polynomial integral to infinity, Taylor expanding exactly at $x$,
then subtracting the tail gives the identity

$$
 \begin{aligned}
 Y^mK_{\rho,Y}(x)
 &=c_\rho x^{m-1}
 +\sum_{j=m+1}^{d}\frac{(-1)^j G^{(j)}(i\gamma)\phi_m^{(j)}(x)}
                           {j!\,Y^{j-m}}\\
 &\quad-Y^m\int_T^\infty g(v)e^{-i\gamma v}\phi_m(1+(v-T)/Y)\,dv .
 \end{aligned}
 \tag{6}
$$

Let $P_j=\max_{[0,1]}|\phi_m^{(j)}|/j!$, $b_j=|\phi_m^{(j)}(1)|/j!$,
$L_m=\max(1,P_1)$, and

$$
 A_m=\sum_{j=m+1}^{d} P_j\,2^{j+1}j!,\qquad
 B_m=\sum_{j=m}^{d} b_j\,2^{j+1}j!.
$$

The first sum is zero for $m=1$. Since $\int_0^\infty t^je^{-t/2}dt=2^{j+1}j!$,
the finite sum in (6) is bounded by $A_m/Y$. In the last integral put $v=T+t$.
The zero at $1$ makes $Y^m|\phi_m(1+t/Y)|\le\sum_{j=m}^d b_j t^j$ for all
$t\ge0$. Consequently

$$
 \left|Y^m K_{\rho,Y}(x)-c_\rho x^{m-1}\right|
 \le A_m/Y+B_m e^{-Y(1-x)/2}.
 \tag{7}
$$

This envelope is uniform in $x$, including $x=1$. Its second term need not
be small there. Its $L^1[0,1]$ cost is at most $2B_m/Y$.

Put $Q_{\rho,Y}=\int_0^Y q(u)e^{-i\gamma u}\phi_m(u/Y)du$. The mean value theorem
on $[0,1]$ and $1\le u/Y$ on the omitted tail give

$$
 |Q_{\rho,Y}-Q(i\gamma)|\le
 \frac{L_m}{Y}\int_0^\infty u^2e^{-u/2}du=\frac{16L_m}{Y}.
$$

## 4. Finite projection with the exact kernels

Use the complex inner product conjugate-linear in its first argument. In
$L^2[0,1]$ take $w_Y(x)=\sqrt{Y}\,f(Yx)$, so $\|w_Y\|^2=E(e^Y)$. Define

$$
 h_{\rho,Y}(x)=\sqrt d\,e^{i\gamma Yx}
 \overline{Y^m K_{\rho,Y}(x)/c_\rho},\qquad
 p_{\rho,Y}(x)=\sqrt d\, x^{m-1}e^{i\gamma Yx}.
$$

Use each zero's own $m=r_\rho$ and $d=d_\rho$. On the finite triangle
$u,v\ge0$, $u+v\le Y$, Fubini applies since all factors are bounded there
for fixed $Y$. Integrating $q=f*g$ against the polynomial and changing
variables $u=Yx$ gives exactly

$$
 \begin{aligned}
 Q_{\rho,Y} &= Y\int_0^1 f(Yx)e^{-i\gamma Yx}K_{\rho,Y}(x)\,dx,\\
 b_{\rho,Y}:=\langle h_{\rho,Y},w_Y\rangle
 &=\sqrt{d}\,Y^{m-1/2} Q_{\rho,Y}/c_\rho,\qquad
 \frac{Q(i\gamma)}{c_\rho}
 =\frac{m}{d\,\rho\zeta^{(m)}(\rho)} .
 \end{aligned}
 \tag{8}
$$

No upper estimate for $E$ has been used. The replacement of $K$ by its leading
term is made only inside the Gram calculation.

Let $H$ synthesize the vectors $h_{\rho,Y}$ as columns, let
$G_Y=H^*H$ and $b_Y=H^* w_Y$. For any complex coefficient vector $a$,

$$
 E(e^Y)=2\Re(a^*b_Y)-a^*G_Ya+\|w_Y-Ha\|^2 .
$$

If $G_Y$ is invertible the choice $a=G_Y^{-1}b_Y$ gives

$$
 E(e^Y)=b_Y^*G_Y^{-1}b_Y+\|w_Y-HG_Y^{-1}b_Y\|^2 .
 \tag{9}
$$

Here are explicit error constants. Set $s_\rho=\sqrt{d_\rho}$,
$U_\rho=s_\rho(A_m+2B_m)/|c_\rho|$ and $V_\rho=s_\rho+U_\rho$.
By (7), $\|h_\rho-p_\rho\|_1\le U_\rho/Y$ and
$\|h_\rho\|_\infty\le V_\rho$, suppressing the index $Y$. Thus the
entrywise difference between the two Gram matrices is bounded by
$(U_\rho V_\sigma+V_\rho U_\sigma)/Y$ by adding and subtracting
$\langle p_\rho,h_\sigma\rangle$. The ideal vectors have norm one.
For $\rho\ne\sigma$ use $n=r_\rho+r_\sigma-2$ and
$a=\gamma_\sigma-\gamma_\rho\ne0$. Integration by parts yields

$$
 \left|\int_0^1 x^ne^{iaYx}\,dx\right|\le\frac{2}{|a|Y}.
$$

For $n=0$ both endpoints contribute. For $n>0$ the endpoint at zero
vanishes and the derivative $nx^{n-1}$ has integral one.

For nonempty $F$ define

$$
 \begin{aligned}
 D_F&=\max_{\rho\in F}\left\{
 \sum_{\sigma\in F}(U_\rho V_\sigma+V_\rho U_\sigma)
 +\sum_{\sigma\ne\rho,\ \sigma\in F}
 \frac{2s_\rho s_\sigma}{|\gamma_\sigma-\gamma_\rho|}\right\},\\
 R_F&=\max_{\rho\in F}16L_{r_\rho}/|Q(i\gamma_\rho)|,\qquad
 C_F=D_F+2R_F.
 \end{aligned}
$$

The Hermitian row bound gives $\|G_Y-I\|_{\rm op}\le D_F/Y$,
hence invertibility for $Y>D_F$. Even without invertibility,
$a=b_Y/(1+D_F/Y)$ in the variational identity gives

$$
 E(e^Y)\ge \frac{\|b_Y\|^2}{1+D_F/Y}
 =\frac{1}{1+D_F/Y}\sum_{\rho\in F}
 \frac{d_\rho Y^{d_\rho}}{|c_\rho|^2}|Q_{\rho,Y}|^2 .
 \tag{10}
$$

By (8) and the estimate on $Q_{\rho,Y}$ the right side is at least
the sum in (1) times $(1-R_F/Y)_+^2/(1+D_F/Y)$. This factor is
at least $1-(2R_F+D_F)/Y$ by elementary algebra. For empty $F$ use
$C_F=0$. The constants can deteriorate for close ordinates or growing sets.
No lower bound on spacings outside the chosen finite set is needed.

## 5. Zeros off the line and sparse cutoffs

Suppose $\rho=\beta+i\gamma$ with $1/2<\beta<1$ is a zero. Set
$\lambda=\rho-1/2$ and $a=\beta-1/2>0$. Now $G(\lambda)=0$ and
$Q(\lambda)\ne0$ by (3). With the constant cutoff the same finite triangle gives

$$
 \int_0^Yq(u)e^{-\lambda u}\,du
 =-\int_0^Y f(u)e^{-\lambda u}\int_{Y-u}^\infty
                g(v)e^{-\lambda v}\,dv\,du .
$$

The inner tail has modulus at most $e^{-\beta(Y-u)}/\beta$.
After including $e^{-au}$ the bound becomes
$e^{-aY}e^{-(Y-u)/2}/\beta$. Its squared integral over $u$ is
$e^{-2aY}(1-e^{-Y})/\beta^2$. Cauchy–Schwarz and convergence on the left yield

$$
 \liminf_{X\to\infty} X^{1-2\beta} E(X)
 \ \ge\ \beta^2|Q(\rho-1/2)|^2>0 .
 \tag{11}
$$

The functional equation reflects any nontrivial zero on the other side to a
right-hand zero. Thus any fixed power of $\log X$ bounding $E$ on an unbounded
sequence implies RH.

For any real cutoffs $X_j\to\infty$, let $Y_j=\log X_j$.

* If $E(X_j)=o(Y_j^{2m-1})$, every nontrivial zero has order **strictly
  below $m$**. Indeed (11) gives RH and a singleton in (1) contradicts the
  hypothesis at any order $r\ge m$. For $m=1$ this would exclude all
  nontrivial zeros and is impossible. For $m=2$ it gives simplicity.
* If $E(X_j)=O(Y_j^{2m-1})$, all orders are at most $m$. The reciprocal
  derivative series in (2) is finite and bounded by $(2m-1)/m^2$ times
  the liminf of the ratios along that sequence. The same applies if only
  that subsequential liminf is finite, by passing to a further subsequence.

No bound on $X_{j+1}/X_j$ occurs. No Hardy–Littlewood conjecture, GUE,
GRH, or initial RH assumption enters any of these implications.

## Open arithmetic problem

For simplicity the missing input is a sequence $X_j\to\infty$ with
$E(X_j)=o(\log^3 X_j)$ for the actual Möbius function, even under RH
and Dirichlet GRH. In the notation of the [sparse criterion](THEOREM_CATALOG_MERTENS_SPARSE_20261226.md),
the verified equivalence `sparse_iff_signed` reduces that input to finding,
for every $\varepsilon>0$, arbitrarily large integers $N$ with

$$
 2\sum_{1\le a<b\le N}\mu(a)\mu(b)\sum_{k=b}^N k^{-2}
 \le \varepsilon\log^3(N+1).
$$

The projection controls energy from below. It supplies no upper bound on the
squared residual in (9), and hence no proof of this arithmetic estimate.

## Lean theorem guide

The formal statements use the exact Pareto integral in
[the cubic energy module](RH/MertensCubicEnergy.lean). The namespace for the
main result is `RiemannResearch.RH.MertensWeightedEnergy.Fourier`.

* [MertensFourierEnergy](RH/MertensFourierEnergy.lean) proves
  `finite_order_energy`. For every finite type with an injective map to
  critical-line zeros of exact order $m\ge1$ and every real $r$ strictly
  below the right side of (2) for that family, the normalized energy exceeds
  $r$ eventually. This quantifier form includes an infinite liminf. It needs
  no energy hypothesis. The same file contains `pairing` and `Qcut_limit`.
* [MertensFourierConvolution](RH/MertensFourierConvolution.lean) proves
  `mertens_floor_convolution` and `mertens_parity_convolution` from the actual
  Möbius sums. [MertensFourierTriangle](RH/MertensFourierTriangle.lean)
  proves the finite Fubini identity.
* [MertensFourierKernel](RH/MertensFourierKernel.lean) proves the exact Taylor
  expansion, normalization, endpoint vanishing, signed moment cancellation,
  the full truncated integral identity, `truncated_bound`, and $L^2$ convergence.
  The index is $n=m-1$. Its explicit coefficient majorants may differ from
  the suprema used in (7).
* [MertensFourierMoments](RH/MertensFourierMoments.lean) proves the actual
  parity transform by exponential substitution in the existing Pareto atom
  identity. Differentiation under the integral gives `parity_moment`,
  `zero_moments`, and `parity_kernel_L2`. The factor in this module is
  $D(\rho)/\rho$. [MertensFourierNumerator](RH/MertensFourierNumerator.lean)
  proves `numerator_limit`.
* [MertensFourierWaves](RH/MertensFourierWaves.lean) gives the diagonal
  integral and the explicit off-diagonal bound.
  [MertensFourierGram](RH/MertensFourierGram.lean) proves the variational
  and normal-equation identities with residual, perturbation of Gram entries,
  and the finite-set limit inequality.
  [MertensFourierTests](RH/MertensFourierTests.lean) and
  [MertensFourierSignal](RH/MertensFourierSignal.lean) implement the exact
  tests and the energy change of variables. For a common order, Lean divides
  the vectors $h$ in (8) by $\sqrt d$ and the signal $w$ by $Y^{m-1/2}$.
  Thus the limiting diagonal is $1/d$.
* [MertensSparseEnergy](RH/MertensSparseEnergy.lean) proves
  `order_forces_energy`, `higher_order_diverges`,
  `rh_and_order_of_sparse_sequence`, and `rh_and_order_le_of_sparse_bound`
  independently via the stopped transform.
  Its half-disk multiplier uses $(1+Yz)^m$ in the denominator. The old
  subcubic statement is preserved.

The quantitative **mixed-order** remainder in (1), the supremum over all
finite subsets in (2), and the explicit off-line rate (11) are paper
consequences. The Lean theorem for (2) concerns each finite set separately.
