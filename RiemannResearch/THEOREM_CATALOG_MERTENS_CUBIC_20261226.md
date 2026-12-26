# Cubic Mertens energy and a single multiple zero

## Conditional research reduction

The Lean module `RiemannResearch/RH/MertensCubicEnergy.lean` works in
`RiemannResearch.RH.MertensWeightedEnergy`. Write

$$
 M(x)=\sum_{n\le x}\mu(n),\quad
 E(Y)=\int_1^{e^Y}\frac{|M(x)|^2}{x^2}\,dx,\quad
 P_h(N)=\sum_{n=1}^N\frac{M(n)^2}{n^{2+2h}}.
$$

The theorem names below refer only to the discrete and integral reduction.
The continuous Fourier estimates in the subsequent sections are paper arguments.

- `paretoEnergy_cells` includes interval integrability and the exact identity
  $E(\log(N+1))=\sum_{n=1}^N M(n)^2/(n(n+1))$.
- `integral_iff_abel` identifies $E(Y)=o(Y^3)$ with
  $\sup_N h^3P_h(N)\to0$ in the sense of bounds simultaneous in every finite $N$.
- `integral_iff_signed` replaces $P_h(N)$ in this upper bound by its signed off-diagonal part.
  Indeed with $W_j=\sum_{n=j}^N n^{-2-2h}$ the exact expression is
  $P_h(N)=\sum_{j=1}^N\mu(j)^2 W_j+2\sum_{i<j\le N}\mu(i)\mu(j)W_j$
  with positive indices. The entire diagonal costs at most $2h^2$ after rescaling when $0<h\le1$.
- `transform_bound` gives $h^4/|\zeta(s)|^2\le2|s|^2\delta$ for
  $\Re s=1/2+2h$, $s\ne1$, if $0<h\le1$ and $h^3P_h(N)\le\delta$ for every $N$.
- `simple_of_frequent` needs only arbitrarily small such dampings for every
  $\delta>0$ to rule out a multiple zero on the line.
- `rh_and_simple_of_integral` deduces RH and nonvanishing of the derivative at
  every nontrivial zero from the integral estimate alone.

**Open.** Derive the uniform signed bound from RH and Dirichlet GRH.
No result here uses a Hardy–Littlewood conjecture, GUE, or an assumed simplicity result.

## Pareto Fourier inversion and the remaining frequency range

Assume RH. Put $f(u)=1_{u\ge0} e^{-u/2} M(e^u)$. Thus $E(Y)=\int_0^Y |f(u)|^2\,du$.
The classical RH bound $M(x)\ll_\epsilon x^{1/2+\epsilon}$ gives
$e^{-au} f\in L^1\cap L^2$ for $a>0$. With forward kernel $e^{-itu}$ its transform is

$$
 F(a+it)=\frac{1}{s\zeta(s)},\qquad s=\tfrac12+a+it.
$$

This follows from partial summation first for $\Re s>1$ and then by continuation.
At $s=1$ the right side has a removable zero. At every continuity point $u>0$,
Gaussian-regularized inverse Fourier transformation gives

$$
 f(u)=\lim_{\eta\downarrow0}\frac{e^{au}}{2\pi}
     \int_{\mathbb R} F(a+it)e^{itu-\eta t^2/2}\,dt .
$$

The exact energy identity is

$$
 A(a):=\frac1{2\pi}\int_{\mathbb R}|F(a+it)|^2\,dt
 =\int_0^\infty e^{-2au}|f(u)|^2\,du
 =2a\int_0^\infty e^{-2au}E(u)\,du .
$$

The last equality follows by Tonelli. It gives
$E(Y)=o(Y^3)\iff a^3 A(a)\to0$.
In fact, use $E(Y)\le e^2 A(1/Y)$ in one direction. In the other, insert
$E(u)\le C_\eta+\eta u^3$ and obtain $a^3 A(a)\le a^3 C_\eta+3\eta/4$.

### A quantitative RH upper bound

For every fixed $b>2/3$, set $T_0=\exp(a^{-b})$.
For some $c_b>0$ and all small $a$,

$$
 \int_{|t|\ge T_0}|F(a+it)|^2\,dt\ll_b T_0^{-c_b}.
$$

Indeed use [Bui and Florea, Theorem 1.2, (1.3)–(1.5)](https://arxiv.org/pdf/2302.07226)
with $k=1$ on $[T,2T]$, $T\ge T_0$. Here $u=\log(1/a)/\log\log T\le 1/b<3/2$.
The mean of $|\zeta|^{-2}$ in the small-shift range is at most a constant times
$T^{(1+\delta)(u-1/2+\epsilon)}$. Choose fixed $\epsilon,\delta>0$
small enough that the exponent is at most $1-c_b$. In the other two ranges the
bounds are $T^{o(1)}$. Multiplying by $O(T^{-2})$, restoring the interval length,
and summing the geometric majorant over dyadic shells proves the assertion.
Conjugation handles the negative half-axis.

For the remaining frequencies use
$|F(a+it)|\le (2+|t|)^{C\log(1/a)}$ for $0<a<1/4$.
To see this, pair the zeros in the Hadamard product for the even entire function
$\xi(1/2+z)$. Under RH the absolute ratio $|\xi(2+it)/\xi(1/2+a+it)|$ is the product
over the signed ordinates with multiplicities of
$((9/4+(t-\gamma)^2)/(a^2+(t-\gamma)^2))^{1/2}$.
The $O(\log(2+|t|))$ zeros within distance one cost at most $3/(2a)$ each.
Group the other zeros by integer distance and use the convergent majorant
$C\sum_{j\ge1} j^{-2}\log(2+|t|+j)$. Stirling and the Euler product at 2
cost at most a fixed polynomial. This proves the claimed bound also on compact
height intervals by adjusting the constant.

Consequently $\log(1+A(a))\ll_b a^{-b}\log(1/a)$.
Taking $a=Y^{-3/5}$ in $E(Y)\le e^{2aY} A(a)$, and $b>2/3$ sufficiently close to
$2/3$, gives for every $\epsilon>0$ and sufficiently large $Y$

$$
 E(Y)\ll_\epsilon \exp(Y^{2/5+\epsilon}).
$$

This falls well short of the cubic target. The precise remaining estimate is

$$
 a^3\int_{|t|<\exp(a^{-b})}|F(a+it)|^2\,dt=o(1)
$$

for one fixed $b>2/3$. Replacing the growing interval by a fixed compact
interval would lose a possible contribution from frequencies escaping to infinity.
No uniform lower bound for derivatives at simple zeros was assumed.

## What one multiple zero would cost on every long window

Still under RH, let $m\ge1$ and let $S$ be a finite set of distinct zeros
$\rho=1/2+i\gamma$ of order exactly $m$. Then

$$
 \liminf_{Y\to\infty}\frac{E(Y)}{Y^{2m-1}}
 \ \ge\ \frac{m^2}{2m-1}\sum_{\rho\in S}
         \frac{1}{|\rho\zeta^{(m)}(\rho)|^2}.
$$

Here is a localized inverse Fourier argument that avoids assuming any global
summability of reciprocal derivatives. Fix $0<d<1/2$ and $v\in[dY,(1-d)Y]$.
Let $G_Y(w)=e^{-w^2/(2Y)}/\sqrt{2\pi Y}$. For each fixed $\rho\in S$,
Gaussian inversion on $\Re z=\sigma>0$ gives

$$
 \int_0^\infty f(u)e^{-i\gamma u}G_Y(v-u)\,du
 =\frac1{2\pi i}\int_{\Re z=\sigma}F(i\gamma+z)e^{vz+Yz^2/2}\,dz .
$$

Choose $0<r<1$ isolating the pole at zero in a closed square of radius $r$.
Fix $0<\sigma<\min(r,d)$ with $\sigma+\sigma^2/2<r^2/2$.
Shift only the segment $|\Im z|\le r$ to $-\sigma$.
The original outer rays have an exponentially small integral since $F$ is
bounded on the initial line by absolute Laplace convergence. The horizontal
sides have the same decay. On the new segment the exponent has real part at
most $(-d\sigma+\sigma^2/2)Y$. The leading Laurent coefficient is
$m!/(\rho\zeta^{(m)}(\rho))$. Taking the residue gives uniformly

$$
 c_\rho v^{m-1}+O_{\rho,d}(Y^{m-2}),\qquad
 c_\rho=\frac{m}{\rho\zeta^{(m)}(\rho)}.
$$

Every use of a quadratic term from the Gaussian replaces two powers of $v$
by one power of $Y$. For $m=1$ the error is exponentially small. Truncating
the $u$ integral at $Y$ costs exponentially little by
$|f(u)|\ll_\epsilon e^{\epsilon u}$ with $\epsilon$ small compared with $d^2$.

To sum the contributions, test $f\,1_{[0,Y]}$ against
$e^{i\gamma u}(G_Y*w_Y)(u)$ where
$w_Y(v)=v^{m-1}1_{[dY,(1-d)Y]}(v)$.
Fubini gives inner product $c_\rho Y^{2m-1}J_d+O(Y^{2m-2})$, with
$J_d=\int_d^{1-d}x^{2m-2}\,dx$ and the inner product linear in its first argument.
After rescaling $u=Yx$, the envelope divided by $Y^{m-1}$ converges in
$L^2(\mathbb R)$ to $x^{m-1}1_{[d,1-d]}(x)$ by Gaussian approximation.
The Gram matrix divided by $Y^{2m-1}$ thus tends to $J_d I$ by
Riemann–Lebesgue. Orthogonal projection onto this finite span gives the
inequality after $d\downarrow0$. One can now take the supremum over finite sets.

In particular, a double zero together with its conjugate forces
$\liminf E(Y)/Y^3\ge 8/(3|\rho\zeta''(\rho)|^2)>0$.
A higher order forces divergence on the cubic scale.
Thus a vanishing liminf would already prove simplicity. This last statement
uses the Gaussian argument above, not a conversion of sparse sharp cutoffs
into uniform Abel bounds.

## Why the converse needs care

For each fixed $T>0$ avoiding endpoint ordinates, the compact piece
$a^3(2\pi)^{-1}\int_{-T}^T|F(a+it)|^2dt$ tends to zero if all zeros in
the band are simple. If the highest order there is two, its limit is
$\sum_{|\gamma|<T,\ m_\rho=2}1/|\rho\zeta''(\rho)|^2$ over distinct zeros.
Higher orders give divergence. To see this, split into disjoint neighborhoods
of the finitely many poles and scale $t-\gamma=aw$. A double pole has coefficient
$2/(\rho\zeta''(\rho))$ and $\int_\mathbb R (1+w^2)^{-2}\,dw=\pi/2$.
The analytic remainders have lower order by Cauchy–Schwarz.

It follows under RH that the requested estimate is equivalent to simplicity
**and** the following uniform tail condition for any fixed $b>2/3$.

$$
 \lim_{T\to\infty}\limsup_{a\downarrow0}
 a^3\int_{T<|t|<\exp(a^{-b})}|F(a+it)|^2\,dt=0 .
$$

The high-frequency estimate above handles the region beyond this cutoff.
Neither the location of zeros nor finite-band convergence provides the
intermediate bound in this argument. All statements about $M$ above use
the conductor-one case. Bounds averaged over other characters would need a
separate argument controlling this individual component.
