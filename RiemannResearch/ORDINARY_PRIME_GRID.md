# Counting and testing exceptional ordinary-prime grid points

**Status.** I get a bound independent of the mesh size for the number
of exceptional nodes on a fixed compact interval. I do not get zero
exceptions. A second calculation gives a signed test on two bandwidths
with a fixed cost for even one repeated zero. The independent signed
upper bound remains open.

Assume RH for zeta. In Section 5 I also use Dirichlet GRH to examine
what character estimates contribute. The additional ERH assumption
is not needed for the results proved below. The calculations keep
multiplicities, both signs of the ordinates, and the prime-square correction.

## 1. A uniform bound for the original grid

Use the notation of [the prime multiplicity calculation](PRIME_MULTIPLICITY.md).
Write $N=n+1$, $y_k=k/\sqrt N$ for $0\le k\le\lceil H\sqrt N\rceil$,
$A=H+1$ and

$$
K_a(d)=\frac{a^2}{a^2+d^2},\quad b_j=1+\frac1{j+1},\quad
W_n(d)=\prod_{j=1}^n K_{b_j}(d),\qquad J_n=K_1 W_n.
$$

The prime row $R_n$ is the divided difference of the absolutely convergent
von Mangoldt series with its rational and gamma terms. Under RH it equals
$\sum_\gamma m_\gamma J_n(y-\gamma)$.
Write $P(A,0)=A\,\Re(\xi'/\xi)(1/2+A)$, also computed by the absolutely
convergent prime series. For $H\ge0$, $n\ge1$ the exact surplus is

$$
66P(A,0)-\sum_k R_n(y_k)=
 \sum_\gamma m_\gamma\left(66K_A(-\gamma)-\sum_k J_n(y_k-\gamma)\right).
$$

Here every bracket is nonnegative. To see this, first
$K_1(y-x)\le3K_A(-x)$ when $0\le y\le A$, by
$x^2\le2(y-x)^2+2A^2$. Induction gives
$W_n(d)(4+nd^2)\le4$, so
$W_n(y_k-x)\le8/(8+(k-\sqrt N x)^2)$.
For $F(x)=x/(1+|x|)$,

$$
\frac8{8+x^2}\le 11\,[F(x+1)-F(x)].
$$

Indeed the difference has numerator at least one over
$(1+|x|)(1+|x+1|)$, and
$11(8+x^2)-8(1+|x|)(2+|x|)=3(|x|-4)^2+24$.
Telescoping costs at most $22$. It follows that

$$
\#\{k:R_n(y_k)\ge3/2\}\le44P(A,0).
$$

Now let $G_n$ denote the corrected **ordinary-prime** statistic
$D_n-J_n/2$ of Section 3 of the linked note. In the Lean definition,
the integral for the factor $a e^{-a|u|}/2$ is evaluated as
$a(a-1/2)/((a-1/2)^2+y^2)$ before taking divided differences.
The sum runs only over primes $p\le e^{4n}$.
The analytic transfer $|G_n(y_k)-R_n(y_k)|\le1/64$ holds on paper
for all sufficiently large $n$ for each fixed $H$, by (2) in that note
on $[0,H+1]$. Lean treats the transfer as a hypothesis.

Every exceptional node now costs at least $95/64$ in $R_n$. Thus

$$
\boxed{\#\{k:G_n(y_k)\ge3/2\}\le \frac{4224}{95}P(H+1,0).} \tag{1}
$$

This proves the desired strict upper bound outside $O_H(1)$ nodes,
a proportion $O_H(N^{-1/2})$ of the mesh when $H>0$. It allows the
same zero to cause a violation at every resolution.

### Why the error tolerance is enough

If $0<\gamma\le H$ has $m_\gamma\ge2$, round $\sqrt N\gamma$
to a nearest integer $k$. Since $K_a(d)\ge e^{-d^2}$ for $a\ge1$,

$$
R_n(y_k)\ge 2e^{-1/4}\ge 2(1-1/8)^2=49/32,\qquad
G_n(y_k)\ge97/64>3/2. \tag{2}
$$

Thus even a non-strict bound $G_n\le3/2$ on arbitrarily late whole
grids for each fixed $H$ suffices. Another sufficient target is
$\sum_k(G_n(y_k)-1)_+\le1/2$ on such grids. The independent aggregate
bound obtained here is $66P(H+1,0)$.

## 2. Direct arithmetic control on the compact Fejér grid

For $L>0$ put $w=1-u/L$ on $[0,L]$, $B(v)=\operatorname{sinc}^2(v/2)$
with $\operatorname{sinc}(t)=\sin(t)/t$ continuously extended, and

$$
T_L(y)=\frac2L\int_0^L w e^{u/2}\cos(yu)\,du
 -\frac2L\sum_{p\le e^L}\left(1-\frac{\log p}{L}\right)
  \frac{\log p}{\sqrt p}\cos(y\log p)-\frac12 B(Ly).
$$

The two-scale statistic below uses $L=n+1$ and the same centers $3k/L$
for both bandwidths. Only ordinary prime weights occur. Set
$g(u)=1+e^{-u/2}(\theta(e^u)-e^u)$ and $\rho_y=1/2+iy$.
Stieltjes partial summation, using $g(0)=0$ and $w(L)=0$, gives the
exact prime-side identity

$$
T_L(y)=-\frac2L\int_0^L g(u)
   \left[\left(\frac w2+\frac1L\right)\cos(yu)+yw\sin(yu)\right]du.
\tag{3}
$$

The constant in $g$ removes the square term, since
$L^{-1}\int_0^L w\cos(yu)\,du=B(Ly)/2$.

Here is an upper estimate directly from this prime error, without
inserting a zero expansion for $T_L$. Take $P=2\pi L/3>2L$,
$y_k=2\pi k/P$, $h=wg/L$ on $[0,L]$ and zero elsewhere in one period.
Write $c_k=\int_0^P h(u)e^{-iy_k u}\,du$,
$d_k=L^{-2}\int_0^L g(u)e^{-iy_k u}\,du$, and
$U_k=-2\Re(\rho_{y_k} c_k)$. Then $T_L(y_k)=U_k-2\Re d_k$ and

$$
\begin{aligned}
\sum_{k>0}\frac{U_k^2}{|\rho_{y_k}|^2}
&=P\int h^2+
 \frac{P}{1-e^{-P/2}}\left(\int h(u)e^{-u/2}\,du\right)^2
 -2\left(\int h\right)^2,\\
\sum_{k>0}\frac{T_L(y_k)^2}{|\rho_{y_k}|^2}
&=\sum_{k>0}\frac{U_k^2}{|\rho_{y_k}|^2}
 +4\sum_{k>0}\frac{(\Re d_k)^2-U_k\Re d_k}{|\rho_{y_k}|^2}.
\end{aligned} \tag{4}
$$

For the first equality expand the real square on the full integer mesh
and use $\rho_y/\bar\rho_y=-1+(1/2-iy)^{-1}$.
Parseval gives $\sum|c_k|^2=P\int h^2$. The periodic convolution
$h*h$ vanishes at zero since $2L<P$, hence $\sum c_k^2=0$.
Integrate its absolutely convergent Fourier series against
$e^{-v/2}$ over $v\ge0$ and sum periods. The unwrapped convolution
is supported in $[0,2L]$, yielding the exponential term. Subtract
the zero frequency and divide by two. This proves (4) with the signed
remainder retained.

Under RH the Cramér mean $M=\lim_{U\to\infty} U^{-1}\int_0^U g^2$ is finite
by [Akbary–Ng–Shahabi, Corollary 1.15(i)](https://arxiv.org/pdf/1306.1657#page=11)
and the square replacement explained in [SELBERG_SHARP.md](SELBERG_SHARP.md).
Partial integration gives $P\int h^2=2\pi M/9+o(1)$.
The exponential term is $O(1/L)$ by the RH bound $g(u)=O((1+u)^2)$.
Parseval gives $\sum|d_k|^2=O(L^{-2})$, so the remainder costs
$O(1/L)$ by Cauchy–Schwarz. Dropping only the negative zero mode gives

$$
\limsup_{L\to\infty}\sum_{k>0}\frac{T_L(3k/L)^2}{1/4+(3k/L)^2}
\le \frac{2\pi}{9} M.
$$

In $0<3k/L\le H$ at most $(8\pi/81)(1/4+H^2)M+o_H(1)$ nodes can
reach $3/2$. This uses finiteness of the mean, without assuming its
sharp value. The estimate still allows a bounded number of exceptions.

## 3. A signed sum that detects a single multiple zero

Retain the grid $y_k=3k/L$ at **both** bandwidths $L$ and $L/2$ and set
$\chi_H(y)=\max(0,\min(1,H+1-y))$ for $y\ge0$. Consider

$$
\begin{aligned}
S_L(H)&=\sum_{k\ge0}\chi_H(y_k)T_L(y_k)^2,\\
C_L(H)&=\sum_{k\ge0}\chi_H(y_k)T_L(y_k)T_{L/2}(y_k)^2,\\
A_L(H)&=C_L(H)-\frac{23}{20} S_L(H).
\end{aligned}
$$

All sums are finite. The taper removes any convention about an ordinate
exactly on a boundary. With $M_j(H)=\sum_{\gamma>0}\chi_H(\gamma)m_\gamma^j$,

$$
 S_L(H)\longrightarrow\frac{4\pi}9 M_2(H),\qquad
 C_L(H)\longrightarrow\frac{23\pi}{45} M_3(H).
 \tag{5}
$$

Here and below $L=n+1$ is enough. In particular

$$
\boxed{\lim_{L\to\infty} A_L(H)
=\frac{23\pi}{45}\sum_{\gamma>0}\chi_H(\gamma)m_\gamma^2(m_\gamma-1).} \tag{6}
$$

Each simple zero cancels. A double zero at any height in $(0,H]$
costs at least $92\pi/45$. A single arithmetic inequality with fixed slack
therefore suffices, for example

$$
\forall H\ge2,\qquad A_{n+1}(H)\le6
\quad\text{for arbitrarily large integer }n. \tag{7}
$$

Unlike a maximum, (7) permits cancellations between nodes. Under RH,
(7) implies global simplicity and hence the original $3/2$ bound.
The converse holds as well. I have not proved (7) independently.

### Proof of the sampling limits

The compact Fejér calculation in [Section 4](PRIME_MULTIPLICITY.md)
gives, uniformly on $[0,H+1]$,

$$
 T_L(y)=\sum_{\gamma}m_\gamma B(L(y-\gamma))+O_H(1/L).
$$

This uses the [Guinand–Weil formula, Lemma 2.2 of Carneiro and
Milinovich](https://arxiv.org/abs/2403.17803), partial summation for
squares and absolute convergence for higher powers. No distinct-zero
hypothesis enters. All negative ordinates and all ordinates above $H+2$
cost $O_H(L^{-2})$ by the inverse-square bound on $B$ and the convergent
inverse-square sum over zeros. Thus only finitely many positive centers
remain in each expansion, with the same conclusion at width $L/2$.

The sum over the grid of the absolute value of each unweighted profile
$B(3k-L\gamma)$ or $B((3k-L\gamma)/2)$ is uniformly bounded by comparison
with a shifted inverse-square sequence. Expanding either polynomial of
degree two or three in (5), errors with one uniform $O_H(1/L)$ factor
and at least one profile cost $O_H(1/L)$ in total. Pure error terms cost
$O_H(L\cdot L^{-2})$. For two different centers, one profile at each node
is $O_{\gamma,\eta}(L^{-2})$ and the other profile is summable over nodes.
There are finitely many pairs. This uses no effective uniform gap bound
as $H$ grows.

For each remaining common center the taper may be replaced by its value
at the center with $o_H(1)$ error. First truncate at
$|3k-L\gamma|\le R$, use the Lipschitz bound $R/L$, then let $R$ grow.
The inverse-power tails are uniform in the fractional offset. Equivalently
extend the sum to the whole integer lattice, taking the taper to vanish
on negative arguments, since each relevant center is positive.

Use the Fourier convention $B(t)=\int_{-1}^1(1-|u|)e^{itu}\,du$.
Both $B(t)^2$ and $B(t)B(t/2)^2$ have inverse Fourier supports in $[-2,2]$.
Because $2<2\pi/3$, their periodizations at step 3 have no nonconstant
Fourier coefficients. The sums converge uniformly on compact intervals
so the Fourier calculation is pointwise for every offset, including zero.
The constant term is $2\pi/3$ times the density at zero.

* For $B^2$ this density is $\int_{-1}^1(1-|u|)^2du=2/3$.
* For the mixed profile it is $1-\tfrac12\mathbb E|U+V|$ with $U,V$
  independent and of density $(1-|u|)_+$. The variable $U+V+2$ is the
  sum of four independent uniform variables on $[0,1]$. Integrating the
  distribution function up to its midpoint gives
  $2\int_0^2(t^4-4(t-1)_+^4)dt/24=7/15$ for the absolute centered moment.
  Thus the density is $23/30$.

This proves (5) and fixes the coefficient $23/20$ without assuming that
the ordinates avoid, or are equidistributed relative to, a grid.

## 4. What upper estimates still miss

Equation (1) controls the count, while (4) controls a weighted square sum.
Neither can exclude one exceptional center at large height.
Using absolute values term by term in (7) would discard the cancellation
of the entire simple-zero contribution. Conversely replacing $m_\gamma^2$
by $m_\gamma$ in the Cramér mean would already assume the desired result.
Deriving the one-sided constraint on $A_L$ independently remains open.

## 5. A limitation of nonprincipal character bounds

To test whether ordinary square-root error bounds could prove the missing
inequality, fix $\omega>0$ and $R>16$. Temporarily alter the prime weights
by multiplying them by

$$
w_p=1-4\,\mathbf1_{p\ge R}\,p^{-1/2}\cos(\omega\log p).
$$

These weights are positive and uniformly as close to one as desired.
They agree with the ordinary weights on any prescribed finite prefix
if $R$ is large enough. The change in every twisted Chebyshev function is
$O(\sqrt x)$ uniformly in the character, since
$\sum_{p\le x}\log p/\sqrt p=O(\sqrt x)$ by partial summation.
For a fixed nonprincipal Dirichlet character the change is only
$O_{\chi,\omega}(\log^3(2x))$ under GRH, by partial summation of
$\theta_\chi(x)=O(\sqrt x\log^2(qx))$.
See [Lee, Corollary 4.4](https://doi.org/10.1093/qmath/haad031)
for the bound on $x\ge\max(e^{10},q)$.

Yet the effect on the principal grid, uniformly for $|y|\le H$, is

$$
T_L^{(w)}(y)-T_L(y)
=2 B(L(y-\omega))+2 B(L(y+\omega))+O_{R,H,\omega}(L^{-1}).
$$

Expand the product of cosines in the changed prime sum. For either frequency
$v=y\pm\omega$, partial summation with the RH estimate for $\theta$ gives
$\sum_{R\le p\le e^L}(1-\log p/L)(\log p)\cos(v\log p)/p
=L B(Lv)/2+O_{R,H,\omega}(1)$.
A node within $3/(2L)$ of $\omega$ therefore gains at least
$2(29/32)^2-o(1)>3/2$, using $\sin v/v\ge1-v^2/6$ for $|v|\le3/4$.
The original statistic is bounded below by $-O_H(1/L)$ by positivity
of the spectral formula.

For nonprincipal twisted prime sums on the same grid the change is
$O_{R,H,\omega}((1+\log q)/L)$. Up to $\max(R,e^{10},q)$ use
$\sum_{p\le Z}(\log p)/p=O(1+\log Z)$, and above it use the displayed
character estimate and the integrable derivative bound
$O_{H,\omega}(x^{-2})$ for the weight in partial summation.
Thus even many small nonprincipal changes can coexist with a full
double-zero signal in the principal statistic.

This is an obstruction to using those error bounds alone. The example
changes the exact prime weights. It makes no assertion that the altered
system satisfies the zeta functional equation, RH, ERH or GRH.
