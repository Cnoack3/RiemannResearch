# Overlapping successor spans and the sine–Palm comparison

Assume RH. No use of simplicity, GUE, or unrestricted pair correlation is
made. GRH may be added but the estimates here do not require it. Use the
notation and the first-moment and inversion results of
[the width calculation](PRIME_PARETO_SCALES.md). Each start in
$(T,2T]$ uses its global successor, with ordinates listed with multiplicity.
There are $m=N(2T)-N(T)$ such starts, $L=\log T/(2\pi)$ and
$G_i=L(\gamma_{i+1}-\gamma_i)$. Denote the uniform law by $P_T$ and the
unit intensity sine–Palm forward gap distribution by $Q$. Write

$$
p_a(x)=\frac{x^2}{a^2+x^2},\quad f_a=1-p_a,\quad
U_\mu(a)=\mathbb E_\mu p_a(G),\quad
U_*(a)=\min\{U_Q(a),\liminf_{T\to\infty}U_{P_T}(a)\}.
$$

This note improves the bound in the width calculation, on paper, to

$$
\boxed{\limsup_{T\to\infty}\int_0^\infty
 [U_Q(a)-U_{P_T}(a)]_+\,da<0.220.}
$$

The desired bound is zero. Section 1 isolates an equivalent inequality
using a single strict bandwidth for all widths. Sections 2–5 bound the
deficit without assuming that inequality.

## 1. All widths, one fixed Fourier support

Let $S(x)=\sin(\pi x)/(\pi x)$, continued at zero. Choose $q=1/2$ and

$$
M_a(x)=f_a(x)
 \frac{\cosh(2\pi qa)-\cos(2\pi qx)}{\cosh(2\pi qa)-1}.
$$

This is an even integrable majorant of $f_a$. The three translates of
$\pi a e^{-2\pi a|v|}$ cancel outside $[-q,q]$. For the internal labels
$1,\ldots,m$ write $x_{ij}=L(\gamma_j-\gamma_i)$ and define

$$
\begin{aligned}
I_T(a)&=\frac1m\sum_{1\le i,\ i+2\le j\le m} M_a(x_{ij}),\\
B_T(a)&=I_T(a)+\frac1m\sum_{i=1}^m M_a(G_i),\\
C_T(a)&=I_T(a)+\frac1m\sum_{i=1}^m (M_a-f_a)(G_i).
\end{aligned}
$$

The split $U_{P_T}=1-B_T+C_T$ holds exactly, including the last
successor in both terms. The two contributions to $C_T$ are nonnegative.
The condition $j\ge i+2$ refers to labels even when the physical separation
is zero.

Here is the pair input, including the boundary estimates. For each fixed
even real $H(x)=O((1+|x|)^{-2})$ with continuous Fourier transform
supported strictly inside $(-1,1)$,

$$
\frac1m\sum_{1\le i<j\le m} H(x_{ij})
\longrightarrow \int_0^\infty H(x)(1-S(x)^2)\,dx .
\tag{1}
$$

Apply [Montgomery (1973), (2) and (3)](https://public.websites.umich.edu/hlm/paircor1.pdf#page=2)
to the two prefixes at the same physical scale. In the larger prefix use
$H(x\log T/\log(2T))$. Its transform converges uniformly to $\widehat H$
on a common compact subinterval of $(-1,1)$. Montgomery's normalized
form factor has bounded integral there by (2). The normalized weighted
sum for either prefix therefore tends to
$\widehat H(0)+\int |v|\widehat H(v)\,dv
=H(0)+\int_{\mathbb R} H(x)(1-S(x)^2)\,dx$.
The larger and smaller prefix normalizations divided by $m$ tend to
two and one respectively.

For completeness, a unit interval below $2T$ has $O(\log T)$ labels by
Riemann–von Mangoldt. Across the cut at $T$ there are $O(\log^2 T)$
pairs of distance below one and $O((k+1)\log^2 T)$ of distance in
$[k,k+1)$ for integer $k\ge1$. The total cross contribution is
$O_H(\log^2 T+\log T)$ by decay. Removing Montgomery's weight
$4/(4+d^2)$ on internal pairs costs $O_H(1/\log T)$ per starting label
after summing over partners. For $|d|<1$ the error per pair is
$O_H(L^{-2})$, and for $k\le |d|<k+1$ it is $O_H(L^{-2}k^{-2})$.
Remove exactly the diagonal of identical indices and halve. This proves
(1) with all distinct labels, including ties.

In particular $B_T(a)\to B(a)=\int_0^\infty M_a(x)(1-S(x)^2)\,dx$,
since the one additional pair costs $O_a(1/m)$. Thus under RH

$$
P_T\Rightarrow Q
\quad\Longleftrightarrow\quad
\forall a>0,\quad \liminf_T C_T(a)\ \ge\ B(a)-1+U_Q(a).
\tag{2}
$$

Indeed the right side is the model contribution of nonconsecutive
pairs plus the adjacent majorant error, by the reduced Palm intensity.
The split gives the one-sided test in the width calculation, §2, in
both directions. Neither a rank truncation nor an interchange of
limits in the rank and the height occurs in (2).

## 2. A nonnegative combination of signed rank errors

For the remaining estimates use cyclic shifts of the $m$ successive
gaps as in the width calculation, §3. Let $R_j$ denote the sum of $j$
consecutive gaps from a uniform start. The cyclic convention is only
used for fixed ranks. For the sine–Palm process use successor shifts.
In either setting $\mathbb E R_j=j\mathbb E G$, with
$\mathbb E G\to1$ in the sample and $\mathbb E G=1$ in the model.

Put $d_{b,j}=2jb^2/(b^2+j^2)^2$. The exact tangent error is

$$
\Gamma_{b,j}(x)=f_b(x)-f_b(j)+d_{b,j}(x-j)
 =\frac{b^2(x-j)^2(2jx+j^2-b^2)}{(b^2+x^2)(b^2+j^2)^2}.
$$

Set $H_j=\Gamma_{2,j}+\Gamma_{1/3,j}/6$ and
$w_j=d_{2,j}+d_{1/3,j}/6$. For $j\ge2$ both terms are nonnegative on
$[0,\infty)$. At rank one the identity

$$
H_1(x)=\frac{7x(x-1)^2(3x-2)^2}{20(x^2+4)(9x^2+1)}
$$

resolves the sign even at ties. The coefficient $1/6$ is minimal for
these two widths, by substitution at zero.

For every fixed $J$ we obtain

$$
\limsup_T\sum_{j=1}^J\mathbb E H_j(R_j)\le
 D:=\delta(2)+\tfrac16\delta(1/3)<645/10000.
\tag{3}
$$

The same bound holds for the model without the limsup. To see this,
extend the sum to $n\ge J$ by positivity. At each of the two widths
use the **unit** bandwidth majorants from the width calculation, §§3–4.
Their excess over $f_b$ is nonnegative. The upper bound for each fixed
$n$ after taking the height limit is the corresponding linear
combination of $\delta(b)+\sum_{j>n}f_b(j)$. The linear terms tend to
zero with $n$ fixed. Now let $n$ increase. Here

$$
\delta(b)=\frac1{\pi^2}\sum_{j\ge1}\frac{j^2}{(b^2+j^2)^2}
\le\min\left(\frac16,\frac1{4\pi b}\right).
$$

Keep the first correction at $1/3$ to get
$\delta(1/3)\le1/6-19/(100\pi^2)<1/6-19/1000$.
Use $\delta(2)\le1/(8\pi)$ and $\pi>157/50$ in (3).

## 3. Overlapping spans and their separate cutoffs

Write $e_t(x)=(x-t)_+$ and define

$$
r_j=\frac{3j^2+4}{2j},\qquad
C_J=\sum_{j=1}^J j w_j,\qquad A_J=\sum_{j=1}^J j w_j r_j .
$$

The notation $C_J$ in this section denotes a deterministic constant.
At each width $b$ in (3) the affine tangent for $f_b$ at $j$ vanishes
at $(3j^2+b^2)/(2j)\le r_j$. Hence
$H_j(x)\ge w_j(x-r_j)$, and positivity gives
$H_j(x)\ge w_j e_{r_j}(x)$. For nonnegative gaps,

$$
H_j(R_j)\ge w_j\sum_{i=1}^j e_{r_j}(G_i)
$$

because $e_r$ is superadditive on the nonnegative half-line for $r\ge0$.
Averaging counts each gap $j$ times. This works even if several long
gaps lie in the same span. For $t\ge A_J/C_J$ we have, pointwise,

$$
\sum_{j=1}^J j w_j e_{r_j}(x)\ge
\max(C_J x-A_J,0)\ge C_J e_t(x).
$$

Consequently for $J\ge1$,

$$
C_J\,\mathbb E e_t(G)\le\sum_{j=1}^J\mathbb E H_j(R_j),
\qquad
\limsup_T\mathbb E e_t(G)\le D/C_J.
\tag{4}
$$

The first inequality holds in every nonempty finite block, with no
normalization of its empirical mean. The second holds for the model
as well. Using the average of the cutoffs instead of the largest one
matters for the integral below.

For $a^2\ge 2t+1$ and $t,x\ge0$ we have
$\Gamma_{a,1}(x)\le d_{a,1}e_t(x)$, since
$2x+1-a^2\le2e_t(x)$ and $(x-1)^2\le a^2+x^2$.
Thus the finite inequality retains the full mean term,

$$
\mathbb E p_a(G)\ge
\frac1{1+a^2}+d_{a,1}(\mathbb E G-1)
-\frac{d_{a,1}}{C_J}\sum_{j=1}^J\mathbb E H_j(R_j).
$$

Each row below certifies $2A_J\le C_J(x^2-1)$ and $645\le u C_J$ by
rational arithmetic, using $w_j=8j/(4+j^2)^2+3j/(1+9j^2)^2$.

| $J$ | starting width $x$ | $u$ |
|---:|---:|---:|
| 2 | 3 | 752 |
| 3 | 3.09 | 501 |
| 4 | 3.23 | 401 |
| 5 | 3.36 | 349 |
| 6 | 3.47 | 318 |
| 8 | 3.65 | 283 |
| 12 | 3.92 | 252 |

For all $a\ge x$ the row gives

$$
U_*(a)\ge\frac1{1+a^2}-\frac{u}{10000}\frac{2a^2}{(1+a^2)^2}.
\tag{5}
$$

## 4. A strict gain on the middle interval

Set $b=8/5$, $m_0=5/21$ and $r=2/\sqrt5$, so $p_b(r)=m_0$.
The width calculation, §4, gives $U_*(b)\ge m_0$.
Use $h(x)=S(x-r)^2+S(x+r)^2$. By (1) for $h(qx)$ with $0<q<1$,
dropping nonadjacent pairs and allowing one final boundary term gives
an upper bound on the first-gap average. Send $q\uparrow1$.
Convergence is uniform in $x$ by decay and continuity, and a common
integrable majorant works on the limiting integral for $q\ge1/2$.
On the model side sum over all positive Palm points. In both cases

$$
\limsup\mathbb E h(G)\le1-w,\qquad
w=\int_{\mathbb R} S(x)^2S(x-r)^2\,dx
=\frac1{\pi^2r^2}-\frac{\sin(2\pi r)}{2\pi^3r^3}>\frac18 .
$$

The integral is the Fourier transform of $(1-|v|)^2$ on $[-1,1]$
evaluated at $r$. The strict bound uses $1/2<r<1$ and $\pi^2<10$.

For $x\ge0$ with $|x-r|\le5/9$,

$$
|p_b(x)-m_0|=\frac{16}{21}\frac{x+r}{b^2+x^2}|x-r|
\ge\frac{17}{50}|x-r|.
$$

Indeed $(16/21)(x+r)-(17/50)(b^2+x^2)$ is concave in $x$
and positive at $r\pm5/9$ using $0.894<r<0.895$.
Outside that interval use monotonicity at the nearer endpoint.
The triangular Fourier representation and $1-\cos u\le u^2/2$ give

$$
1-S(x-r)^2\le \min(1,\pi^2(x-r)^2/3)
\le 29(p_b(x)-m_0)^2.
$$

Consequently $\liminf\mathbb E(p_b(G)-m_0)^2\ge1/232$.

For $c=(a/b)^2\ge1$, put $d(v)=c-(c-1)v$ and $\phi(v)=v/d(v)$.
Then $p_a=\phi(p_b)$ and the exact gain is

$$
\phi(v)-\phi(m_0)-\phi'(m_0)(v-m_0)
=\frac{c(c-1)(v-m_0)^2}{d(m_0)^2d(v)} .
$$

Both denominators $d(\cdot)$ are at most $c$ on $[0,1]$. Taking
expectations gives

$$
U_*(a)\ge\frac1{1+(5/4)a^2}+\frac{c-1}{232c^2}.
\tag{6}
$$

We use this only up to $3$. The integral of the extra term from $b$
to $3$ is $K=(b/232)(2/3-8/15+(8/15)^3/3)$ by $t=b/a$.

## 5. Integrating the lower bounds

Fatou applied to the minimum of the two readings gives the upper bound
$\pi/2-\int_0^\infty U_*(a)\,da$ for the limiting upper shortfall. Use
the short-width estimate in the width calculation through $b$, then
(6) to $3$, then successive rows of (5). Put $F(x)=\arctan(1/x)$,
$V(x)=F(x)+x/(1+x^2)$. These are the tail integrals of $1/(1+a^2)$
and $d_{a,1}$ respectively. Denoting the table entries by $(x_i,u_i)$
in order, the integral on $[3,\infty)$ is at least

$$
F(3)-\frac{752}{10000}V(3)
+\sum_{i=2}^7\frac{u_{i-1}-u_i}{10000}V(x_i)
>\frac{30399}{100000}.
$$

For the rational inequality combine the $F(3)$ terms first. All
coefficients of $F$ are then positive. Replace each $F(x)$ by
$1/x-1/(3x^3)+1/(5x^5)-1/(7x^7)$.

With $c_0=5/4$, the three-term geometric upper bound on the previous
tail from $3$ is $H=1/(3c_0)-1/(81c_0^2)+1/(1215c_0^3)$. Combining
with the short-width and six-term bounds in §5 of the width calculation
gives

$$
\limsup_T\int_0^\infty [U_Q-U_{P_T}]_+\,da
<\frac{1632+5586}{10000}-\frac{662566853}{1453326336}
+H-\frac{30399}{100000}-K<\frac{22}{100}.
$$

## 6. What remains open

The missing arithmetic input is the lower bound in (2). It requires
information about **which** pairs contain an intervening label, as well
as the adjacent majorant error. The prime calibration of a given pair
cancels the chosen prime ratio. Averaging such calibrations does not
supply this information. I have no additional estimate from GRH for
this ordered statistic.

The randomly shifted half-lattice process of
[Lagarias and Rodgers, Theorem 4.7](https://arxiv.org/pdf/1905.12123#page=9)
explains the limitation of this particular approach. For the tests above
its reduced Palm pair sums agree with the continuous sine process by
periodization at spacing $1/2$, since the product with $1-S^2$ has
Fourier support in $[-2,2]$ and vanishes in transform at both endpoints.
See §7 of the width calculation. Yet its next gap has an atom at $1/2$
of mass $(1-4/\pi^2)/2$. Its mean gap is one and the sine gap is diffuse.
The area and inversion criteria force a strictly positive shortfall for
that process. This is a limitation of the pair data used here. It says
nothing about whether the actual zeros can realize that process under GRH.

### Verification scope

* [PrimeParetoInterior](Analysis/PrimeParetoInterior.lean) defines the
  finite statistics using the actual dyadic labels and proves the exact
  split and (2) with the pair limit supplied as a hypothesis.
* [PrimeParetoPacking](Analysis/PrimeParetoPacking.lean) proves the
  blend identity, its sharp coefficient, the span and weighted cutoff
  inequalities, finite reading bound, change-of-width remainder and
  rational table and final arithmetic.
* Montgomery's theorem, its use for the pair limits, the sine–Palm
  expectations, the shifted sinc estimate and the integrated $0.220$
  bound are paper arguments. No Lean theorem here asserts the desired
  comparison or unconditional convergence of the gaps.
