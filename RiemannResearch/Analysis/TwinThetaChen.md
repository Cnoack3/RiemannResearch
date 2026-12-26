# A centered arithmetic correlation for five stationary theta moments

[Lean source](TwinThetaChen.lean) · [Original filter](TwinThetaPowers.md) · [Farey framework](TwinRoughArc.md)

## Result

There is an unconditionally positive comparison for the actual restricted
prime masks. The unknown signed term can be taken to have zero continuous
density on every fixed reduced progression. For $H=\lfloor X^{3/4}\rfloor$
the original sign has an exact expression using this term. Under Dirichlet
GRH the remaining upper estimate can be localized to one averaged binary
detail, or to a band of Farey denominators around $\sqrt X$.

The positivity of the original sum on arbitrarily large windows is **open**.
The finite identities and implications are in Lean. The sieve theorem,
distribution estimates and the Farey localization below are analytic
arguments. No Hardy–Littlewood estimate is used.

## 1. Keep the two prime masks

Fix $Q=18480$, a prime $d\equiv9239\bmod Q$ and $\chi_d$ the Legendre
symbol. Write $I=(X,2X]\cap\mathbb N$, $L=\log X$, $T=X/L^2$ and

$$
m(y)=1_{\{y\equiv1\bmod Q,\ \chi_d(y)=-1\}},\qquad
v(y)=m(y)1_{\mathbb P}(y).
$$

The desired restricted count is $C=\sum_{p\in I,\ p\ {\rm prime}}v(p+2)$.
For $y>1$ let $\Omega(y)$ count prime factors with multiplicity, $P^-(y)$
be the least prime factor and $\lambda(y)=(-1)^{\Omega(y)}$.
Use the following two functions on the upper coordinate,

$$
\begin{aligned}
U(y)&=m(y)1_{\{\Omega(y)\in\{1,2\},\ P^-(y)^8\ge y\}},\\
W_b(y)&=U(y)\frac{(1-b)+(1+b)\lambda(y)}2,\qquad b=\log7.
\end{aligned}
$$

Thus $W_b$ is $1$ on the selected semiprimes and $-b$ on the selected
primes. On all positive labels in the window the identity is

$$
U-W_b=(1+b)v.
$$

In particular this identity applies on unequal labels too. Define

$$
A=\sum_{p\in I,\ p\ {\rm prime}}U(p+2),\qquad
Z=\sum_{p\in I,\ p\ {\rm prime}}W_b(p+2).
$$

The exact comparison is

$$
\boxed{Z=A-(1+\log7)C.} \tag{1}
$$

### An unconditional positive reference

Take the progression $a\equiv-1\bmod Q$, $a\equiv-3\bmod d$ by CRT.
Both $a$ and $a+2$ are units modulo $Qd$. Since $d\equiv3\bmod4$,
$\chi_d(a+2)=\chi_d(-1)=-1$. Apply
[Lewulis, Theorem 1.3](https://arxiv.org/pdf/1601.02873)
([Acta Arithmetica 182 (2018), 301–310](https://doi.org/10.4064/aa8417-1-2017))
at $x=2X$ and modulus $Qd$, eventually below every fixed positive power
of $\log x$. Its upper neighbor has at most two prime factors and every
such factor is at least $(2X)^{1/8}\ge(p+2)^{1/8}$ in the theorem's range.
The weighted lower bound is $\gg_d X/L$. Removing the left endpoint and
proper prime powers costs $O(\sqrt X L^2)$. Dividing by the maximal
logarithmic prime weight proves

$$
A\ge c_d T\qquad(X\ge X_d),\qquad c_d>0. \tag{2}
$$

One may take any fixed positive $c_d$ small enough for (2).
We do not use a numerical lower bound for it. The comparison is on
actual primes on the left and uses one admissible progression of the
original right mask. In particular it does not require a theorem about
all residue classes averaged together.

## 2. Exact stationary readout

Let $t=\pi/\log2$, $\eta=\tfrac12(t(H+1)/(X+1))^2$, $D=16-\eta^4$,
$x_{ij}=\log((j+2)/(i+2))$ and $F(x)=(1+\cos(tx))^4-\eta^4$.
For a function $f$ on the upper label define

$$
S_B(f)=\sum_{\substack{i,j\in I,\ i\ {\rm prime}\\B\mid i-j}}
f(j+2)F(x_{ij}).
$$

Each term has one common partner unit. The five harmonic coefficients
in increasing order are $(35/8-\eta^4,7,7/2,1,1/8)$.
By linearity before any averaging,

$$
J_B-K_B=(1+\log7)S_B(v),\qquad J_B=S_B(U),\quad K_B=S_B(W_b). \tag{3}
$$

For $X<2B$ and $X\le B+H$ at most $2H$ ordered unequal pairs survive.
For these, the displacement from $\log2$ of the absolute angle is at most
$(H+1)/(X+1)$, so $-\eta^4\le F\le0$. The diagonal is exactly $D$. Thus

$$
\begin{aligned}
J_B &= DA-E_U,& 0\le E_U&\le 2H\eta^4,\\
S_B(v)&=DC-E_v,& 0\le E_v&\le 2H\eta^4,\\
K_B&=DZ-E_W,& |E_W|&\le 2H\eta^4\max(1,\log7).
\end{aligned}
$$

The signed errors satisfy $E_U-E_W=(1+\log7)E_v$. In Lean,
`prime_pairs` identifies the original fibre, `stationary_five`
expands each reading, `centered_exact` proves (3), `reference_bounds`
bounds the enlarged positive reference and `strict_iff_gap` proves the
strict comparison under the explicit cost test.

For $H=\lfloor X^{3/4}\rfloor$ the absolute errors are $O(X^{-5/4})$.
In particular $J_B\gg_d T$ unconditionally for every such large window.
For all sufficiently large $X$ one gets the separated alternatives

$$
C=0\implies 0\le K_B-J_B\le (1+\log7)2H\eta^4,\qquad
C\ge1\implies J_B-K_B\ge(1+\log7)(D-2H\eta^4).
$$

The second difference is eventually greater than $8(1+\log7)$.
This preserves single-hit resolution. An upper bound $Z\le o(T)$ along
a cofinal sequence would be stronger, yielding $\gg_d T$ hits there.
A weaker sufficient condition is $\liminf Z/T<c_d$.

## 3. Why the centering is exactly $\log7$

For any fixed modulus $h$, reduced class $a$, and any interval $J$ in
$[X,2X+2]$, put $w=1_{\{\Omega=2,\ (P^-)^8\ge y\}}-b1_{\mathbb P}$,
where the argument in both indicators is $y$. Under Dirichlet GRH,

$$
\sum_{y\in J,\ y\equiv a\bmod h} w(y)\ll_h X^{15/16}L^2. \tag{4}
$$

Indeed write $y=rs$ with primes $r\le s\le r^7$, counting each square once.
For fixed $r$ with $(r,h)=1$, count $s\equiv a/r\bmod h$ by the
progression prime number theorem
([Lee, Corollary 1.1 (2)](https://arxiv.org/pdf/2301.13457)).
The error summed over $r\le\sqrt{2X+2}$ is
$O_h(\sum_{r\ll\sqrt X}(X/r)^{1/2}L)=O_h(X^{3/4}L)$.
On replacing $s$ by its density, set $y=rs$ and interchange sum and
integral. The main term is

$$
\frac1{\varphi(h)}\int_J
\sum_{y^{1/8}\le r\le\sqrt y,\ r\ {\rm prime}}
\frac{dy}{r\log(y/r)}.
$$

All relevant $r$ exceed the prime divisors of a fixed $h$ eventually.
By partial summation of the prime number theorem on RH, the inner
sum differs from the continuous integral below by
$O(X^{-1/16}L)$, since the weight and its derivative are
$O(1/(rL))$ and $O(1/(r^2L))$. The integral is exact,

$$
\int_{y^{1/8}}^{\sqrt y}\frac{dr}{r\log r\log(y/r)}
=\frac1{\log y}\int_{1/8}^{1/2}\frac{du}{u(1-u)}
=\frac{\log 7}{\log y}.
$$

This cancels the full continuous prime term, including its varying
logarithm. This is why the cutoff in the new row is relative to $y$.
Summing (4) over the allowed classes modulo $Qd$ also bounds every
interval sum of $W_b$. The same fixed-modulus argument with classical
prime number theorem errors gives $O_{h,N}(X/L^N)$ for each fixed $N$
without GRH.

## 4. A single binary detail

Let $\mathcal R=\{R>0:Q\mid R,\ X-H<2R<X\}$, averaging uniformly over
these integers. Write

$$
\Delta_R=2S_{2R}(W_b)-S_R(W_b),\qquad
B_R=S_R(W_b)-S_{2R}(W_b).
$$

Thus $\Delta_R$ assigns a plus sign to every even multiple of $R$
and a minus sign to every odd multiple. Here $B_R$ is a sum on the
two nonzero shifts $\pm R$ only, since $3R>X$ eventually.
`detail_identity` is the exact identity

$$
J_{2R}-\Delta_R-B_R=(1+\log7)S_{2R}(v).
$$

`twin_of_detail` gives a finite sufficient estimate using the lower
reference from Section 2. For $H=\lfloor X^{3/4}\rfloor$ and $X$ large,
the exact one-hit condition is

$$
\mathbb E_R\Delta_R < \mathbb E_R J_{2R}-\mathbb E_R B_R.
$$

Under Dirichlet GRH the off-diagonal term can be eliminated at the
density scale with an explicit error,

$$
\mathbb E_R B_R\ll_d X^{15/16}L^2+X^{3/2}L/H,\qquad
\mathbb E_R\Delta_R=D Z+O_d(X^{15/16}L^2). \tag{5}
$$

To prove this, fix the right index $j$ with $m(j+2)=1$, so
$j\equiv-1\bmod Q$. For each choice of sign the left primes
$i=j\pm R\in I$ range over one interval in this progression. Replace
their sum by the integral against $di/(\varphi(Q)\log i)$.
The error per $j$ is $O_Q(\sqrt X L)$ by partial summation because
the kernel is bounded and its derivative in $i$ is $O(1/X)$.
Summing over $j$ and dividing by $|\mathcal R|\asymp H$ gives the
second error in (5). For the integral substitute $i=j\pm r$. For
each real $r$ in the prescribed range, the remaining interval sum over
$j$ has weights $F(x_{j\pm r,j})/\log(j\pm r)$ of bounded supremum and
bounded variation uniformly in $r$. Apply (4) by partial summation,
integrate over $r$ and divide by $|\mathcal R|$. This proves (5).
For the single-hit condition one must keep the exact sibling sum.

It follows that the following upper estimate alone would imply
$\gg_d T$ restricted twins on an unbounded sequence of windows,

$$
\boxed{\liminf_{X\to\infty}T^{-1}\mathbb E_R\Delta_R<16c_d.} \tag{6}
$$

In particular a nonpositive liminf suffices. The remaining estimate
concerns the actual signed products on a single binary split.

## 5. Which Fourier frequencies can still contribute?

Write $e(u)=\exp(2\pi i u)$, and define

$$
P(\alpha)=\sum_{p\in I,\ p\ {\rm prime}}e(p\alpha),\qquad
G(\alpha)=\sum_{y\in I+2}W_b(y)e(y\alpha).
$$

By orthogonality, with the **positive** translation by two,

$$
Z=\Re\int_0^1 e(2\alpha)P(\alpha)\overline{G(\alpha)}\,d\alpha.
$$

`fourier_diagonal` and `fourier_exact` prove this equality and (1).
`twins_of_fourier` is the unbounded-window implication.
We now localize the integral under RH and Dirichlet GRH, using the
[rough Farey dissection](TwinRoughArc.md) with a different signed row.
All quantities below use the actual primes.

Let $N=\lfloor\sqrt X\rfloor$, $R_0=\lfloor\sqrt X L^{60}\rfloor$.
Use the periodic Farey sequence of order $R_0$ with cells separated by
mediants of neighbors. Write $w(a,q)$ for the length of the cell of
the reduced fraction $a/q$. If its neighbor denominators are $q_\pm$,
then $w(a,q)=\sum_\pm 1/(q(q+q_\pm))$ by the neighbor determinant.
Define

$$
\mathcal D_X=\Re\sum_{N<q\le R_0}\ \sum_{a\bmod q}^{*}
 w(a,q)e(2a/q)P(a/q)\overline{G(a/q)}.
$$

The localization is

$$
\boxed{Z=\mathcal D_X+o(T).} \tag{7}
$$

In particular $\liminf\mathcal D_X/T<c_d$ suffices. No estimate of
absolute value $o(T)$ on this band is asserted.

### 5.1. A uniform prefix estimate

For $h\le Qd\sqrt X$, a reduced class $a$ and any interval $J$ as in (4),

$$
\left|\sum_{y\in J,\ y\equiv a\bmod h}w(y)\right|
\ll_d L^{20}\left(\sqrt X+\frac{X^{15/16}}{\varphi(h)}\right). \tag{8}
$$

We give the details because the factor $1/\varphi(h)$ on the second
term matters. Use multiplicative characters modulo $h$. The principal
character costs $O(X^{15/16}L^2)$ by (4) for modulus one, plus
$O(X^{7/8}L)$ for semiprimes sharing a factor with $h$.
Indeed each shared prime is $\ge X^{1/8}$ and there are $O(L)$ possible
prime divisors of $h$. Only this principal contribution is divided by
$\varphi(h)$ in the bound.

For a nonprincipal character and $X^{1/8}/2\le Y\le 3X$, we use

$$
\sum_{Y<p\le Y'}\chi(p)p^{iu}\ll\sqrt Y L^4
\quad(Y\le Y'\le 2Y,\ |u|\le X^{30}). \tag{9}
$$

Here are analytic details of the GRH estimate. On $\Re s\ge1/2+1/L$,
$|\Im s|\le X^{40}$, a branch of $\log L(s,\chi)$ fixed by the Euler
product satisfies $O(L^2)$. On a disk about $2+i\Im s$ of radius
$3/2-1/(4L)$ nonvanishing follows from GRH, and partial summation of
the periodic character gives a polynomial upper bound on $|L|$.
Borel–Carathéodory on radius $3/2-1/(2L)$ and then Cauchy's estimate
give $|L'/L|\ll L^3$ on the smaller strip. To the right of 2 use
absolute convergence. The principal zeta version removes the pole
using $(s-1)\zeta(s)/(s+1)$ before the disk argument.
Apply truncated Perron to $-L'/L(s-iu,\chi)$ on the line 2 up to
height $X^{35}$ with half-integer cutoffs. The error is negligible
by the bound $\min(1,(X^{35}|\log(y/n)|)^{-1})$ at such a cutoff $y$.
Moving to $1/2+1/L$ gives $O(\sqrt Y L^4)$ since the vertical kernel
costs $O(L)$, and the horizontal sides cost $O(Y^2 L^3/X^{35})$.
Removing proper powers and dividing by $\log p$ by partial summation
proves (9). The same argument works for induced characters.

To use (9) twice, separate the dyadic boxes $r\asymp Y_1$, $s\asymp Y_2$
with $Y_1Y_2\asymp X$ meeting the region
$r\le s$, $s\le r^7$, $rs\in J$, with $r,s$ prime. These are three interval
tests on $\log r-\log s$, $\log s-7\log r$, $\log r+\log s$.
For the first two upper boundaries use $\log(1+X^{-3})$ in place of zero.
This keeps equality and excludes the next possible larger ratio, which
differs from one by at least $1/(3X)$ whenever it exceeds one.
Use half-integers at the product cut. Every discrete argument is now
at distance $\gg X^{-3}$ from a boundary. On a circle of period $100L$,
extend each test as an interval indicator with any unused endpoint outside
the range of the arguments. Convolve with the probability box of radius
$X^{-6}$. The values at the arguments are unchanged. The coefficient
of index $j\ne0$ has size
$O(|j|^{-1}\min(1,L X^6/|j|))$ by integrating both boxes.
Truncation at $X^{20}$ therefore costs $O(LX^{-14})$ uniformly and
the retained coefficient norm is $O(L)$. Each product of three
harmonics separates as $r^{iu}s^{iv}$ with $|u|,|v|\le X^{30}$.
Apply (9) to both factors. The result over all boxes is
$O(\sqrt X L^{13})$, using two factors $L^4$, three coefficient
norms and at most $O(L^2)$ boxes. Squares are counted once.
Orthogonality proves (8).

### 5.2. Low denominators

On $|\beta|\le\delta_q=1/(qR_0)$, $q\le N$, set
$V(\beta)=\int_X^{2X} e(\beta u)\,du/\log u$. Write

$$
P(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V(\beta)+E_q(a,\beta).
$$

We use the estimate

$$
\sum_{a\bmod q}^{*}|E_q(a,\beta)|^2
\ll q X(1+X|\beta|)L^{20}. \tag{10}
$$

For clarity, the character estimate underlying (10) is
$O(\sqrt X\sqrt{1+X|\beta|}\,L^{10})$ for each prime sum twisted by
$\chi$ on $I$, subtracting $V$ for the principal character.
To see it, smooth each sharp endpoint over length $1/4$ outside the
integer points (or change $O(1)$ terms), multiply by $e(\beta u)$,
and use Mellin inversion against $-L'/L(s,\chi)$.
On $\sigma=1/2+1/L$, for $|t|\le 20(1+X|\beta|)$ the Mellin transform
has integral of absolute value $\ll X^\sigma\sqrt{1+X|\beta|}$
by Plancherel in $\log u$ and Cauchy–Schwarz. For larger $|t|\le X^{10}$
integration by parts against $t\log u+2\pi\beta u$ gives
$O(X^\sigma/|t|)$ pointwise since the amplitude on the log scale has
total variation $O(X^\sigma)$ and the phase derivative has size
$\gg |t|$. Two integrations using $t\log u$ alone give
$O(X^{\sigma+2}/t^2)$ for the initial tails and horizontal sides
up to $\sigma=2$. Shift as in (9), with the principal pole giving
the ordinary integral. Remove prime powers and use partial summation
on subintervals to remove $\log p$. Character orthogonality in the
numerator $a$, and the bound $\sqrt q$ for Gauss sums at unit frequencies,
give (10). Primes in $I$ are all units modulo $q$.

The enlarged symmetric arcs are disjoint since $2N<R_0$ eventually.
Integrating (10) and summing costs at most

$$
O\left(L^{20}(XN/R_0+X^2\log(2N)/R_0^2)\right)=O(XL^{-40}).
$$

Cauchy–Schwarz and $\|G\|_2\ll\sqrt X$ dispose of this error at $o(T)$.
Each true half-width differs from $\delta_q$ by at most $1/R_0^2$.
The squared mass of the principal approximation on the added slivers
is $O((X^2/R_0^2)\sum_{q\le N}1/\varphi(q))$, again negligible
after Cauchy–Schwarz. Thus one may integrate the principal part over
the symmetric arcs before estimating the second factor.

Sum first over reduced numerators. The result at modulus $q$ is

$$
\frac{\mu(q)}{\varphi(q)}
\sum_{y\in I+2} W_b(y)c_q(2-y)G_q(y),\quad
G_q(y)=\int_{-\delta_q}^{\delta_q}V(\beta)e((2-y)\beta)\,d\beta,
$$

where $c_q(k)=\sum_{h\mid(q,k)}h\mu(q/h)$ by Möbius inversion.
This handles nonunits in the right sum without discarding them.
The weight satisfies

$$
\|G_q\|_\infty+\operatorname{Var}_{I+2}G_q
\ll \min(1,X\delta_q)=:m_q.
$$

Indeed the integral is a convolution with
$\sin(2\pi\delta_q u)/(\pi u)$ on $|u|\le X$. The kernel there has
integral of absolute value $O(\min(X\delta_q,1+\log(1+X\delta_q)))$.
The compactly supported density $1_{[X,2X]}/\log u$ has both sup norm
and total variation $O(1/L)$, so the assertion follows by translating
the density under the convolution. This also bounds the endpoint jumps.

Only odd $h$ can contribute to $y\equiv2\bmod h$ because $y$ is odd.
For odd $h$ combine this congruence and the fixed allowed classes modulo
$Qd$ by CRT. The resulting classes, when compatible, are reduced and
their modulus is a multiple of $h$ at most $Qdh$. Estimate (8) and
partial summation now bound the summed principal contribution by

$$
\ll_d L^{20}\sum_{q\le N}\frac{m_q}{\varphi(q)}
 \sum_{h\mid q}h\left(\sqrt X+\frac{X^{15/16}}{\varphi(h)}\right)
\ll_d L^{26}\left(\frac{X^{3/2}}{R_0}+X^{15/16}\right)=o(T).
$$

For the last inequality use $q/\varphi(q)\ll\log(2q)$,
$\sum_{h\mid q}h\le q\tau(q)$, $m_q\le X/(qR_0)$ for the first term,
$m_q\le1$ for the second, and $\sum_{q\le N}\tau(q)/q\ll L^2$.
This proves the small-denominator estimate.

### 5.3. Replacing the remaining integrals by signed samples

On the cells with $q>N$, the maximum length is at most $2/(NR_0)$.
For $F_1(\alpha)=e(2\alpha)P(\alpha)\overline{G(\alpha)}$, the total
sampling error is bounded by this length times $\int_0^1|F_1'|$.
Parseval gives $\|P\|_2+\|G\|_2\ll\sqrt X$ and
$\|P'\|_2+\|G'\|_2\ll X^{3/2}$. Thus the cost is $O(X^2/(NR_0))=o(T)$.
This proves (7), preserving the actual cell lengths and signs.

## 6. What remains

Equations (1), (2) and (7) give the concrete implication

$$
\boxed{\liminf_{X\to\infty}\frac{(\log X)^2}{X}\mathcal D_X\le0
\quad\Longrightarrow\quad C\gg_d X/(\log X)^2
\text{ along an unbounded sequence}.}
$$

For example, along any sufficiently large subsequence with
$\mathcal D_X/T\le c_d/4$ and with the error in (7) at most $c_dT/4$,
one has $C\ge c_dT/(2(1+\log7))$. Conversely if the restricted count
eventually vanishes then $\mathcal D_X/T\ge c_d-o(1)$ and
$\mathbb E_R\Delta_R/T\ge16c_d-o(1)$. Neither of the needed signed
upper bounds follows from the estimates proved here. They are sufficient
positive-density tests. For infinitude alone, the comparison with the
exact, window-dependent $A$ in (1) retains the weaker single-hit target.
