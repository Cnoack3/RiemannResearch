# Reduced zeta and ordinary Dirichlet series

Source for the question and the real-axis formula is the user-provided
*The squarefree xi product and the multiplicity deficit*, §7, equation (14).
The results here treat classical RH as an explicit hypothesis. They need
neither GRH nor ERH.

## Analytic construction under RH

[ReducedZeta](Analysis/ReducedZeta.lean) uses distinct nontrivial zeros of
both signs, $e_\gamma=m_\gamma-1$, $q=s-1/2$ and the principal logarithm.
For $\Re s>1$ put

$$
 U(s)=\tfrac12\sum_\gamma e_\gamma
   [\log(q^2+\gamma^2)-\log(1/4+\gamma^2)],\qquad
 Z(s)=\zeta(s)\exp(-U(s)),\qquad D(s)=-Z'(s)/Z(s).
$$

This normalizes the removed product at $s=1$. Compared with the note,
$Z$ is multiplied by a constant, so $D$ is unchanged. The Lean definitions
are total functions. The analytic identities here use only the stated domain.

The theorem `logExtra_series` proves summability and differentiability by a
summable bound for the derivatives on an exhaustion by convex domains
containing $1$. The logarithm of each normalized factor vanishes at $1$.
Theorems `logDeriv_eq` and `real_axis` give

$$
 D(s)=-\zeta'(s)/\zeta(s)+\sum_\gamma e_\gamma\,q/(q^2+\gamma^2),\qquad
 D(x)=-\zeta'(x)/\zeta(x)+[F(q)-M(q)]/q\quad (x>1,\ q=x-1/2).
$$

The theorem `prime_and_excess` proves absolute convergence of both sums. Only the first term has a known ordinary
Dirichlet expansion. Filtering the von Mangoldt function to squarefree
integers would remove the higher prime powers even in the simple case.

## Conditional research reduction

[ReducedDirichlet](Analysis/ReducedDirichlet.lean) takes $a_1=0$, allows
complex coefficients, and writes $A(s)=\sum_{j\ge2}a_j j^{-s}$ with
$B_b=\sum_{j\ge2}|a_j|j^{-b}<\infty$. For integers $n\ge2$, $0\le b\le n$ put

$$
 q=n-1/2,\qquad C=q\big(2^{b-n} B_b+|D(n)-A(n)|\big).
$$

The bound $|A(n)|\le 2^{b-n}B_b$ is optimal for a term at $j=2$.
The nonnegative real prime term and the triangle inequality imply
$F(q)-M(q)\le C$. A repeated zero at height $y>0$ and its conjugate imply

$$
 C\ \ge\ \frac{2q^2}{q^2+y^2},\qquad q^2(2-C)\le 2y^2.
$$

The Lean theorems `norm_le_cost`, `charge_lower` and `obstruction` prove
these bounds. In particular, an approximation giving $q^2(2-C)>2T^2$
excludes every multiple zero through height $T$.

Theorems `representable_iff_simple` and `approximation_iff_series` give
the equivalence under RH of the following three statements.

1. $D$ has an ordinary absolutely convergent series supported on $j\ge2$
   in a right half-plane.
2. $q^2(2-C)$ is unbounded above over the admissible approximations. All
   coefficients and $b$ may change with $n$.
3. Every nontrivial zero of the actual zeta function has order one.

In the first statement an integer abscissa can always be chosen farther
right. A fixed exact series gives $C\to0$ along the integers. In the
opposite direction `canonical_series` recovers the von Mangoldt coefficients
on the entire half-plane $\Re s>1$ given simplicity.

**Open.** Produce the series or the stated approximation bound independently.
Allowing moving coefficients alone does not solve the problem. By `minimum_charge`, taking the
zero approximant already gives $C=q|D(n)|$, the minimum possible by the
triangle inequality. A useful construction must bound that quantity without
assuming control of the multiple zeros.

## A one-sided estimate on a single line

[ReducedVerticalLine](Analysis/ReducedVerticalLine.lean) proves
`multiple_peak` and `series_iff_line`. The latter gives

$$
 \text{Representable}\quad\Longleftrightarrow\quad
 \forall t\in\mathbb R,\quad\Re D(10+it)\le1/20.
$$

The existing estimate `primeTen_le_one_thousandth` bounds the absolute
sum of the von Mangoldt series throughout this line by $1/1000$. Every
excess term has nonnegative real part, since its kernel splits into half
the sum of two reciprocal factors with real part of the denominator $19/2$.
At the ordinate of a repeated zero, just one of these half-terms contributes
at least $1/19$. Thus a repeat forces $\Re D(10+i\gamma)\ge1/19-1/1000$,
strictly above $1/20$. Simplicity gives $|D(10+it)|\le1/1000$ everywhere.

The theorem `series_iff_samples` uses a fixed grid with a tighter bound.

$$
 \text{Representable}\quad\Longleftrightarrow\quad
 \forall k\in\mathbb Z,\quad\Re D(10+90ki)\le1/1000.
$$

If $\gamma$ is repeated, select $k=\lfloor\gamma/90+1/2\rfloor$.
The nearest sample satisfies $|90k-\gamma|\le45$, so a single half-term
of the correction has real part at least

$$
 \frac{19/2}{2((19/2)^2+45^2)}=\frac{19}{8461}>\frac{2}{1000}.
$$

This survives any possible cancellation from the prime term. The grid
in the statement is infinite and chosen without knowing any zeros.

**Open.** Obtain the one-sided bound at all these heights from an
independent estimate. An upper bound for the ordinary zeta term controls
only one of the two sums.

## Paper argument for series with an arbitrary constant term

This section is **not formalized**. It uses a translated Fejér kernel to
eliminate a possible constant as well. Put $a=\log 2$. For $\sigma>1/2$
and $s=1/2+\sigma+it$ define

$$
 h_\sigma(t)=\frac{a}{2\pi}
   \left(\frac{\sin(a(t-i\sigma)/2)}{a(t-i\sigma)/2}\right)^2.
$$

For angular Fourier frequencies its transform is
$e^{\sigma u}(1-|u|/a)_+$. This follows by squaring
$\int_{-a/2}^{a/2}e^{iu(t-i\sigma)}\,du$ with normalization $1/(2\pi a)$.
Plancherel gives $\|h_\sigma\|_1=\sinh(a\sigma)/(a\sigma)$. Thus integrating
any ordinary Dirichlet polynomial on the line against $h_\sigma(t-y)$
gives just its constant term, independently of $y$. The same holds for
an absolutely convergent ordinary series there. In particular the
von Mangoldt part of $D$ integrates to zero.

For a zero ordinate $\gamma$, the Laplace representation of
$1/(\sigma+i(t-\gamma))$ gives the integral against $h_\sigma(t-y)$
as $\int_0^a(1-u/a)e^{i(\gamma-y)u}\,du$. Taking real parts gives
$k(\gamma-y)$, with $k(v)=(1-\cos(av))/(av^2)$ for $v\ne0$ and $k(0)=a/2$.
After pairing opposite ordinates, the formula for $D$ therefore yields

$$
 I(y):=\Re\int_{\mathbb R} h_\sigma(t-y)D(1/2+\sigma+it)\,dt
     =\sum_\gamma e_\gamma k(\gamma-y).
$$

For the exchange, the two fractions at opposite ordinates combine to
$2(\sigma+it)/((\sigma+it)^2+\gamma^2)$. At $|\gamma|>2(|t|+\sigma+1)$
the summed absolute value of these pairs is $O_\sigma(\log(2+|t|))$
by the zero count. On the remaining finite range, sum the individual
moduli by unit intervals around $t$, using $O(\log(2+|t|))$ zeros with
multiplicity per such interval and the harmonic sum. This costs
$O_\sigma(\log^2(2+|t|))$, integrable against the shifted kernel's
$O_{\sigma,y}((1+|t|)^{-2})$ tail.

The classical identity from the full xi product gives
$\sum_{\gamma>0}m_\gamma/(\gamma^2+1/4)=(2+\gamma_E-\log(4\pi))/2<.0235$.
Consequently $\sum_{\gamma>0}e_\gamma/\gamma^2<.0235/(1-.0235/4)<.024$.
This uses no finite verification of simplicity. Hence $I(0)\le .096/a$,
while a repeat at $y$ implies $I(y)\ge a/2$. The readings cannot be constant.
More precisely, for every ordinary Dirichlet polynomial $P$ a repeat forces

$$
 \sup_{t\in\mathbb R}|D(1/2+\sigma+it)-P(1/2+\sigma+it)|
 \ \ge\ \frac{a/2-.096/a}{2\|h_\sigma\|_1}.
$$

At $\sigma=1$ the right side is $(a^2-.192)/3>.096$. Thus even
**one** polynomial with uniform error at most $.096$ on $\Re s=3/2$
would suffice. Conversely, for simple zeros the partial sums of the
von Mangoldt series approximate uniformly there. The conclusion for an
arbitrary right half-plane follows by taking $\sigma$ sufficiently large.

**Open.** Establish a uniform approximation on that infinite vertical
line independently of simplicity, or show that $I(y)$ is constant.
Agreement on a bounded segment does not give the uniform estimate.
