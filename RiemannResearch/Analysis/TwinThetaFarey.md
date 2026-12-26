# What the remaining Farey sign requires

[Formal statements](TwinThetaFarey.lean) · [Centered Chen identity and the band](TwinThetaChen.md)

**Open.** The inequality $\liminf \mathcal D_X/T\le0$ at the fixed
translation two has not been established. We obtain two-sided bounds
of order $T$, a quantitative necessary and sufficient condition on
the composition of the Chen count, and cancellation for almost all
translations. The analytic arguments use RH and Dirichlet GRH.
The final section specifies the Lean boundary.

## 1. Normalization and the strength of the sign

Use integer $X\to\infty$, $L=\log X$, $T=X/L^2$, $I=(X,2X]$,
$Q=18480$, $d$ a fixed prime congruent to $9239\bmod Q$,
$M=Qd$ and $b=\log 7$. Write $m(y)=1_{\{y\equiv1\bmod Q,\ \chi_d(y)=-1\}}$,
where $\chi_d$ is the Legendre symbol. For $y>1$ let

$$
U(y)=m(y)1_{\{\Omega(y)\le2,\ (P^-(y))^8\ge y\}},\qquad
W(y)=U(y)-(1+b)m(y)1_{\mathbb P}(y).
$$

Here $\Omega$ counts prime factors with repetition and $P^-$ is the
least prime factor. Put
$A=\sum_{p\in I}U(p+2)$, $C=\sum_{p\in I}m(p+2)1_{\mathbb P}(p+2)$,
where $p$ denotes a prime. Put $Z=\sum_{p\in I}W(p+2)$.
The exact identity is $Z=A-(1+b)C$.

Let $e(t)=\exp(2\pi i t)$,
$P(\alpha)=\sum_{p\in I} e(p\alpha)$,
$G(\alpha)=\sum_{y\in I+2}W(y)e(y\alpha)$.
Set $N=\lfloor\sqrt X\rfloor$, $R=\lfloor\sqrt X L^{60}\rfloor$.
For the periodic Farey cells of order $R$ cut at the mediants with
the neighbors of $a/q$, let $w(a,q)$ be the true cell length. Define

$$
D_X(h)=\Re\sum_{N<q\le R}\ \sum_{a\bmod q}^{*}
 w(a,q)e(ha/q)P(a/q)\overline{G(a/q)},\qquad
\mathcal D_X=D_X(2).
$$

The star restricts to reduced fractions. By Sections 5.1–5.3 of the
[previous paper argument](TwinThetaChen.md), $\mathcal D_X=Z+o(T)$.
In particular the arithmetic error from the low cells must still be
estimated even with exact quadrature on the high cells.

There are $(d-1)/2$ allowed residue classes of $y\bmod M$. Both $y$
and $y-2$ are units in each of them because $\chi_d(2)=1$ for
$d\equiv7\bmod8$. Define

$$
\delta=\frac{d-1}{2\varphi(M)}=\frac{1}{2\varphi(Q)},\qquad
\mathfrak S=\delta\frac{M}{\varphi(M)}
  \prod_{\ell\nmid M}\left(1-\frac1{(\ell-1)^2}\right)>0
$$

with $\ell$ prime. We will show

$$
\frac15\mathfrak S<\liminf\frac A T
\le\limsup\frac A T\le U_4\mathfrak S,\qquad
U_4=4\left(1+\int_1^2\frac{\log v}{1+v}\,dv\right)<5,
\qquad \limsup\frac C T\le4\mathfrak S. \tag{1}
$$

It follows at once that

$$
-4b\mathfrak S\le\liminf\frac{\mathcal D_X}{T}
\le\limsup\frac{\mathcal D_X}{T}\le U_4\mathfrak S.
\tag{2}
$$

Indeed $0\le C\le A$, so $-bC\le Z\le A$. More precisely,

$$
\boxed{\liminf\frac{\mathcal D_X}{T}\le0
\quad\Longleftrightarrow\quad
\limsup\frac{C}{A}\ge\frac1{1+\log7}.} \tag{3}
$$

To prove (3), use $\mathcal D_X/T=(A/T)(1-(1+b)C/A)+o(1)$.
A fixed shortfall in the limiting upper fraction forces a strictly
positive lower limit by (1). Conversely on a subsequence approaching
or exceeding the fraction, boundedness of $A/T$ gives the required
nonpositive lower limit. Thus the proposed sign would imply

$$
\limsup\frac{C}{T}\ge\frac{\mathfrak S}{5(1+\log7)}.
$$

In fact a strict upper estimate $\liminf\mathcal D_X/T<\mathfrak S/5$
already suffices for a positive density along a subsequence.
The marginal ratio $1/(1+\log7)$ before conditioning on $y-2$ prime
is known from the continuous density computation. Conditioning there
is precisely the missing step.

## 2. A sieve bound for the actual comparison count

Here is a proof of (1), including a change to the usual three-factor
split. The strategy is the switching argument of
[Lewulis, Lemma 1.5 and Sections 4–6](https://arxiv.org/pdf/1601.02873).
We compute the coefficients in the normalization above. Only the qualitative
positive lower bound from his Theorem 1.3 is needed for (3).

Use $x=2X$, $a=1/8$, $z=x^a$, $\beta=7/24$ and the level
$D=\sqrt x/(\log x)^{100}$. Primes dividing $M$ are always omitted
from the sifting set. With $g(\ell)=1/(\ell-1)$ for the other primes,

$$
V(v)=\prod_{\ell<v,\ \ell\nmid M}(1-g(\ell))
\sim e^{-\gamma}\frac{\mathfrak S}{\delta\log v}.
$$

This follows by factoring out the Mertens product. For a prime base
in the allowed classes the unsifted mass is
$\delta\int_X^{2X}dt/\log t$. The count with a squarefree $h\mid p+2$,
$(h,M)=1$, has main term multiplied by $1/\varphi(h)$ by CRT.
Dirichlet GRH gives an error $O_d(\sqrt x\log^2 x)$ per modulus.
The same is true with the endpoints shortened by two. Throughout,
multiplying the remainders by $\tau(h)^2$ and summing to $D$ still gives
$o(T)$, using $\tau(h)^2\le\tau_4(h)$ and the elementary divisor sum.
Here $\tau_j$ denotes the ordered $j$-factor divisor function and
$\tau=\tau_2$.

We use the dimension-one linear sieve in the normalization of
[Matomäki and Shao, Lemma A.1](https://arxiv.org/pdf/1512.03213),
or Friedlander and Iwaniec, *Opera de Cribro*, Theorems 12.19–12.20.
The dimension condition follows from the displayed product and its
interval version. For $s=\log D/\log v$ the upper and lower factors
are $F(s),f(s)$ times $V(v)$. Their equations give

$$
sF(s)=2e^\gamma\ (1\le s\le3),\qquad
sf(s)=2e^\gamma\log(s-1)\ (2\le s\le4),
$$

and $(sF(s))'=f(s-1)$ above 3. Thus the upper sieve at $X^{1/8}$
bounds $A/T$ by $(U_4+o(1))\mathfrak S$, and at $D^{1/2}$ it bounds
$C/T$ by $(4+o(1))\mathfrak S$. The fixed auxiliary sieve tolerance may
first be taken arbitrarily small and then sent to zero after the
limiting bounds. Also
$\int_1^2\log v/(1+v)\,dv<\int_1^2(v-1)/2\,dv=1/4$.

### The lower bound

Restrict to $X<p\le 2X-2$, with $m(p+2)=1$. Let $A_1$ count these
primes with $y=p+2$ free of factors below $z$. Let $A_2$ sum over
those primes the number of distinct factors $r\in[z,x^\beta]$ of $y$
which are prime. Let $A_3$ and $A_4$ count the cases with exactly three
prime factors and respectively one and zero such small factors.
The number with any repeated prime factor is $O(x/z)$ by summing
$x/r^2$ over $r\ge z$. Since $a+3\beta=1$, four or more prime factors
with at most one small factor would force $y>x$. Hence for squarefree
rows the weight $1-\#\{r\}/2$ is nonpositive on composites with at
least three factors except for the two indicated triple cases. Deduct
their exact excesses. Since $y\le x$, every surviving prime or
semiprime is eligible for $A$. Thus

$$
 A\ge A_1-\tfrac12 A_2-\tfrac12 A_3-A_4-O(x/z). \tag{4}
$$

Equivalently count occurrences in $A_2$ and classify triples by
occurrences. Then (4) holds with no error, by the very same weight
argument applied with repetition. Changing back to distinct factors
costs $O(x/z)$ because each screened number has at most eight prime
factors with multiplicity. This connects the exact Lean inequality to
the progression count used below.

Below we give limiting lower or upper coefficients in units of
$\mathfrak S T$, suppressing $o(1)$ terms. The lower sieve at $z$ gives
$A_1\ge 4\log3$ in these units. For a fixed $r$ in $A_2$ use the
progression with $r\mid y$ and sieve the other factors to
$\min(z,(D/r)^{1/2})$ at level $D/r$. Its parameter lies in $[2,3]$,
and omission of $r$ changes the product by $1+O(1/r)$ at most.
The errors summed over $r$ have at most one extra divisor factor
at the combined modulus $rh\le D$. Partial summation over primes gives

$$
 A_2\ \le\int_a^\beta\frac{2\,du}{u(1/2-u)}
 =4\log\frac{3\beta}{1/2-\beta}.
$$

Switch the two triple sums to prime products $y=rst$ with $r\le s\le t$,
then sieve $y-2$ up to $D^{1/2}$. The unsifted continuous masses are
$\delta X/L$ times, respectively,

$$
 I(\beta)=\int_a^\beta\frac{\log((1-u-\beta)/\beta)}{u(1-u)}\,du,\qquad
 J(\beta)=\int_\beta^{1/3}\frac{\log((1-2u)/u)}{u(1-u)}\,du.
$$

Indeed fix $y$, write $u=\log r/\log x$ and $v=\log s/\log x$.
After substituting $t=y/(rs)$, the limiting measure is
$dy\,du\,dv/(Luv(1-u-v))$. The upper limit for $v$ is $(1-u)/2$,
and its lower limit is $\beta$ or $u$, respectively. The replacement
$\log y/\log x=1+O(1/L)$ changes the mass by $O(X/L^2)$ since every
exponent is bounded away from zero. The sieve upper coefficients are
therefore $4I(\beta)$ and $4J(\beta)$.

### Justification of the switched distribution

For the raw total of either product region, replace one prime measure
at a time by $du/\log u$. With two variables fixed, the third lies in
an interval, possibly empty, by the ordering, product and size tests.
All three variables are at least $x^a$. On a dyadic box with side scales
$Y_1,Y_2,Y_3$ and $Y_1Y_2Y_3\asymp x$, replacing coordinate $j$ costs
$O(xL/\sqrt{Y_j})$ by RH. Summing the boxes is power saving.
For a sieve modulus $h$ use characters modulo $Mh$ on the allowed
classes $y\equiv2\bmod h$. The principal term is the raw count times
$\delta/\varphi(h)$ up to $O_d(x^{1-a}L^3/\varphi(h))$ since any
prime shared with $Mh$ is at least $x^a$. The sum of these errors to
level $D$ is $o(T)$ even with divisor weights.

Each nonprincipal character on $rst$ has sum $O_d(\sqrt x L^{20})$
on either product region. To verify this use the twisted prime estimate
(9) of [the previous note](TwinThetaChen.md) on each coordinate.
Separate the tests $r\le s$, $s\le t$ and $rst\in(X+2,x]$ in logarithmic
coordinates. On a circle of period $100\log x$ each test is an interval
indicator. Shift the equality cuts by $\log(1+x^{-3})$ and use
half-integer product boundaries to preserve integer membership.
Convolution with a probability box of radius $x^{-6}$ leaves every
discrete value unchanged. Its Fourier coefficients have size
$O(|j|^{-1}\min(1,Lx^6/|j|))$ for $j\ne0$. Truncating at $x^{20}$
costs $O(Lx^{-14})$ pointwise and the retained coefficient sum in
absolute value is $O(L)$. Each separated harmonic costs
$O(\sqrt x L^{12})$ by the three twisted prime bounds. There are
$O(L^2)$ relevant dyadic boxes since the product is comparable to $x$.
This gives the claimed estimate after summing the three Fourier norms.
The fixed number of allowed classes and character orthogonality leave
this bound unchanged up to a constant depending on $d$. This proves
the stated level of distribution for the switched upper sieve.

### A symbolic positive margin

Equation (4) now gives $\liminf A/(\mathfrak S T)\ge c(\beta)$, where

$$
c(v)=4\log3-2\log\frac{3v}{1/2-v}-2I(v)-4J(v).
$$

We detail a rational lower bound. At $v=1/3$,
$c(1/3)=2(\log(3/2)-I(1/3))$. Set $r=5/7$ and $l=\log(7/2)$.
The substitution $w=(1-3u)/(1-u)$ gives

$$
 I(1/3)=\int_0^r\frac{\log((3+w)/(3-w))}{1-w}\,dw
 \le \frac23(l-r)+\frac{2(l-r-r^2/2-r^3/3)}{81(1-25/441)}
 <\frac{364}{1000}.
$$

This bounds the tail of the positive power series for
$2\operatorname{arctanh}(w/3)$ by a geometric series starting at the
cubic term. Use $l<1253/1000$ and $\log(3/2)>405/1000$.
Differentiating the two integrals gives

$$
c'(v)=-\frac1{v(1/2-v)}+
 \frac{2}{v(1-v)}\log\frac{1-a-v}{a}.
$$

For $\beta\le v\le1/3$, concavity bounds the logarithm by
$\log(14/3)-(12/7)(v-\beta)$ and $2/(v(1-v))\ge9$.
Integration gives

$$
 c(\beta)>\frac{82}{1000}+2\log(10/7)-
 2\log(14/3)\log(17/14)+\frac3{224}>\frac15.
$$

Here $\log(10/7)>3565/10000$, $\log(14/3)<1541/1000$ and
$\log(17/14)<1942/10000$. All upper logarithmic bounds follow from
$\sum_{j=0}^{10}t^j/j!<e^t$ at the indicated positive rational $t$.
Both lower bounds use the first three terms of
$2\operatorname{arctanh}((v-1)/(v+1))$ for $\log v$.
This proves (1).

## 3. Absolute values lose a logarithm

There is an obstruction to a natural Cauchy–Schwarz or absolute-value
approach to the given band. Namely,

$$
\sum_{N<q\le R}\ \sum_a^* w(a,q)|P(a/q)G(a/q)|
\ge \left(\frac{\log7}{2}+\log\frac74+o(1)\right)\frac{\delta X}{L}.
\tag{5}
$$

For the proof keep the identical samples and drop only the shift
phase $e(2\alpha)$. On the entire circle the unshifted scalar product
is $-b\delta X/L+o(X/L)$ by orthogonality and the prime number theorem.
Indeed the common labels are exactly the selected primes in the
intersection of $I$ and $I+2$.

On the low cells the proof of (10) and the sliver bound in
[TwinThetaChen.md](TwinThetaChen.md) still apply, since both use only
the absolute value of the phase. Put $V(\beta)=\int_X^{2X}e(t\beta)\,dt/\log t$.
After summing the reduced numerators the low part equals, up to $o(X/L)$,

$$
\sum_{y\in I+2}W(y)
\sum_{q\le N}\frac{\mu(q)c_q(y)}{\varphi(q)}\,G_q^0(y),\qquad
G_q^0(y)=\int_{-1/(qR)}^{1/(qR)}V(\beta)e(-y\beta)\,d\beta.
$$

This time terms sharing factors with $q$ matter. Set $K=X/(RL^4)$.
The bounded primitive of $\sin u/u$ gives $G_q^0=O(1/L)$ uniformly
by partial summation. For $q\le K$ and $y$ at distance at least
$X/L^2$ from both endpoints inside $I$, we have
$G_q^0(y)=1/L+O(L^{-2})$. In fact the sinc integral over the whole
line equals one in this normalization, and the two tails cost
$O(qRL^2/X)$ before multiplying by $1/L$. Replacing $1/\log t$ by
$1/L$ costs $O(L^{-2})$ by its variation and the bounded primitive.

For squarefree $q\le N$, $\mu(q)c_q(y)=1$ on primes $y$.
On a contributing semiprime $y=rs$, $r\le s$, the larger prime
exceeds $\sqrt X$, so the value is $1-r1_{\{r\mid q\}}$.
The elementary harmonic sum
$S(v)=\sum_{q\le v}\mu^2(q)/\varphi(q)=\log v+O(1)$ follows by
convolving $n\mapsto 1/n$ with the multiplicative function having
$g(p)=1/(p(p-1))$, $g(p^2)=-g(p)$ and $g(p^j)=0$ for $j\ge3$.
Here $\sum g=1$ and $\sum|g(n)|\log(2n)<\infty$.
Consequently for $r\ge X^{1/8}$ and $v\le N$,

$$
r\sum_{\substack{q\le v\\r\mid q}}\frac{\mu^2(q)}{\varphi(q)}
=\frac{r}{r-1}\sum_{\substack{k\le v/r\\(k,r)=1}}\frac{\mu^2(k)}{\varphi(k)}
=\log^+(v/r)+O(1).
$$

Indeed the omitted multiples in the last sum cost $O(L/r)$.
The range $K<q\le N$ therefore contributes $O(\log L/L)$ per active
label in absolute value, and the endpoint strips cost $O(X/L^2)$ in
total. There are $O(X/L)$ active labels by the fixed-modulus count.
On the interior, the resulting low coefficient is $1/2+O(\log L/L)$
on primes and $\log r/L+O(\log L/L)$ on semiprimes, since
$\log K=L/2+O(\log L)$.

The same two prime integrations as in the centering argument, now
with the bounded smooth weight $\log r/L$, give the semiprime
coefficient $\int_{1/8}^{1/2}u\,du/(u(1-u))=\log(7/4)$.
Thus the low unshifted scalar product is
$(-b/2+\log(7/4)+o(1))\delta X/L$.
Subtract it from the whole circle and apply the high-cell sampling
bound, valid also at shift zero. This gives (5) by the triangle
inequality. Together with (2), this proves that the signed sum already
exhibits at least a logarithmic saving relative to its absolute mass.
It does not determine its sign.

## 4. Cancellation for almost all translations of the same band

Under the same GRH assumptions,

$$
\#\{h\in\mathbb Z: |h|\le X,\ |D_X(h)|\ge X/L^3\}
\ll_d \sqrt X L^{25}. \tag{6}
$$

In particular most shifts even in an interval of length
$X^{1/2+\epsilon}$ inside this range satisfy the stronger absolute
estimate. This is a statement about the translated **band**, with the
upper mask unchanged. It gives no pointwise guarantee for $h=2$.

Let $\mathcal H$ be the union of the retained cells. Dirichlet
approximation gives $\alpha=a/q+\beta$ modulo one, $(a,q)=1$,
$q\le N$, $|\beta|\le1/(qN)$. On $\mathcal H$ we also have
$|\beta|\ge1/(q(R+q))$ by the low cell containing $a/q$.
The proof of estimate (10) in the previous note works up to
$|\beta|\le1/(qN)$, since the character estimate uses
$\sqrt{1+X|\beta|}$ and the integration-by-parts bounds allow this
entire range. Hence the prime error at a single numerator is at most

$$
O\big(\sqrt{qX(1+X|\beta|)}\,L^{10}\big)\ll X^{3/4}L^{10}.
$$

The principal part is $\ll 1/(\varphi(q)|\beta|)\ll R L$, which is
also $O(X^{3/4}L^{10})$ for large $X$. It follows from Bessel's
inequality for the integer frequencies that

$$
\sum_{h\in\mathbb Z}
\left|\int_{\mathcal H}e(h\alpha)P(\alpha)\overline{G(\alpha)}\,d\alpha\right|^2
\le\|P\|_{\infty,\mathcal H}^2\|G\|_2^2\ll_d X^{5/2}L^{19}.
$$

Here $\|G\|_2^2=O_d(X/L)$ by the fixed-progression prime and balanced
semiprime estimates. For $|h|\le X$ the quadrature error for each
integral is $O_d(X^2/(NR))=O_d(X/L^{60})$, uniformly, since differentiating
the translation costs at most $2\pi X$ and the two row polynomials
have $L^2$ norms $O_d(\sqrt X)$ and derivative norms $O_d(X^{3/2})$.
Any exception in (6) therefore has integral modulus at least $X/(2L^3)$.
Dividing the squared bound by this threshold squared proves (6).

## 5. Formal scope and the weaker sufficient threshold

The two new files split the finite sieve inequality from the Fourier
and limit arguments.

* [TwinChenWeight.lean](TwinChenWeight.lean) proves the exponent
  count by integer powers in `factor_product` and `four_factors`.
  The theorem `switched_lower` sums the weight with factor
  multiplicity over the actual screened row. It includes the
  full correction for triples having no small factor.
* [TwinThetaFarey.lean](TwinThetaFarey.lean) uses the prime and
  centered rows from [TwinThetaChen.lean](TwinThetaChen.lean).
  The two polynomials in `factor` have frequencies $i+2$ and $j+2$
  with $i,j\in I$. Thus the first polynomial already includes the
  shift phase and the second has coefficients $W(j+2)$.

A `Mesh` specifies the ordered intervals from zero to one, tags,
denominator labels and a width condition on the high cells. Split
the periodic cell at zero into two low pieces. For a high tag $a/q$
with neighbors $b/r,c/s$, the determinant identities
$ar-bq=cq-as=1$ and $q+r,q+s>R$ imply that the tag is inside its
mediants and the total width is at most $2/(NR)$.
This is the local calculation in `mediant_width`. Constructing the
ordered list of Farey fractions and proving the neighbor identities
for that list remain outside these files. Only sufficiently large
$X$ matter. At small indices a schedule may use arbitrary meshes,
for example a single low cell.

`energy`, `variation`, `cell_error` and `sample` give the integral
and sampling control. For the actual rows, writing $B_X$ for the low
integral, `farey_error` gives

$$
|\mathcal D_X+B_X-A+(1+b)C|
\le\frac{2}{NR}\,(2X+2)\,2\pi X(2+b^2).
$$

`sampling_small` proves decay after division by $T$ for the
specified floors. The remaining assumptions of `sign_iff`
are `LowEstimate` ($B_X=o(T)$) and eventual bounds
$0<l\le A/T\le u$ with fixed constants. Under those inputs
`density_from_deficit` proves the quantitative inequality

$$
\limsup \frac{C}{T}
\ \ge\ \frac{l-\liminf\mathcal D_X/T}{1+\log7}.
$$

Indeed select a subsequence approaching the lower limit and apply
$A/T\ge l$ there. In particular `twins_of_deficit` deduces
unbounded twin primes from $\liminf\mathcal D_X/T<l$.
One can take $l=\mathfrak S/5$ by the paper estimate (1).
Theorems `twins_of_liminf` and `density_of_liminf` spell out the
implications at the requested threshold zero.

The GRH character estimates, the analytic sieve asymptotics in (1),
the absolute mass estimate (5) and the exceptional set bound (6) are
paper arguments. The formal proofs do not infer the analytic inputs
from RH or GRH. Neither the weaker strict comparison nor the sign at
zero for shift two has been proved.
