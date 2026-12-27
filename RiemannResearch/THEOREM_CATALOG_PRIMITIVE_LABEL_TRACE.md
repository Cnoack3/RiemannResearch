# Primitive labels in the sparse Mellin trace

This continues [paper 3049](THEOREM_CATALOG_PARETO_MELLIN_SCALE.md)
and [paper 3011](THEOREM_CATALOG_PARETO_JOINT_PHASE.md). The goal is the
one-sided TP-02 estimate implying arbitrarily large twins. The analysis
below assumes RH and Dirichlet GRH, uses analytic multiplicities, and
takes the explicit formula, progression estimates and sieve estimates
of those papers as inputs. The new application of those estimates is
on paper. This is a **conditional research reduction**. Neither full
cancellation nor the required one-sided excess is proved.

## Two conductor labels

Use $L=\log X$, $H=2\lfloor L/32\rfloor$, $W=\prod_{p\le H}p$,
$d=W/2$, $Q$ a multiple of $W^2$ in
$[X/H,(1+L^{-4})X/H]$ with no prime factors in $(H,L^8]$, and $h=2Q$.
Write $e_b(x)=\exp(2\pi ix/b)$, $U_d=(\mathbb Z/d)^\times$ and
$A_d=\{u:u,u+2\in U_d\}$. Set $r=h/d$ and $z=1+r$ modulo $h$.
Since $r^2=0$ modulo $h$, $z^j=1+jr$ and $z$ has order $d$.
Define the label $\lambda_\chi$ by $\chi(z)=e_d(\lambda_\chi)$.

In the two linear projections keep even primitive $\chi,\eta$ of conductor
$h$ and $\operatorname{cond}(\chi\eta)=Q$. At each $p\mid d$ the element
$z^{d/p}$ generates the last kernel of order $p$ in reduction from $h$
to $h/p$. Each primitive character is nontrivial there. For the product
the image in modulus $Q$ is also a generator because $p$ is odd. Thus
$\lambda_\chi,\lambda_\eta,\lambda_\chi+\lambda_\eta$ are units modulo
$d$. Conjugating the second character requires negating its zero ordinate
and exchanging the sum and difference frequencies.

For fixed $\chi,\eta$, the unit sum with summand
$e_h(2a)\chi(a)\eta(a)$ vanishes on every orbit $az^j$ except when
$$
\lambda_\chi+\lambda_\eta+2a=0\pmod d.
$$
This is exact at every height. In particular inverse characters cancel
before taking limits. Allowed pairs of labels are parameterized bijectively by
$$
 (\lambda_\chi,\lambda_\eta)=(vu,-v(u+2)),\qquad
 v=-(\lambda_\chi+\lambda_\eta)/2\in U_d,\quad u\in A_d.
$$
The unit numerator $a$ reduces to $v$ on the surviving orbit.
A mask $J(v,u)$ on this rectangle induces a mask $F$ on the two labels,
extended by zero outside the allowed pairs. The mask may depend on $X$.

## A signed estimate for primitive cross-character sums

Fix a real Schwartz $g$ with smooth Fourier transform of fixed compact
support, using the positive sign convention of 3049. Below we can also
use the normalized Gaussian with the height truncation from 3011.
Take an even real Schwartz $\psi$ with smooth transform supported in
$[-1/128,1/128]$, **equal to $4\pi$ near zero**. Let $a_0=\log 2$.
In the frozen expression (18) of 3049 insert the label mask $F$.
Explicitly, let $Z_X(J)$ be

$$
2L\,\mathbb E'_Q\frac{\beta_Q}{\rho'}
\sum_{\chi,\eta}^{*} G_Q(\chi,\eta) F(\lambda_\chi,\lambda_\eta)
\sum_{\gamma,\gamma'} c_\chi(\gamma)c_\eta(\gamma')
\psi(L(\gamma-\gamma'))m(\gamma+\gamma'),
$$

where $G_Q$ is the unit **mean** of $e_h(2a)\chi(a)\eta(a)$,
$\beta_Q=\varphi(h)/Q$, $\rho'=\mathbb E'_Q\beta_Q$ and the star means the
three conductor conditions and the two parity conditions above.
The ordered ordinates include both signs and analytic orders. Per occurrence,
$c_\chi(\gamma)=\tau_h(\bar\chi)\widehat g(\gamma)e^{iL\gamma}/\varphi(h)$
and $m(s)=(2^{1+is}-1)/(1+is)$. The weights of the two characters are
multiplied without conjugation.

Define
$$
 b(u)=\operatorname{mean}_{v\in U_d} J(v,u),\qquad
 B(u)=\tfrac12(b(u)+b(-u-2)),\qquad b_*=\operatorname{mean}_{u\in A_d} b(u),
$$
$$
 W_g(x)=2\int_0^{a_0} e^t(g*g)(2(x-t))\,dt,\qquad
 c_p=\frac{\log p\log(p+2)}{\sqrt{p(p+2)}} .
$$
Extend $B$ by zero off $A_d$. For $|J|\le1$ the following comparisons are
uniform in the mask, including at the sparse scales.

1. When **every row has mean zero** over $u$, we get
$$
 Z_X(J)=\sum_{p,p+2\ {\rm prime}} c_p W_g(\log(p/X))B(p\bmod d)
               +O_g(L^{-4}). \tag{1}
$$
In particular for $B=0$ there is cancellation to $O_g(L^{-4})$.
This includes every doubly centered mask. No cancellation of twin
residues is needed for that conclusion.
2. For general $J$, with $S=2\prod_{p>2}(1-(p-1)^{-2})$, we get
$$
 Z_X(J)=\sum_{p,p+2\ {\rm prime}} c_p W_g(\log(p/X))B(p\bmod d)
          -S b_* \left(\int g\right)^2 +o_g(1). \tag{2}
$$
The weaker error in (2) is important. The constant mask survives.

### Proof of the comparisons

**Operator cost.** On each free orbit $az^j$ expand both rows in the
Fourier basis in $j$ with the probability normalization. The relative
frequencies of character summands are their labels. The bilinear form,
up to the unit phase at $a$, is
$\sum_\lambda F(\lambda,-2a-\lambda)
 \widehat R_a(\lambda)\widehat T_a(-2a-\lambda)$
where coefficients use the basis $e_d(j\lambda)$.
Cauchy and Parseval give the product of the two root mean square norms
with constant one. Another Cauchy inequality averages the orbits.
There is no cost proportional to the number of mask entries.

Before imposing the conductor restrictions use all even labels in the
two rows. The trimming proof of (10) of
[the character trace](THEOREM_CATALOG_PARETO_CHARACTER_TRACE.md) still
works. A prime occurring once in $Q$ exceeds $L^8$. Its local multiplier
is constant on the $z$-orbits, including after its mean is subtracted.
Thus the quotient correction, in the present convention a product
correction, still costs $O(L/L^8)$ in operator norm. The row norms
are $O_g(L)$, the discarded imprimitive norm is $O_g(L^{3/2}/L^8)$.
Including the outside $L$ gives at most $O_g(L^{-4})$. The same
argument applies if one smoothly removes spacings larger than
$2L^{-1+\epsilon}$ as in 3049, since the removed test has Fourier
$L^1$ norm smaller than any power of $1/L$. Perform that removal after
the comparison for the original test.

**Arithmetic labels.** Invert the spacing test as in (15) of 3011.
Translations $t\in[0,a_0]$ and opposite shifts $s,-s$, $|s|\le L/128$,
leave the replacement estimates there uniform. The operator estimate
allows the same mean-square explicit formula error on the masked form.
On the arithmetic side an additive term at $n$ in orientation
$\varepsilon$ has label $a\varepsilon n$ modulo $d$, because multiplying
$a$ by $z^j$ inserts $e_d(ja\varepsilon n)$. The other label is
$-a\delta m$. This is also the two-site identity proved in
`invert_pair` for unit sites. The discarded nonunit terms of the
Mangoldt rows are controlled as in 3011.

In the odd Möbius expansion write $a=l j$, $(l,2d)=1$, $l\mid Q$.
Grouping by $v_0=j\bmod d$ gives precisely (14) of 3011, with
$T=Q/(ld)$, phase $(-1)^k e_d(kv_0/2)$, and constraint
$\varepsilon n-\delta m+2=kT$. Since $d\mid T$, the new weight is
$J(lv_0,\varepsilon n)$, extended by zero for inadmissible sites.
For the large $l$ bound one can apply the same orbit estimate before
grouping by $v_0$: the odd numerators coprime to $d$ divisible by $l$
are a union of free orbits. The two squared row means and Rankin tail
in 3011 therefore suffice without a factor $d$.

**Nonzero $k$.** First use the short inclusion-exclusion divisors
$q_0$ of 3011 and $l\le\exp((A+20)(\log L)^2)$. No bin or extra modulus
class is needed. The variable $T$ runs over multiples of
$b_0=W^2q_0/(d\gcd(q_0,l))$, with $d\mid b_0$.
There are $X^{7/8-o(1)}$ or more samples, and the modulus of the two
progression replacements is $m_0=|k|b_0$. The valid lower residue
classes satisfy that $n$ and $\varepsilon n+2$ are units modulo $m_0$.
Their images under $n\mapsto\varepsilon n\bmod d$ cover $A_d$ equally
often, by the Chinese remainder theorem and equal lifting at each prime
power. For fixed $v_0$ the first partial summation keeps $n$ fixed and
the second keeps its class modulo $m_0$ fixed. Thus this mask costs
nothing extra in either error and multiplies the continuous main term
by the row mean of $J(lv_0,\cdot)$.

For clarity the exponents in this simpler average use
$A_0=X^{31/32}, B_0=X^{33/32}$,
$|k|\le X^{3/32+o(1)}$, $m_0\le X^{5/32+o(1)}$.
The summed first progression error from (14) is at most
$X^{3/32+3(33/32)/2-31/32-7/8+o(1)}=X^{-13/64+o(1)}$.
The second is at most $X^{3/32+5/32+33/64-31/32+o(1)}
=X^{-13/64+o(1)}$. Rounding, prime powers and the sieve remainder
are as in 3011. The $v_0$ sum has probability normalization, and
$1/\rho'\ll\log H$. For zero row means **all** these nonzero-shift
main terms vanish. There is no need for the slower alternating sum
estimate on this part.

**Zero $k$.** Only equal signs contribute. For each real prime pair
the two unit averages over $v_0$ give $b(p)$ and $b(-p-2)$, respectively.
The sum of the Möbius factors including the unit proportion is
$(\varphi(d)/d)\sum_{l\mid Q,(l,2d)=1}\mu(l)/l=\beta_Q$.
The two orientations each carry weight $1/2$. Proper prime powers
in a diagonal term contribute at most
$O(B_0^{1/2+o(1)}/A_0)$ by counting either offending site.
Replacing the two log locations by the start costs a power saving by
the derivative bound. The tails of the cutoff and the contribution
from $p\le H$ are rapidly small in $L$. The overlap of the two
Schwartz translates is rapidly decreasing in $|s|$ after integration
against the positive twin measure, by its unit-interval upper bound.
Since $\widehat\psi$ is constant near zero, its replacement by $4\pi$
here costs $O_{g,A}(L^{-A})$ for each fixed $A$.
Now $\int g(x-t-s)g(x-t+s)ds=(g*g)(2(x-t))$ and $4\pi/(2\pi)=2$.
This proves (1) with all weighting and endpoints retained.

For a general mask subtract its row mean $f(v)$ first. The residual
has zero row means, and its symmetric column mean is $B-b_*$.
For the remaining test $f(v)$ the orbit selection identifies $v$ with
the unit numerator modulo $d$, so (15) for the original residue mask
applies. For the unrestricted even rows labels trivial at a prime of
$d$ have vanishing Gauss factor; the product restriction at such primes
is forced by the orbit selection. Thus extending the mask by zero
does not change this use of (15). The mean of $f$ is $b_*$ and
$\int W_g=(\int g)^2$. Combining the two terms gives (2).

## Sparse sets of ratios and the uniform direction

Let $g_d=|A_d|=\prod_{p\mid d}(p-2)$. A mask supported on $o(g_d)$
values of $u$ contributes $o_g(1)$ to (2), uniformly, even with arbitrary
dependence on the first label. Indeed on $[Y,eY]$ for
$X^{1/2}\le Y\le X^{3/2}$ the two-form sieve on $dj+u,dj+u+2$ gives
$$
 \#\{p\in[Y,eY]:p,p+2\text{ prime},\ p\equiv u\bmod d\}
 \ll \frac{Y/d}{\log^2(Y/d)}(d/\varphi(d))^2.
$$
Here $d=X^{1/16+o(1)}$ and the constant is absolute, by
[Ford, Sieve Methods, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf).
The weighted mass per such interval in a single class is
$O(d/\varphi(d)^2)=O(1/g_d)$ since
$d g_d/\varphi(d)^2=\prod_{p\mid d}(1-(p-1)^{-2})\le1$.
Reflection may double the number of classes. Summing against the
Schwartz weight and using the unrestricted two-form bound on the
distant tails proves the assertion. More generally the same proof
bounds the main terms in absolute value by a constant times
$\operatorname{mean}_u |B(u)|+o_g(1)$.

The test $J=1$ has $B(u)=1$ on every admissible class. Equation (2)
then leaves the full common discrepancy, including the negative
constant. The row and column cancellations cannot settle this value:
adding a constant to an array leaves all pairings with doubly centered
tests unchanged. This observation is about the insufficiency of these
tests and does not produce alternative Dirichlet zeros.

## A single sparse sequence for the one-sided objective

Choose any fixed $M>0$. Take $g$ nonnegative Schwartz with integral
one and smooth transform supported on $[-M,M]$, for example the
normalized square of the inverse transform of a real even nonzero
smooth bump supported in $(-M/2,M/2)$. Then $W_g\ge0$ and $\int W_g=1$.
For **one** fixed $j\ge1$ let $X_n=2^n\exp(1/(j+2))$.
The following sufficient tests use the very same family of moduli
as 3049. They may also use the original Gaussian after normalization
and truncation as there.

* By (2), $\limsup_n\Re Z_{X_n}(1)>-S$ suffices. If there were
  finitely many twins then their finite sum against $W_g$ would tend
  to zero, forcing the limit $-S$. No common positive lower bound on
  the unsigned count for all large windows is required.
* A test without the constant uses one local component of the primitive
  labels. For all large $X$, $5\mid d$. Put
  $J_5(v,u)=1$ for $u\equiv4\bmod5$ and $-1/2$ otherwise.
  The admissible classes modulo five are $1,2,4$. They lift equally
  often, and the involution $u\mapsto-u-2$ swaps $1,2$ and fixes $4$.
  Thus the row mean is zero and $B=J_5$ as a function of $u$.
  If $P_i(X)$ denotes the full positive sum with weight
  $c_pW_g(\log(p/X))$ over starts $p\equiv i\bmod5$, (1) gives
  $$
     \Re Z_X(J_5)=P_4(X)-\tfrac12(P_1(X)+P_2(X))+O_g(L^{-4}).
  $$
  Extending from $A_d$ to all starts here costs only the rapidly
  decreasing tails from $p\le H$, since an excluded prime pair has
  $p$ or $p+2$ dividing $d$. The whole background cancels. In particular
  $$
     \limsup_{n\to\infty} n^3|\Re Z_{X_n}(J_5)|>0 \tag{3}
  $$
  suffices for arbitrarily large twin primes. Either sign works:
  finitely many starts would contribute $O_{g,A}(n^{-A})$ for every
  $A$, and the remaining error times $n^3$ tends to zero. More generally
  one may replace $n^3$ by $n^\alpha$ for any fixed $0\le\alpha<4$.
  This is a sufficient condition only. It need not follow from a
  conjectural distribution with equal main terms in all three classes.

To quantify the one-sided implication, (3) gives on an unbounded
subsequence a **positive total** $\sum_i P_i(X_n)\gg n^{-3}$.
Outside $|\log(p/X_n)|\le n^\epsilon$ the Schwartz tails and unit
interval bound cost $o(n^{-3})$, for any fixed $0<\epsilon<1$.
Inside, partition into dyadic intervals $Y<p\le2Y$.
The sum of the suprema of the translated $W_g$ on these intervals
is uniformly bounded. Hence at least one such interval satisfies
$(\log Y)^2 N_Y/Y\gg n^{-3}$, with $Y\to\infty$. The actual prime
count here uses both sites. The model subtraction was canceled by
the equal row weights, and the proper-power errors were accounted for
above. Both the mass-one lower bound and (3) are **open**. A proof
of the requested full cancellation at the original sparse scales would
suffice by the Gaussian comparison and sampling argument of 3049.

## Formal status

The companion [Lean module](Analysis/PrimitiveLabelTrace.lean) uses the
namespace `RiemannResearch.Analysis.PrimitiveLabelTrace`.

* `transport`, `gauss_label`, `invert_label` and `invert_pair`
  prove the permutation argument and exact label inversion for a
  general coupled mask on unit sites. They use actual Dirichlet
  characters and their finite Gauss sums.
* `restrict_twist`, `inverse_vanish`, `label_unit` and `joint_support`
  give the exact unit-sum restriction and the three unit witnesses
  when $r^2=0$. `cancel_packet` applies the exclusion to weighted ordered
  zero sums on a supplied complete finite critical-line window. A label
  failing the test on all units has zero contribution.
* `orbit_budget` and `centered` prove the permutation bound and exact
  annihilation of additive row and column terms. `three_class` records
  the subtraction of a common background from the three class totals.
* `cofinal_of_absolute` proves the infinitude implication with a general
  real scaling and a genuine sum over prime pairs. Its hypotheses are
  the eventual signed comparison, decay at each fixed start after
  scaling, decay of the scaled error, and a cofinal absolute surplus.

The construction of the complete windows, the conductor specialization
of the finite identities, analytic comparisons (1) and (2), sieve
estimates, and the input surplus in (3) are outside these Lean proofs.
The finite statements are unconditional with their displayed premises.
The signed estimate for the constant mask is still open.
