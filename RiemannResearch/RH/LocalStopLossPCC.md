# Stop-loss comparisons at two prescribed widths

**Status.** The exclusion outside the ranges below, the exact count identities
and the exponential approximation are unconditional Lean results for the
actual zeta ordinates. The inequalities inside the ranges are open.
Positive-gap pair correlation and density one of simple critical-line
zeros are conditional conclusions.

## 1. The fixed-width question

Put $L=(\log T)/(2\pi)$, $D=TL$. Count every occurrence through height $T$,
including analytic multiplicity. Let $P_T(u)$ count ordered pairs with
$0<L(\gamma_j-\gamma_i)\le u$, divided by $D$. Put

$$
I_T(r)=\int_0^r(P_T(2u)-P_T(u))\,du,\qquad
B_T(r)=I_T(r)+I_T(2r)/4 .
$$

Write $G(u)=\int_0^u(1-\operatorname{sinc}^2(\pi x))\,dx$ with
$\operatorname{sinc}(x)=\sin(x)/x$ extended at zero. Replacing $P_T$ by
$G$ defines $I_*(r)$ and $M(r)=I_*(r)+I_*(2r)/4$. Let $A_T(r)$ denote
the **combined** finite prime prediction $(\mathrm{primeBlend})$,
the sum of the two intensity-matched prime determinants with the same
weights. Its exact normalization is in the
[previous note](SignedAveragedMiddlePCC.md), where the letter $A$ denoted
the single-width reading. For each fixed $r>0$, $A_T(r)\to M(r)$.

Define the window second moments and their error by

$$
E_T(r)=D^{-1}\sum_{i,j}(r-L|\gamma_i-\gamma_j|)_+,\qquad
E_*(r)=r+2\int_0^r G(u)\,du,\qquad V(r)=E_T(r)-E_*(r).
$$

Use the stop-loss functions $P(r)=V(r)_+$, $N(r)=(-V(r))_+$ and
$U(r)=2P(2r)+P(4r)$. These depend on $T$. The [exact identity](../Analysis/MontgomeryLocalStopLoss.lean)
is

$$
16(M-B_T)=8V(r)-2V(2r)-V(4r).
$$

In particular the equal-ordinate term, linear in width, cancels exactly.
For any $1\le b<8/3$ and $8\le k<288$ the following **open test**
suffices, given the logarithmic argument bound, for every fixed positive
rational $r$ as $T\to\infty$.

$$
\boxed{16(A_T(r)-B_T(r))\le (b-1)U(r)+(k-8)N(r)+o(1).}
$$

Both terms on the right can absorb a shortage. The previous lower
comparison corresponds to $b=1$, $k=8$. Each width and tolerance has
its own height threshold. A growing-block average alone loses a fixed
width in the limit.

## 2. An unconditional restriction on where to look

Take $b=5/2$ and $k=280$. Equivalently, test
$A_T-B_T\le 3U/32+17N+o(1)$.
[The finite-height exclusion](../Analysis/MontgomeryLocalErrorRange.lean)
shows that the same bound with $M$ in place of $A_T$ and zero error
already holds at every $T>1$ and every $r>0$ unless **all** of

$$
B_T(r)<M(r),\qquad
-\frac{M(r)}{17}<V(r)<\frac{10M(r)}3,\qquad
U(r)<\frac{32M(r)}3
$$

hold. In fact $B_T\ge0$ and $8V\le U+16(M-B_T)$. A violation forces
$17N<M-B_T$ and $3U/32<M-B_T$, giving precisely these restrictions.
At a fixed width the finite prime comparison follows outside that range
by $A_T\to M$. The proof of the exclusion uses no Fujii premise.

The inequality $1-\operatorname{sinc}^2(x)\le x^2/3$ integrated first
over $[u,2u]$ and then over $[0,r]$ gives

$$
0\le I_*(r)\le\frac{7\pi^2}{36}r^4,\qquad
0\le M(r)\le\frac{35\pi^2}{36}r^4 .
$$

The range narrows with the fourth power at zero. This alone cannot close
an estimate whose error must vanish with height at each fixed width.

## 3. Density one alone uses a single orbit

[The dyadic surplus theorem](../Analysis/MontgomeryDyadicSurplus.lean)
only needs the following open estimate for $r=2^j$ with $j\in\mathbb Z$.

$$
8V(r)\le \tfrac52 U(r)+o(1).
$$

It already holds with zero error for the actual list except possibly when

$$
0<V(r)<10I_*(r),\qquad I_T(r)<I_*(r),\qquad B_T(r)<M(r).
$$

Indeed, $2V(2r)=4V(r)+8(I_T(r)-I_*(r))\le U(r)$. Combining this
with the preceding two-width identity proves the exclusion. In particular
a width that meets its first middle-integral prediction needs no test.

With Fujii's upper bound, this positive-side test forces vanishing
upper excess along the orbit. At $r=2^{-n}$ the collision mass divided
by $D$ is at most $1+V(r)/r+\pi^2r^3/18$. First take the height limit,
then send $n$ to infinity. The diagonal gives the reverse bound.
The GLSS count inequalities then give density one of simple critical-line
occurrences. This deduction uses neither the negative-side test nor PCC.

## 4. Why the two coefficients work

Using $A_T\to M$, the open test becomes
$$
8P(r)+2N(2r)+N(4r)\le bU(r)+kN(r)+o(1).
$$

* When $V(r)>0$ the term $N(r)$ vanishes. When $V(r)\le0$ the
  positive-side inequality is automatic. Thus $8P(r)\le bU(r)+o(1)$.
  Fujii gives an eventual envelope $W(r)=K+C\log(2+r)$ after increasing
  $K$ to cover small widths. If $3b<8$, a sufficiently large $K$
  gives $b(2W(2r)+W(4r))\le8dW(r)$ for some $0\le d<1$.
  Iteration gives the envelope $d^n W$ at each fixed depth $n$.
* Once the positive part vanishes, $2N(2r)+N(4r)\le kN(r)+o(1)$.
  Put $s=(k+256)/34$. Then $s<16$ and $s(s+2)-k=(s-16)^2$.
  The combination $Q(r)=(s+2)N(r)+N(2r)$ satisfies
  $Q(2r)\le sQ(r)+o(1)$. The diagonal and the sine bound give
  $N(r)\le \pi^2r^4/18+o(1)$. Each backward halving thus gains $s/16$.

These [finite iterations](../Analysis/MontgomeryWidthStopLoss.lean) prove
$V(r)\to0$ at rational widths. Monotonicity and secants give the full
sine moment and positive-gap PCC. At the coefficient endpoints the
abstract profiles $\min(r,1)$ and $-\min(r^4,1)$ respectively survive
the [recurrence](../Analysis/MontgomeryWidthThresholds.lean).
These are examples for the abstract bounds, with no realization as zeta data claimed.

For a version without an external moment premise, fix any cutoff $R$.
Use the coefficient $b$ up to $R$ and $b/8$ above $R$. A quadratic
[envelope](../Analysis/MontgomeryWidthEnvelopes.lean) proves the contraction
using only the repository's actual microscopic moment. This tightens
the required comparison at large widths. That comparison remains open.

## 5. Finite stop-loss layers for actual counts

Set $h=r/L$ and take $a,b'$ to be the counts in $[t,t+h)$ and
$[t+h,t+2h)$ from the complete finite list. The [layer at strike j](../Analysis/MontgomeryCountStopLoss.lean)
is
$$
(a+b'-j)_+-(a-j)_+-(b'-j)_+
=\min(a,b',j,(a+b'-j)_+).
$$

Its sum for $1\le j\le J$ counts cross pairs within chronological
distance $J$ and increases to $ab'$. Divide the whole-line integral
of the sum by $2T$ to obtain $I_{T,J}(r)$ and form $B_{T,J}$ as before.
No clipping of the height endpoints is required. The exact retained
energy $E_{T,J}$ uses $n^2-2\binom{(n-J)_+}{2}$ at window population $n$.
Writing $H(r)=E_T(r)-E_{T,J}(r)$ and $\Delta(r)=H(2r)-3H(r)/2$,
the [identity with all remainders](../Analysis/MontgomeryLocalCountTail.lean) reads

$$
4(B_T-B_{T,J})+\frac{H(r)}2+\frac{H(2r)}8
=\Delta(r)+\frac{\Delta(2r)}4 .
$$

The verified exponential neighbor-rank estimate now gives, with one
absolute $c>0$ and every fixed $Q>0$, simultaneously for $0<r\le Q$,
all integers $J\ge0$ and sufficiently large heights,

$$
\boxed{0\le B_T(r)-B_{T,J}(r)\le C_Q r e^{-cJ}.}
$$

The [finite test](../Analysis/MontgomeryLocalCertificate.lean) can therefore
choose $J$ after the tolerance and before the height. For the complete
balance, every occurrence of $E_T$ can also be replaced by $E_{T,J(T)}$
for any single divergent rank schedule.

## 6. Fujii and the signed prime remainder

Fujii's unconditional moment estimate is stated in
[GLSS I, Proposition 2 (5.6)](https://arxiv.org/pdf/2503.15449#page=4).
The Lean proof keeps its logarithmic upper bound explicit. There is an
[alternative transfer](../Analysis/MontgomeryFujiiStopLoss.lean) from a
single unshifted Selberg approximation, allowing a height-dependent
additive constant. See [Goldston, Theorem 8 (10.5)](https://arxiv.org/pdf/math/0412313#page=21)
for the classical approximation. The input in the repository's discrepancy
normalization is a hypothesis.

If its squared error on $[0,2T]$ is at most $TV$, the mean square of
the discrepancy increment at shift $r/L$ is at most
$10080\log(1+(8\pi r)^2)+6V$ simultaneously for $0\le r\le TL$ and $T\ge2$.
This gives width uniformity with a nonsharp constant. It does not sharpen
Fujii's leading coefficient or prove microscopic cancellation.

The [signed trace transfer](../Analysis/MontgomeryStopLossTrace.lean)
lets the same nonlinear balance act on the pure argument moment minus
the sine variance, or on the Selberg remainder trace minus its predicted
high-frequency variance. The latter retains the signed horizontal term.
The unproved task is a one-sided local comparison inside the ranges in
sections 2 and 3.
