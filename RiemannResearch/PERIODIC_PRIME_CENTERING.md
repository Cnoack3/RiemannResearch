# Periodic centering of the logarithmic prime-pair spectrum

## Scope and status

The accompanying Lean modules formalize parity-centered odd-lag vanishing,
fixed-radius mass preservation, the extension to each fixed positive wheel,
the exact wheel-period mean and energy, and odd-lag vanishing for growing even
wheels under the stated amplitude condition. The stronger explicit constants,
growing-primorial Fourier-cell estimates, and rational-resonance obstruction
below are **paper proofs**. They are not assertions that those additional
analytic arguments have been formalized.

| Lean module | Formal result |
| --- | --- |
| [LogarithmicPrimePairParity](Analysis/LogarithmicPrimePairParity.lean) | Exact power-of-two support; uniform odd-lag O(log X / X); lag-one limit; even-wheel and growing-amplitude extensions |
| [PeriodicCenteringSpectrum](Analysis/PeriodicCenteringSpectrum.lean) | Exact alternating geometric sum; local diagonal bound; finite Young-inequality perturbation estimate |
| [LogarithmicPrimePairParityMass](Analysis/LogarithmicPrimePairParityMass.lean) | Unconditional parity mass difference tending to zero; equivalence of fixed-rational arithmetic criteria |
| [PeriodicCenteringFactor](Analysis/PeriodicCenteringFactor.lean) | Exact finite summation by parts and complete-period zero-mode factorization, including z = 1 |
| [PeriodicCenteringBound](Analysis/PeriodicCenteringBound.lean) | Prefix and annular bounds independent of the number of complete periods |
| [LogarithmicPrimePairWheelPeriod](Analysis/LogarithmicPrimePairWheelPeriod.lean) | Actual totient normalization, zero mean, and exact period energy |
| [LogarithmicPrimePairWheelMass](Analysis/LogarithmicPrimePairWheelMass.lean) | Unconditional fixed-W mass preservation for every W > 0 |

The finite Lean perturbation theorem uses, for every epsilon > 0,

\[
 |M_{new}-M_1|\le
 \frac{\epsilon D_1+(1+\epsilon^{-1})(2r/L)K^2}{X}.
\]

Its parity specialization proves K = 2 on the central quarter-period; the
paper proof below sharpens this to sqrt(2). The fixed-W Lean bound is a
convenient 10 W(W+1) on a neighborhood of zero. The sharper (pi+2)W bound
with an explicit neighborhood below is part of the written analysis.

The existing FMZ rates, their precise functional and coefficient budgets,
and the current Pareto DPP exclusions are audited separately in
[FMZ and Pareto centering audit](FMZ_AND_PARETO_CENTERING_AUDIT.md).

The reference is commit
`e3be3d734679a4c1a89fc2c47457144adbe200e4`, especially
`Analysis/LogarithmicPrimePairDiscrepancy.lean`,
`Analysis/LogarithmicPrimePairIntervalMass.lean`, and
`Analysis/LogarithmicPrimePairCenteredLimit.lean`.
The first file proves that constant centering leaves a normalized lag-one
limit `-(B-A)`. The other two provide the normalization and the unconditional
diagonal-energy asymptotic used here.

Fix `0 < A < B`, put `L = log X`, and let

\[
 I_X=\{n\in\mathbb N:\lfloor AX\rfloor<n\le\lfloor BX\rfloor\},
 \qquad N_X=|I_X|.
\]

Write `e(t)=exp(2 pi i t)` and define

\[
 P_1(x)=\sum_{n\in I_X}(\Lambda(n)-1)e(nx),\qquad
 D_1=\sum_{n\in I_X}(\Lambda(n)-1)^2.
\]

The existing diagonal theorem implies, for a constant `C=C(A,B)>0`,
`D_1 <= C X L` eventually. For a coefficient sequence `a`, use

\[
 M_a(X,r)=\frac1X\int_{-r/L}^{r/L}
       \left|\sum_{n\in I_X}a(n)e(nx)\right|^2\,dx.
\]

## A general local perturbation inequality

Suppose `P_new=P_1-Q` and put

\[
 J(X,r)=\int_{-r/L}^{r/L}|Q(x)|^2\,dx.
\]

For `X>1`, `r>=0`, and `r/L<=1/2`, Parseval and Cauchy--Schwarz give

\[
 |M_{new}-M_1|
 \le \frac{2\sqrt{D_1J}+J}{X}.                         \tag{1}
\]

Indeed, the difference of the squares is
`-2 Re(P_1 conjugate(Q))+|Q|^2`, and the local integral of `|P_1|^2`
is at most the full-period integral `D_1`. Consequently, if
`|Q(x)|<=K_X` throughout the interval, then

\[
 |M_{new}-M_1|
 \le 2K_X\sqrt{\frac{2Cr}{X}}
       +\frac{2rK_X^2}{XL}.                              \tag{2}
\]

This is unconditional once the deterministic baseline bound is established.
It proves equivalence of convergence of the two interval masses to any
specified limit; it does not prove the arithmetic interval-mass limit itself.
The bound is uniform for `0<=r<=R` if the hypotheses hold at `R`.

There is also a weaker sufficient condition useful when one of the mass
limits is already a hypothesis: from the local version of Cauchy--Schwarz,

\[
 |M_{new}-M_1|\le2\sqrt{M_1(J/X)}+J/X.
\]

Thus `J/X -> 0` transfers any finite limit of `M_1`, whereas the unconditional
comparison obtained from the diagonal bound alone uses `L J/X -> 0`.

## Parity centering

Set

\[
 b_2(n)=2\mathbf1_{n\ {
m odd}}=1-(-1)^n,
 \qquad a_2(n)=\Lambda(n)-b_2(n).
\]

The correction from `Lambda-1` is the alternating polynomial

\[
 Q_2(x)=\sum_{n\in I_X}(-1)^n e(nx).
\]

With this sign convention `P_2=P_1+Q_2`; apply the preceding subtraction
estimate with `Q=-Q_2`. The norm and energy bounds are the same.

For an interval of `N` consecutive integers, the geometric-series identity
with ratio `-e(x)` gives

\[
 |Q_2(x)|\le\frac{2}{|1+e(x)|}
             =\frac1{|\cos(\pi x)|}\le\sqrt2
             \quad (|x|\le1/4).                         \tag{3}
\]

The formula includes `N=0`, where the polynomial vanishes. There is no
dependence on the lower endpoint. Equations (2)--(3) imply

\[
 |M_{a_2}(X,r)-M_{\Lambda-1}(X,r)|
 \le4\sqrt{\frac{Cr}{X}}+\frac{4r}{XL}
 \quad\text{if }r/L\le1/4.                              \tag{4}
\]

In particular the original rational fixed-unfolded-interval condition holds
if and only if the parity-centered version holds, with the same target
`2(B-A)r`. The original fixed-radius criterion can therefore be reused by
first transferring back to its original coefficients. No alteration of the
already proved theorem about constant centering is necessary.

### Vanishing odd-lag correlation, with a stronger annular bound

For a nonnegative odd integer `h`, define the correlation with both sites cut
to the same interval:

\[
 C_{W,X}(h)=\sum_{\substack{n\in I_X\\n+h\in I_X}}
       (\Lambda(n)-b_W(n))(\Lambda(n+h)-b_W(n+h)).
\]

Suppose `W` is even and write `c_W=W/phi(W)`. Exactly one member of each
odd-lag pair is even. At its even site the baseline is zero. Its Mangoldt
coefficient can be nonzero only at a power of 2. At the other site the
absolute centered coefficient is at most `log(BX)+c_W`, once `BX>=2`.
Every even site occurs in at most two ordered pairs at a fixed lag, so

\[
 |C_{W,X}(h)|
 \le2(\log(BX)+c_W)
       \sum_{\substack{n\in I_X\\n\ {
m even}}}\Lambda(n).       \tag{5}
\]

Every integer in `I_X` belongs to `(AX,BX]`. Thus the number of powers of 2
in the annulus is at most, for example,

\[
 K_{A,B}=\left\lceil\frac{\log(B/A)}{\log2}\right\rceil+1.
\]

Since every such power has Mangoldt value `log2`, (5) gives

\[
 |C_{W,X}(h)|\le2K_{A,B}\log2\,[\log(BX)+c_W].             \tag{6}
\]

This bound is uniform over all odd lags, even if the lag depends on `X`.
Consequently, `C_{W(X),X}(h)/X -> 0` whenever `W(X)` is eventually even and
`c_{W(X)}=o(X)`. For parity, `c_2=2`, giving the rate
`O_{A,B}(log X/X)`. This proof needs no prime number theorem in progressions,
no pair-correlation conjecture, and no RH hypothesis.

A simpler prefix estimate, if easier to formalize, uses
`sum_{2^k<=b} Lambda(2^k) <= log b` and gives
`|C_{W,X}(h)| <= 2 log b (log b+c_W)`. Its schedule condition
`c_W log X=o(X)` is sufficient but weaker than the annular result.

## General wheel centering

For a positive integer `W`, define

\[
 b_W(n)=\frac{W}{\varphi(W)}\mathbf1_{(n,W)=1},\qquad
 \delta_W(n)=b_W(n)-1.
\]

For `W=1`, `b_W=1` identically, so every comparison is trivial. Assume
`W>=2` below. Put `c_W=W/phi(W)` and `B_W=W-phi(W)`. Over any complete
period one has the exact identities

\[
 \sum\delta_W=0,\quad
 \sum|\delta_W|=2B_W,\quad
 \sum\delta_W^2=W(c_W-1).                                \tag{7}
\]

Moreover, `|sum_segment delta_W|<=B_W` for every contiguous segment of
one period: the entire positive mass and the entire negative mass of a
period both equal `B_W`. This bounds the absolute value of the signed sum,
not the sum of the absolute values.

### Uniform bound near the zero frequency

Start the period at the lower endpoint of the summation interval and write
its coefficients as `d_0,...,d_{W-1}`. Let

\[
 S_j=\sum_{t=0}^{j-1}d_t,\qquad
 P_W(z)=\sum_{t=0}^{W-1}d_tz^t.
\]

Since `S_W=0`, the finite summation-by-parts identity is

\[
 P_W(z)=(1-z)\sum_{j=1}^{W-1}S_jz^{j-1}.                 \tag{8}
\]

Write `N=mW+s`, `0<=s<W`. The complete blocks contribute
`P_W(z) sum_{k<m}z^{kW}`, up to a unit-modulus prefactor. For
`z=e(x)`, `0<|x|<=1/(2W)`,

\[
 \frac{|1-z|}{|1-z^W|}
 =\frac{|\sin\pi x|}{|\sin\pi Wx|}
 \le\frac{\pi}{2W}.
\]

Using `|1-z^{mW}|<=2`, (8), and `|S_j|<=B_W`, the complete blocks have
absolute value at most `pi(W-1)B_W/W`. The remainder has absolute value at
most `2B_W` by (7). At `x=0`, complete blocks vanish and the remainder has
absolute value at most `B_W`. Hence, for all `|x|<=1/(2W)`,

\[
 \left|\sum_{n\in I_X}\delta_W(n)e(nx)\right|
 \le\left(\pi\frac{W-1}{W}+2\right)B_W
 \le(\pi+2)W.                                           \tag{9}
\]

Combining (2) and (9), with `K_X=(pi+2)W(X)`, proves the same fixed-radius
comparison for any schedule satisfying

\[
 W(X)=o(\log X).
\]

More precisely, for a particular radius `R` it is enough to have eventually
`2RW(X)<=log X` and `W(X)=o(sqrt X)`. For all fixed radii the first displayed
condition is a convenient single sufficient condition.

### Diagonal energy for growing wheels

Decompose any interval of `N` consecutive integers into complete periods
and a remainder. Positivity and (7) give

\[
 E_W:=\sum_{n\in I_X}\delta_W(n)^2
 \le (N+W)(c_W-1).
\]

The elementary Hilbert-space comparison is

\[
 |D_W-D_1|\le2\sqrt{D_1E_W}+E_W.                          \tag{10}
\]

Thus the normalized diagonal limit is preserved whenever
`(N+W)(c_W-1)/(X log X) -> 0`. Conditions `c_W=o(log X)` and
`W c_W=o(X log X)` suffice. This diagonal condition alone does not control
the local spectral mass: the correction energy could concentrate at
frequencies entering the shrinking window.

### An explicit primorial schedule requiring no prime asymptotics

Let `P_0=1`, `P_k=p_1...p_k`, and, once `log X>=1`, choose

\[
 W(X)=\max\{P_k:P_k\le\sqrt{\log X}\}.
\]

The maximum exists: the set is nonempty and `P_k>=2^k`. Every fixed
primorial is eventually admissible, so `W(X)->infinity`; it is eventually
even. No PNT is needed for these facts. Also `W<=sqrt L=o(L)`, so (9)
applies to every fixed unfolded interval. Equation (2) gives the explicit
error order

\[
 O_{A,B,R}\left(\sqrt{\frac{\log X}{X}}+\frac1X\right).
\]

Since `c_W<=W<=sqrt L`, (10) preserves the diagonal limit. Equation (6)
proves normalized odd-lag vanishing on this same schedule.

## Stronger growing schedules: a Fourier-cell paper proof

This section is an additional mathematical investigation. It is not included
in a Lean claim merely because its concluding scalar criterion is checked.

Assume `W>=2` is squarefree, put `k=omega(W)`, and define

\[
 S_W=2^k-1,\qquad
 H_W=\prod_{p\mid W}\left(1+\left(\frac p{p-1}\right)^2\right).
\]

The exact Ramanujan expansion is

\[
 b_W(n)=\sum_{q\mid W}\frac{\mu(q)}{\varphi(q)}c_q(n),
 \qquad c_q(n)=\sum_{a\in(\mathbb Z/q\mathbb Z)^\times}e(an/q).
                                                               \tag{11}
\]

After subtracting 1, the frequencies are the nonzero reduced fractions
`a/q`, `q|W`, and their coefficients are `alpha_{a/q}=mu(q)/phi(q)`.
In particular, the sum of their absolute values is `S_W`. The zero-frequency
coefficient is exactly zero. Let

\[
 \nu_W=\sum_{q\mid W,\ q>1}\frac1{\varphi(q)^2}
             \sum_{(a,q)=1}\delta_{a/q}
\]

on the circle. For `0<u<=1/2`, there are at most `2 floor(uq)` reduced
fractions of denominator `q` at circular distance at most `u` from zero.
There are none if `q<1/u`. It follows that

\[
 \nu_W([-u,u])
 \le2u\sum_{q\mid W,\ q\ge1/u}\frac q{\varphi(q)^2}
 \le2u^2\sum_{q\mid W}\frac{q^2}{\varphi(q)^2}
 =2u^2H_W.                                                \tag{12}
\]

The counting bound can double-count the antipodal point when `u=1/2`;
this only enlarges the upper bound, so it remains valid, including `W=2`.

Let `D_I(t)=sum_{n in I}e(nt)`. Always `|D_I(t)| <= N`. If the
distance `||t||` to the nearest integer is positive, the geometric sum gives

\[
 |D_I(t)|\le\min(N,1/(2\|t\|_{\mathbb R/\mathbb Z})).
\]

Partition the circle into `W` half-open cells of radius `1/(2W)`, centered
at the negatives of the grid frequencies `j/W`. In the cell centered at
`-j/W`, isolate the term `alpha_j D_I(x+j/W)` in

\[
 Q_W(x)=\sum_{j=1}^{W-1}\alpha_jD_I(x+j/W).
\]

All other frequencies are at distance at least `1/(2W)` from zero on that
cell, so the remainder has absolute value at most `W S_W`. Therefore

\[
 |Q_W(x)|^2\le2|\alpha_j|^2|D_I(x+j/W)|^2+2W^2S_W^2.
\]

Integrate over the central arc of radius `r/L`, assuming `0<r/L<=1/4`.
If `W<L/(2r)`, only the cell centered at zero meets the arc, and its main
coefficient is zero. If `W>=L/(2r)`, every cell meeting the arc has its
center within `r/L+1/(2W)<=2r/L` of zero. Parseval bounds the integral of
each main Dirichlet square by `N`. Thus in both cases

\[
 J(X,r)\le2N\nu_W([-2r/L,2r/L])
                +\frac{4rW^2S_W^2}{L}
 \le\frac{16Nr^2H_W}{L^2}+\frac{4rW^2S_W^2}{L}.           \tag{13}
\]

At a cell boundary either adjacent cell may be assigned the point; boundaries
have zero Lebesgue measure. At the equality `W=L/(2r)`, the second case is
used. In particular the `W=2` antipodal cell and its endpoints present no
exception. For `r=0`, the integral is zero and (13) holds directly.

Since `N/X` is bounded, (1) and (13) prove unconditional fixed-radius
comparison under the explicit sufficient conditions

\[
 H_{W(X)}=o(\log X),\qquad
 W(X)(2^{\omega(W(X))}-1)=o(\sqrt X).                     \tag{14}
\]

These are entirely finite-product conditions before any prime asymptotic
is used. They also imply the diagonal conditions: `c_W<=2^k<=H_W` and
`W c_W<=W(S_W+1)`.

For a primorial `W=product_{p<=w}p`, the standard PNT and Mertens product
asymptotics give

\[
 \log W\sim w,\qquad
 H_W\asymp2^{\pi(w)}\log w.
\]

The second relation follows from the exact product identity

\[
 H_W=2^{\pi(w)}\frac{W}{\varphi(W)}
       \prod_{p\le w}\left(1+\frac1{2p(p-1)}\right),
\]

whose last product is bounded above and below by positive absolute constants.
Equivalently, factor each Euler factor as

\[
 1+(p/(p-1))^2
 =2\left(1+\frac1{p-1}+\frac1{2(p-1)^2}\right),
\]

and compare the remaining convergent Euler-factor ratio to the Mertens
product. Thus, for any fixed `0<epsilon<1/log 2`, a sufficient asymptotic
scale in (14) is

\[
 w(X)\le(1/\log2-\varepsilon)
       \log\log X\,\log\log\log X
\]

eventually, with `w(X)->infinity`. Here
`H_W<=L^{1-epsilon log 2+o(1)}` and `W S_W=X^{o(1)}`. This improves on the
elementary geometric-window regime, which only needs and directly proves
`W=o(L)`. The stronger scale is sufficient, not claimed optimal.

### A larger schedule for equivalence of finite limits

There is a useful distinction between the unconditional assertion
`M_W-M_1 -> 0` and the assertion that either mass converges to a specified
finite limit if and only if the other does. The latter needs only
`J/X -> 0`, without the extra factor `L` arising from the diagonal bound.
Indeed the reverse triangle inequality in the local `L^2` space gives

\[
 \left|\sqrt{M_W(X,r)}-\sqrt{M_1(X,r)}\right|
       \le\sqrt{J(X,r)/X}.                              \tag{15}
\]

Consequently, if `J/X -> 0`, then for every finite `ell>=0`,
`M_W -> ell` if and only if `M_1 -> ell`. This does not assert that the
difference of the squares tends to zero in cases where the masses diverge.

For this purpose use the less restrictive Fourier counting estimate

\[
 \nu_W([-u,u])\le2uG_W,\qquad
 G_W:=\prod_{p\mid W}\left(1+\frac p{(p-1)^2}\right).
\]

This follows from the first bound in (12) by dropping its restriction on
the denominators. There is an exact factorization

\[
 G_W=c_W\prod_{p\mid W}\left(1+\frac1{p(p-1)}\right).
\]

The final product lies between 1 and `exp(1)`, since
`sum_{n>=2}1/(n(n-1))=1`. Thus `c_W<=G_W<=exp(1)c_W`, uniformly over all
squarefree `W`. The same cell argument gives

\[
 \frac{J(X,r)}X
   \le8\frac{N_X}{X}\frac{rG_W}{L}
       +\frac{4rW^2S_W^2}{XL}.                          \tag{16}
\]

Equations (15)--(16) prove bidirectional preservation of every finite
fixed-radius limit under the sufficient conditions

\[
 c_{W(X)}=o(\log X),\qquad
 W(X)(2^{\omega(W(X))}-1)=o(\sqrt{X\log X}).              \tag{17}
\]

For a primorial `W=product_{p<=w}p`, the usual PNT and Mertens estimates
show that any schedule

\[
 w(X)\le(1/2-\varepsilon)\log X,
 \qquad 0<\varepsilon<1/2,
\]

eventually, with `w(X)->infinity`, satisfies (17):
`W<=X^{1/2-epsilon+o(1)}`, `S_W=X^{o(1)}`, and
`c_W=O(log log X)=o(log X)`. The diagonal hypotheses of (10) and the
odd-lag hypothesis of (6) also hold on these schedules. This much larger
range proves equivalence of the conjectural finite interval-mass laws;
the unconditional squared-mass difference estimate (14) has a more
restrictive sufficient range. Both arguments in this section are paper
proofs unless separately formalized.

## Arithmetic obstructions that centering does not resolve

### Fixed wheels retain rational spectral peaks

Here is a stronger remaining obstruction for every **fixed** wheel. Its
arithmetic input is the classical fixed-modulus PNT in arithmetic
progressions, stated explicitly as
`psi(Y;q,a)/Y -> 1/phi(q)` for every reduced class modulo the fixed `q`.
This subsection is a paper argument; no Lean verification of that AP-PNT
input or of this consequence is asserted here.

In this subsection write `F_W(x)=sum_{n in I_X}(Lambda(n)-b_W(n))e(nx)`.
Choose an odd prime `q` not dividing `W` and set `x_0=1/q`. Weighted
partial summation in those fixed residue classes gives, uniformly for `t`
in every fixed compact interval,

\[
 \frac1X\sum_{n\in I_X}\Lambda(n)e(n/q)e(tn/X)
   \longrightarrow-\frac1{q-1}\int_A^B e(tu)\,du.
\]

The exceptional powers of `q` contribute `O(log X)/X`. The sequence
`b_W(n)e(n/q)` has period `Wq` and mean zero: Chinese remaindering separates
the wheel average from the complete nontrivial additive character modulo
`q`. Its partial sums are bounded by a constant depending only on `W,q`.
Another finite summation by parts shows its contribution after division by
`X` tends to zero, uniformly on the same compact `t` intervals. Therefore

\[
 \frac{F_W(x_0+t/X)}X
   \longrightarrow-\frac1{q-1}\int_A^B e(tu)\,du.          \tag{18}
\]

For each fixed `H>0`, uniform convergence implies the positive peak-mass
limit

\[
 \frac1X\int_{x_0-H/X}^{x_0+H/X}|F_W(x)|^2\,dx
   \longrightarrow\frac1{(q-1)^2}
       \int_{-H}^{H}\left|\int_A^B e(tu)\,du\right|^2dt.
                                                               \tag{19}
\]

For large `X`, these windows and their negatives are disjoint and belong
to `(-1/2,1/2)`; it suffices that
`H/X<min(x_0,1/2-x_0)`. Because the coefficients are real, the negative
window has exactly the same mass. Set

\[
 r_\pm=L(x_0\pm H/X).
\]

The difference `M_W(X,r_+)-M_W(X,r_-)` is exactly the sum of the two
window masses in (19). Their separation in the unfolded coordinate is
`r_+-r_-=2HL/X -> 0`, but their mass increment has a positive limit.

This excludes a vanishing error against a linear profile uniformly through
the half-period, including slopes chosen after observing `X`. To make the
fitted-slope issue explicit, let

\[
 e_X=\sup_{0\le r\le L/2}|M_W(X,r)-m_Xr|.
\]

Parseval at `r=L/2` gives `M_W(X,L/2)=D_W/X`, so
`|m_X|<=2D_W/(XL)+2e_X/L`. The two endpoints `r_-,r_+` then give

\[
 M_W(X,r_+)-M_W(X,r_-)
 \le(2+4H/X)e_X+4HD_W/X^2.
\]

Since `D_W=O(XL)`, equations (19) and the mirrored window imply

\[
 \liminf_{X\to\infty}e_X\ge
   \frac1{(q-1)^2}\int_{-H}^{H}
              \left|\int_A^B e(tu)\,du\right|^2dt.
\]

Letting the fixed `H` tend to infinity and using Parseval on the interval
indicator yields the quantitative obstruction

\[
 \liminf_{X\to\infty}e_X\ge\frac{B-A}{(q-1)^2}.           \tag{20}
\]

For parity centering take `q=3`: the remaining peaks near `+/-1/3` force
`liminf e_X >= (B-A)/4`. Thus eliminating the lag-one obstruction does not
make the former uniform half-period discrepancy premise valid. The peak
is at moving unfolded radius `L/3`, so it does not contradict preservation
of each fixed unfolded radius. For growing primorials every fixed prime
is eventually included; this fixed-`q` obstruction then ceases to apply,
and the total mass of moving rational resonances requires the separate
estimates in (13) or (16).

### Remaining arithmetic and operator obligations

1. **The fixed-radius limit remains an arithmetic hypothesis.** Equations
   (4), (9), and (13) give equivalence of baseline choices. They do not
   establish the common limit `2(B-A)r` for the actual Mangoldt polynomial.

2. **Even-lag prime-pair correlations remain.** For fixed `W` and a fixed
   lag `h`, a PNT in the finitely many relevant reduced residue classes
   identifies the mixed and baseline terms with

   \[
   \mathfrak S_W(h)=\frac{W}{\varphi(W)^2}
          \#\{a\bmod W:(a,W)=(a+h,W)=1\}.
   \]

   For squarefree `W`,

   \[
   \mathfrak S_W(h)
    =\prod_{p\mid W}\frac{p(p-2+\mathbf1_{p\mid h})}{(p-1)^2}.
   \]

   After division by X, the centered correlation is the raw correlation
   divided by X minus `(B-A) S_W(h)`, up to a vanishing error. When `2|W` and `h` is
   odd, both the local factor and the raw correlation vanish. At even lags,
   determining the actual raw correlation is still an arithmetic problem.
   A finite wheel removes only the Euler factors belonging to its primes.
   This statement about even-lag behavior is not an unconditional proof of
   the Hardy--Littlewood singular-series asymptotic.

3. **Growing moduli require new uniformity for mixed correlations.** The
   spectral baseline comparisons above are deterministic and avoid a PNT
   uniform in `W`. Using a growing wheel to identify actual prime-pair
   remainders, however, requires suitable uniform arithmetic information;
   fixed-modulus PNT results cannot simply be diagonalized with a prescribed
   rapid schedule.

4. **Rational resonances approach zero.** The deterministic baseline has
   modes `a/q`, `q|W`. As `W` grows, modes can enter the `1/log X` window.
   Condition (14) prices their total weighted mass and finite-cutoff leakage.
   A bare statement `W(X)->infinity` does not preserve the local statistic.

5. **FMZ/Pareto DPP estimates concern additional structures.** This analysis
   is for additive integer frequencies `e(nx)`. A prime-phase covariance
   estimate in logarithmic frequencies, or a Pareto--Mellin Gram operator,
   needs an actual bridge identifying the rows, normalization, centering,
   and observation window. A scalar trace or interval-mass estimate alone
   does not establish a determinantal kernel or Fredholm limit. For feature
   maps `A` and a baseline perturbation `B`, the generic trace-norm estimate

   \[
   \|(A-B)(A-B)^*-AA^*\|_1
      \le2\|A\|_{\rm HS}\|B\|_{\rm HS}+\|B\|_{\rm HS}^2
   \]

   is useful once those maps are identified. Proving its right side tends
   to zero at the required scale, and controlling the arithmetic centered
   rows, remain separate obligations. No conclusion about RH, GUE, PCC,
   or Hilbert--Polya follows from re-centering alone.
