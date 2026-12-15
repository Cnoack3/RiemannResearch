# Exact unfolding and the GUE₂ covariance of zeta zeros

**What is proved.** The actual occurrence statistic, its centered covariance
and a one-sided Fourier test give equivalent formulations of dyadic GUE₂.
The spectral tail is absolutely bounded by $K/B$ outside $(-B,B)$, uniformly
over all test widths. At shrinking widths the entire integral tends to zero.

**What remains open.** At each fixed positive rational width, the signed
integral on arbitrarily large fixed bands must have an arbitrarily small
eventual upper bound. None of the transfer theorems assumes RH, simplicity,
GUE, or the vanishing of ties.

## The actual pairs

Let $T<\gamma_i\le 2T$ enumerate the ordinates with **one label per
occurrence** and put $D=N(2T)-N(T)$. The identities below use $D>0$ and
ordered endpoints, which hold for all sufficiently large $T$. Write

$$
U(t)=\vartheta(t)/\pi,\qquad x_i=U(\gamma_i),\qquad
I=(U(T),U(2T)],\qquad \ell=U(2T)-U(T).
$$

[ExactDyadicUnfolding](Analysis/ExactDyadicUnfolding.lean) gives the signed
gap $x_j-x_i=\int_{\gamma_i}^{\gamma_j}\mu(t)\,dt$, with $\mu$ the smooth
counting density. On the whole block, for $a_T=\log(T/(2\pi))/(2\pi)$,

$$
|U(v)-U(t)-a_T(v-t)|\le K_0 |v-t|.
$$

This includes equality of the two heights. Define the factorial statistic

$$
P_T(f)=\frac1D\sum_i\sum_{j\ne i} f(x_j-x_i).
$$

For a height carrying $m$ labels, this retains $m(m-1)$ ordered contributions
at gap zero. The proof of `anchored_eq_ranks` identifies the original
multiplicity sum with this rank convention at the original logarithmic
scale $\log T/(2\pi)$. It uses `ranks_sum` in
[DyadicVariancePCC](Analysis/DyadicVariancePCC.lean).

The coordinate error is small relative to $a_T|v-t|$. To sum it,
[UnfoldedPairComparison](Analysis/UnfoldedPairComparison.lean) first
bounds the dyadic triangle by four times the prefix energy at height $2T$
and twice the width. The existing [second moment](Analysis/HighDilationBounds.lean)
then gives a bound $C(r+r^2)$ for each fixed $r\ge0$ at large heights.
For continuous tests vanishing at $|u|\ge R$, all relevant pairs have
$a_T|\gamma_i-\gamma_j|\le 2R$ eventually. A tent of width $2R+1$
dominates their indicator. Uniform continuity on $[-3R,3R]$ now suffices
to sum the errors. This is `factorial_sub_anchored` in
[UnfoldedCompactTests](Analysis/UnfoldedCompactTests.lean).

## The finite covariance and its endpoints

Let $\nu_T=\sum_i\delta_{x_i}-\mathbf 1_I\,dx$ and
$C_T(f)=D^{-1}\iint f(y-x)\,d\nu_T(x)\,d\nu_T(y)$.
For continuous integrable even $f$, the exact expansion is

$$
\begin{aligned}
 C_T(f)={}& f(0)+P_T(f)
 -\frac{2}{D}\sum_i\int_I f(y-x_i)\,dy\\
 &+\frac1D\int_{\mathbb R}(\ell-|u|)_+f(u)\,du.
\end{aligned}
$$

[CenteredPairCovariance](Analysis/CenteredPairCovariance.lean) proves the
finite-measure identity. [UnfoldedZetaCovariance](Analysis/UnfoldedZetaCovariance.lean)
specializes it to the actual zeros. The two mixed terms are equal by
evenness. The last term is the exact overlap of $I$ with a translate.

When $f$ vanishes at $|u|\ge R$, a row away from the two ends integrates
to $\int f$. The number of exceptional rows divided by $D$ tends to zero
by the local zero count on the first and last unit intervals in height.
Once $\ell\ge R$, the overlap numerator is exactly
$\ell\int f-\int |u| f(u)\,du$. Since $\ell/D\to1$,
[UnfoldedEndpointLoss](Analysis/UnfoldedEndpointLoss.lean) yields

$$
C_T(f)-P_T(f)\longrightarrow f(0)-\int_{\mathbb R} f(u)\,du.
$$

Thus `dyadicGUE2_iff_covarianceLaw` gives the full compact even-test
formulation with target $\delta_0-S(u)^2\,du$, where
$S(u)=\sin(\pi u)/(\pi u)$ and $S(0)=1$. The auxiliary kernel phase
cancels from its pair determinant. The arithmetic input here is the
actual counting measure, including off-line occurrences.

## The Fourier test

Set $t_r(u)=(r-|u|)_+$ and $\widehat t_r(\xi)=r^2 S(r\xi)^2$.
The measured amplitude and the target form factor are

$$
Z_T(\xi)=\sum_i e^{-2\pi i\xi x_i}-\int_I e^{-2\pi i\xi x}\,dx,
\qquad F(\xi)=\min(|\xi|,1).
$$

[TentSpectralPairing](Analysis/TentSpectralPairing.lean) proves the exact
Fourier identity for the difference of two finite positive measures.
[TentSineSpectrum](Analysis/TentSineSpectrum.lean) evaluates the model
integral in the same normalization. For $r\ge0$,

$$
\begin{aligned}
\int \widehat t_r(\xi)\frac{|Z_T(\xi)|^2}{D}\,d\xi &= C_T(t_r),\\
\int \widehat t_r(\xi) F(\xi)\,d\xi &= r + A(r) - r^2,\\
A(r)&=\int t_r(u)(1-S(u)^2)\,du.
\end{aligned}
$$

Write $W_r=t_{2r}-\tfrac32t_r$ and define

$$
H_{T,r}(\xi)=\widehat W_r(\xi)
 \left(\frac{|Z_T(\xi)|^2}{D}-F(\xi)\right),\qquad
E_T(r)=\int_{\mathbb R} H_{T,r}(\xi)\,d\xi.
$$

[UnfoldedSpectralDilation](Analysis/UnfoldedSpectralDilation.lean)
proves that $E_T(r)$ differs from the existing linear `dilationDefect`
by a quantity tending to zero for every fixed real $r\ge0$.
The exact covariance identities account for the diagonal before it
cancels. The unconditional bounds give, for some $K>0$ and each fixed $r$,

$$
-\frac{\pi^2(2r)^4}{18}
\le \liminf_{T\to\infty} E_T(r)
\le \limsup_{T\to\infty} E_T(r)
\le K(r+r^2).
$$

The lower bound uses positivity of the physical pair weight and the
quartic upper bound on the sine triangle. The upper bound permits a
positive error at fixed $r$.

## What the uniform estimates remove

[UnfoldedSpectralEnergy](Analysis/UnfoldedSpectralEnergy.lean) proves a
bound with one height threshold for every $0\le d\le1$,

$$
\int \widehat t_d(\xi)\left(\frac{|Z_T(\xi)|^2}{D}+1\right)d\xi
  \le K_1 d.
$$

Indeed $t_d\le d\,t_1$ pointwise, the mixed terms in the covariance are
nonpositive for this test, and the background contributes at most
$(\ell/D)d^2$. Applying the bound at $r$ and $2r$ yields

$$
\int |H_{T,r}(\xi)|\,d\xi \le \tfrac72 K_1 r
\qquad (0\le r\le 1/2).
$$

Consequently $E_T(r(T))\to0$ for every eventually nonnegative $r(T)\to0$.
This controls the unscaled integral. Dividing by $r(T)$ would leave a
bounded error and would require a sharper argument to eliminate ties.

[UnfoldedSpectralTail](Analysis/UnfoldedSpectralTail.lean) proves the
absolute tail estimate simultaneously for every $r\ge0$ and $B\ge1$.
On $B\le|\xi|<2B$ choose $d=1/(4B)$. Then
$|\sin(\pi d\xi)|\ge1/2$, so $\widehat t_v\le4\widehat t_d$ for every
width $v$. This majorizes $|\widehat W_r|$ by $10\widehat t_d$ on the
shell. Summing the geometric series gives

$$
\boxed{\displaystyle
 \int_{|\xi|\ge B}|H_{T,r}(\xi)|\,d\xi\le \frac{5K_1}{B}.}
$$

## The remaining one-sided comparison

By `dyadicGUE2_iff_spectralUpper`, full dyadic GUE₂ is equivalent to
$\limsup_{T\to\infty} E_T(r)\le0$ for every fixed rational $r>0$.
By `dyadicGUE2_iff_bandUpper` the precise remaining condition is

$$
\begin{gathered}
\forall r\in\mathbb Q_{>0},\quad \forall \varepsilon>0,\quad
\forall A\in\mathbb R,\quad \exists B\ge A,\quad \exists T_0,\quad
\forall T\ge T_0,\\[2mm]
\int_{|\xi|<B} H_{T,r}(\xi)\,d\xi\le \varepsilon .
\end{gathered}
$$

For the sufficient direction choose $A$ large enough to make the absolute
tail at most half the tolerance. Apply the band estimate with the other
half. The same error bound proves the converse. The cutoff is fixed before
the height goes to infinity. Frequencies between $1$ and $B$ still enter
this comparison, and the transform of $W_r$ changes sign there for
sufficiently large $B$. A bound for a single low-frequency interval would
leave that part of the arithmetic comparison unresolved.
