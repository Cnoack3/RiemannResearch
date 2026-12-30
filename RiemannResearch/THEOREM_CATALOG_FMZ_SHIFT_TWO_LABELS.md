# Shift-two FMZ sums on labeled zeros

Source: the supplied FMZ research agenda §1 and *FMZ Multi-Prime Limits* §§25–26.

[Lean source](Analysis/FMZShiftTwoLabels.lean) in namespace
`RiemannResearch.Analysis.FMZShiftTwo`.

## Finite results

* `actual` specializes the exact sinc-squared row to the positive zeta-zero copies up to (2X+3)².
* `distinct_phases` separates cosine difference and sum phases. `off_diag` removes only the matching index.
* `flux_step`, `cancel_step` and `cancel_bound` give discrete summation by parts with both endpoints and the full coefficient at every exact alias.
* `branch_bound` and `trim_bound` bound a selected discarded family by iterated discrete variations. The selector may use the two ordinates without identifying labels.
* `parity_row` and `split_phase` retain both diagonals, both phase branches and all discrepancies for an arbitrary replacement row. None requires simplicity.

## Conditional research reduction

`near_margin_iff` transfers a cofinal strict margin between the actual sum and a short sum given a limit of their difference. It does not assert that limit or a positive margin.

* **Open in Lean**. Supply the parity comparison, mode estimates, and diagonal asymptotics in [the paper argument](Analysis/FMZShiftTwoLabels.md).
* **Open in Lean**. The [opposite logarithmic terms](Analysis/FMZShiftTwoPhases.md) and their numerical sign certificate are paper and integer-arithmetic calculations.
* **Open analytically**. Obtain a fixed positive excess over Si(2π)/(2π) − 2 for the short difference sum without using a lower bound for prime pairs.

## Signed filters with shrinking support

* `average_phase` keeps both sine and cosine coefficients for finite signed averages.
* `filter_support` erases the part outside a prescribed common support of both coefficients.
* `calibrate` proves the exact simultaneous normalization for two linear functionals and records the signed residual.
* `shrinking_margin_iff` transfers the strict target given the comparison with the continuously averaged statistic.
* **Paper under RH**. [Continuous interpolation and the triple-logarithmic window](Analysis/FMZShiftTwoWindow.md) and [Chebyshev compression to shrinking gaps](Analysis/FMZShiftTwoShrinking.md). The analytic estimates are not Lean declarations. The strict sign remains open.

## Uniform primorial residual at shift two

[PrimorialProjectionRate.lean](Analysis/PrimorialProjectionRate.lean) in
`RiemannResearch.Analysis.PrimorialProjection` continues the
[finite projection](Analysis/PrimorialProjection.md).

**Conditional research reduction.** For every integer $k\ge2$,
`uniform_residual_of_GRH` bounds the error by $Kq\log^k X/\sqrt X$
for all sufficiently large $X$ and all $q^4\le X$ with $q>0$. Both $K$ and the
threshold precede the modulus. Separate rows are allowed. The proof uses
the exact empirical split, derives both AP bounds and absorbs the incomplete
period and proper powers. `UniformResidual.wheel_rate` gives the Euler product
in big-O notation. `primesThrough_tendsto` handles the cutoff $p\le y$.

* `fmz_primorial_of_GRH` proves the stated approximation at $k=3$, the eventual
  lower bound $-2C_2-\varepsilon$ for each $\varepsilon>0$, and the fixed
  positive margin equivalence for the original sinc-squared row.
* `band_uniform_of_GRH` proves the stronger rate with $k=2$ for the smooth band.
  Its row bound is supplied by `band_error`.
* **Open as an input.** Dirichlet GRH is a hypothesis for both applications.
* **Open for the original row.** Prove its uniform pointwise FMZ estimate
  from RH. The residual estimate itself is now a conclusion.
* **Open analytically.** Establish a positive margin. The equivalence alone
  gives no lower bound on the number of twin pairs.

## TP-06 and the signed primorial correction (Mixed paper-4533)

Source in [PrimorialParity.lean](Analysis/PrimorialParity.lean), namespace
`RiemannResearch.Analysis.PrimorialProjection`. Let $q=2m$ with $m$ odd,
$8m\le X$, and write $a_n,b_n$ for the actual class sizes at $n$ modulo
$2m,m$, respectively, in $(X,2X]$. Denote the empirical residual by $r_d$.

### Established identities and equivalences

* `parityResidual_eq` proves, for rows vanishing on even sites,
  \[
  r_m\left(\frac{b}{b-a}f,g\right)
  -r_{2m}\left(\frac{a}{b-a}f,g\right)=X^{-1}\sum_{X<n\le 2X} f(n)g(n).
  \]
  At odd sites the two class sums of $g$ coincide. The two terms involving
  that common sum cancel exactly. This also handles incomplete periods.
* `clippedLog_eq` reads the prime logarithm from a row $B$ within
  $(\log X)/8$ of $1-\Lambda$ on $X<n\le 2X+2$. Clamp
  $4(1-B(n))-\tfrac52\log n$ to $[0,\log n]$. The result vanishes on every
  nonprime, including powers of exponent at least two.
* `signedWheel_eq` and `signed_bridge` identify the resulting signed
  covariance with $W_X$ and with the original corrected residual minus
  the full signed row error, when $q^4\le X$ and the row margin holds.
  Specifically, put $u=1-B$, $v(n)=u(n+2)$, $L=\Lambda$ and $R(n)=L(n+2)$.
  With the unnormalized block inner product and empirical projection $P_q$,
  the term subtracted from `corrected` is
  \[
    \frac{\langle u,v\rangle-\langle L,R\rangle}{X}
      -\frac{\langle P_qu,P_qv\rangle-\langle P_qL,P_qR\rangle}{X}.
  \]
  Both differences matter. `signed_gap` gives the alternative of zero
  or at least $(\log X)^2/X$.
* `band_signed_eventually` supplies the equality for the smooth spectral
  row, uniformly in the allowed wheels, without a zero hypothesis.
  `threshold_iff`, `twins_iff_W` and `twins_iff_signed` show that strict
  positivity on arbitrarily large blocks is equivalent to the corresponding
  one-pair inequality and to infinitely many twins.

### Conditional research reduction and open obligations

* `sinc_signed_eventually` uses the uniform pointwise FMZ input for the
  sinc-squared row. Derivation of this input from RH remains **open** here.
* **Open (TP-06).** Prove strict positivity of the displayed difference for
  the clipped smooth row and its shift by two on arbitrarily large blocks.
  The identity eliminates the projection error. It allows exact equality
  of the two residuals on every block with no twin start. No hypothesis on
  zeros in paper-4533 is used as a substitute for this strict inequality.

## Signed jump rigidity (Mixed TP-06, papers 4551 and 4553)

[SignedJumpRigidity.lean](Analysis/SignedJumpRigidity.lean) uses the
unit-width Perron readings in [DirichletContourReadout.lean](Analysis/DirichletContourReadout.lean).
The jump retains the pole, zeros with analytic multiplicities and the signed
left integral. Write $J_\chi(m,j)$ for its real part after multiplication
by $\chi(m^{-1})$ in the residue ring, and use conductor one on the left.
The observable is
\[
  d_j(n)=n\big(J_\chi(n+2,j)-J_{\mathbf1}(n,j)\big).
\]
Here $j$ is a common index into the two contour exhaustions. The heights
may differ. Only the signed difference is passed to the window.

### Established arithmetic and Fourier lemmas

* `separation` works for $n\ge32$. Write $a,b$ for the bases of
  the limiting logarithms at $n,n+2$. A prime site has its full base.
  A nonprime site has base at most its square root, possibly 1.
  At a twin start, $7/4\le n\log(b/a)\le2$. Otherwise a positive
  difference is at least 4. Indeed, for a composite right site with
  $b>a$, $n\log(b/a)\ge n/b\ge4$. If only the left site is composite,
  $b\ge2a$.
* `density_sign`, `inversion` and `spectrum_eq` give the absolutely
  convergent Fourier representation at each finite contour index.
  For $T_v(x)=(v-|x|)_+$ the plateau is
  $2(T_1-T_{1/2})(x-2)$. The density $2(\widehat T_1-\widehat T_{1/2})$
  is positive at frequency 0 and negative at 1. The mixed phase
  multiplies the two oppositely oriented jump phases and the translation
  phase $e^{-4\pi i\xi}$.

### Conditional research reduction under Dirichlet GRH

* `jump_limit`, `actual_window` and `window_iff` prove that for
  $q<n+2$ and $n\ge32$, the jump eventually lies in $(1,3)$ precisely
  at twin starts. It lies in $[3/2,5/2]$ there.
* `mass_eq`, `signed_recovery` and `spectral_recovery` identify the
  integral divided by $X$ with $W_X$ and the signed residual in paper-4551.
  The block is fixed before the common contour index is taken sufficiently
  large. The character modulus $q\le X+2$ and the primorial modulus
  $Q^4\le X$ are independent.
* `sign_change_without_hit` proves arbitrarily large opposite signs
  on sites two apart with zero plateau at both sites and the intervening
  integer. It uses primes $p\equiv7\pmod{15}$ so that $5\mid p-2$ and
  $3\mid p+2$. This rules out an intermediate-value argument on the sites.
* **Open.** GRH is a premise of the contour limit. Even granting it,
  `cofinal_iff` leaves the occurrence of the window at arbitrarily
  large integers open. Ordinary sign changes do not supply that assertion.

## Finite mixed harmonics (Mixed TP-06, papers 4567 and 4569)

[JumpHarmonics.lean](Analysis/JumpHarmonics.lean) uses the two contour
jumps from [SignedJumpRigidity.lean](Analysis/SignedJumpRigidity.lean).
Write $u_j(n)=J_\chi(n+2,j)-J_{\mathbf1}(n,j)$, before scaling by $n$.
Here $X<n\le 2X$ and the character modulus is $q\le X+2$.

### Established arithmetic and Fourier lemmas

Set $K=\lceil4\log X\rceil$, $N=64K^2$. The size conditions in `Scale`
hold eventually by `enough_room`. The following bounds apply to the
limiting log readings.

* `exponent_gap` uses the exponents of the two prime powers. Suppose
  the nonzero readings are $a,b$, so $ra=\log n$ and $sb=\log(n+2)$
  for integers $r,s\ge1$. Then
  \[
    s(b-a)=(r-s)a+\log(1+2/n).
  \]
  If $r=s$ the scaled jump is in $(0,2]$, which forces a twin by the
  earlier separation theorem. Otherwise $a\ge1/2$ and $s\le2K$ keep
  the difference away from zero. At every non-twin, $u=b-a$ is zero
  or $16K|u|\ge1$. This includes sites with zero readings.
* Put $t=u/(2K)$, and let $A(t)$ be the mean of $\cos((2i+1)t)$
  for $0\le i<N$. `packet_identity` gives $2N\sin(t)A(t)=\sin(2Nt)$.
  The response is
  \[
     (16KX\sin(t)\,A(t)^{4K})^2 .
  \]
  `near_response` and `far_response` bound it below by 1 at a twin
  and above by $X^{-4}$ elsewhere. The factor $\sin^2(t)$ removes zero
  differences.
* `test_eq` and `finite_grid` express the response sum using only
  $M_z=\sum_n\cos(zu_j(n)/(2K))$ for $|z|\le1024K^3+2$. In each of
  $8K$ steps average the sequence over translates by $\pm(2i+1)$ for
  $0\le i<N$. Multiply the final value at index 0 minus the value at 2 by
  $(16KX)^2/2$. All sites use the same set of frequencies.

* `test_bound` propagates a uniform absolute error $\varepsilon$ in the
  moment values to at most $(16KX)^2\varepsilon$ in the test. The repeated
  averaging steps do not amplify the input errors.

### Conditional research reduction under Dirichlet GRH

* `lattice_limit` recovers the integer exponent relation from the
  contour theorem, including the case of a missing Euler factor.
* `hit_iff` and `integral_iff` prove that the test exceeds $1/2$
  exactly when the normalized integral of paper 4567 reaches
  $(\log X)^2/X$, eventually in $j$ at each admissible fixed block.
  The frequency bound concerns the raw jump variable. It gives no
  effective truncation height for the zeros. `stable_hit_iff` allows an
  absolute test error at most $1/8$.
* **Open.** Granting GRH, `twins_iff` still requires the strict
  finite comparison on arbitrarily large blocks. Nonnegativity alone
  does not yield the required lower bound.

## Non-twin contribution to the mixed cosine drop (Mixed TP-06, papers 4589 and 4591)

Module [JumpNonTwin](Analysis/JumpNonTwin.lean), namespace
`RiemannResearch.Analysis.JumpNonTwin`. Use the statistic of
`JumpHarmonics` with $K=\lceil4\log X\rceil$, $N=64K^2$. Let
$S_X=\{X<n\le2X:15\mid n+2\}$. No element starts a twin.

### Established arithmetic and Fourier lemmas

* The packet identity at $t=-\Lambda(n)/(2K)$ has numerator
  $-\sin(64K\Lambda(n))$. If its absolute value is at least
  $1/(4096K^3)$, then $|\sin t\,A(t)|\ge1/(524288K^5)$.
  Since $|\sin t|\le1$, `response_lower` bounds the response below by
  $B=(16KX)^2(524288K^5)^{-8K}$ at any such site on an admissible scale.
* The phase count uses $n=p^r$ with $r\le2K$. At a failing site with
  nonzero weight, $64K\log n$ lies within $1/(1024K^2)$ of a multiple
  of $\pi$. For the same multiple two sites differ by at most
  $X/(16384K^3)$. Label the sites by that multiple and their residue
  modulo $1+\lfloor X/(8192K^3)\rfloor$. The labels are injective.
  Once $8192K^3\le X$, the failing sites contribute at most $X/32$
  in von Mangoldt weight.

### Conditional research reduction under Dirichlet GRH

* The progression bound gives $\sum_{n\in S_X}\Lambda(n)>X/16$
  eventually. Thus `many_survive` gives more than $X/(32K)$ surviving
  sites on every sufficiently large block.
* `partial_tendsto` takes the contour limit at fixed $X$ and character.
  The right jump tends to zero since $3$ and $5$ both divide $n+2$.
  The conductor-one left jump tends to $\Lambda(n)$.
* For all sufficiently large $X$, every modulus and character, and then
  all sufficiently large contour indices $j$, `actual_bounds` gives
  $0<XB/(64K)<T_{S_X}<2/X^3$ and $T_{S_X}\le T_X$. Here $T_{S_X}$
  is the contribution of $S_X$ at the actual contour index.
  `positive_drop` gives the strict inequality between the two averaged
  cosine coefficients for the full block.
* **Open.** The drop must exceed $(16KX)^{-2}$ on arbitrarily large
  blocks to obtain $T_X>1/2$. The entire contribution proved positive
  here is below the one-pair threshold.

## Two averaging depths for the full background (Mixed TP-06, papers 4613 and 4630)

Module [JumpDropRatio](Analysis/JumpDropRatio.lean), namespace
`RiemannResearch.Analysis.JumpDropRatio`. In the notation of paper 4589
set $\Delta_h=(P^hM)(0)-(P^hM)(2)$ and $T_h=(16KX)^2\Delta_h/2$.

### Established arithmetic and Fourier lemmas

* `early_eq`, `factor` and `split` give the exact decomposition at both
  depths. Write $T_{iK}=P_i+B_i$ for the sums over twins and non-twins,
  respectively. The two site responses satisfy $R_8=R_6 A(t)^{2K}$.
  The observable uses only the original mixed coefficients. The two
  filters in the decomposition are used in the proof.
* `far_pair` bounds $R_6$ by $X^{-2}$ and $X^2R_8$ by $R_6$ at a
  limiting non-twin. At a twin, `near_pair` gives $R_8\ge 1$ and
  $R_8\ge(1-1/(64K))R_6$. These estimates use the gap and small phase
  hypotheses from `JumpHarmonics`. Its helpers `site_bounds`,
  `sin_bound`, `walk_local` and `walk_moments` are now public.
* `signed_grid` uses only $|z|\le1024K^3+2$ for
  $X^2\Delta_{8K}-2\Delta_{6K}$. No marginal spectra are needed.

### Conditional research reduction under Dirichlet GRH

For all sufficiently large $X$, let $K=\lceil4\log X\rceil$ and take
any character of modulus $q\le X+2$. The following hold for every
sufficiently large common contour index, which can depend on the block
and character.

* `background` uses the positive part of paper 4613 to absorb finite
  contour errors, including at zero-limit sites. It gives
  $0<B_8<2B_6/X^2$ and $B_6<2/X$ on the entire non-twin set.
  `bracket` bounds the twin contribution strictly between
  $T_{8K}-2T_{6K}/X^2$ and $T_{8K}$.
* `actual_separation` places $\Delta_{8K}/\Delta_{6K}$ in $(0,2/X^2)$
  on empty blocks and in $(1-1/K,1]$ on occupied blocks.
  `decision` proves strict negativity of the signed comparison on empty
  blocks and equivalence of positivity with $\Delta_{8K}>(16KX)^{-2}$.
  The denominator can be tiny. These are exact-data estimates.
* **Open.** By `signed_iff`, forcing $X^2\Delta_{8K}>2\Delta_{6K}$
  on arbitrarily large blocks would establish twin-prime infinitude.

## A filtered log-zeta correlation (Mixed TP-06, papers 4630 and 4640)

Module [LogZetaTwinBand](Analysis/LogZetaTwinBand.lean), namespace
`RiemannResearch.Analysis.LogZetaTwinBand`.

### Established Euler and Fourier identities

* Let $a(n)=\Lambda(n)/\log n$ for $n>1$, zero otherwise.
  `exp_coeff` and `log_star` implement $\exp_*a=\mathbf 1$ and
  $\log_*\mathbf 1=a$ for Dirichlet convolution on positive integers.
  The proofs use the triangular recurrence in `MidpointDetector`.
* `euler_log` and `vertical` identify the Euler branch $L$ of
  $\log\zeta$ and its real part. With $e_\xi(x)=\exp(2\pi i\xi x)$ and
  the signed density $\rho$ of `SignedJumpRigidity`, `sample_coeff`
  and `sample_log_star` give, for $2\le n\le H-1$,
  \[
  a(n)=n^2\int_{\mathbb R} L(2+2\pi i H\xi)e_\xi(H\log n)\rho(\xi)\,d\xi.
  \]
  This uses absolute convergence on the line of real part two.
* `filtered_eq` recovers the finite polynomial $Q_X$ on $X<n\le 2X+2$
  from these values at $H=2X+3$, excluding proper powers before
  squaring. Its nonzero terms are $e_\xi((2X+2)\log p)/\sqrt p$.
  The critical-line weight is applied to a finite sum.
* `integral_eq`, `diagonal` and `term_pos` expand the real part of
  $\int |Q_X(\xi)|^2e_\xi(-3)\rho(\xi)\,d\xi$. For $X\ge3$, the
  multiplier is positive on ordered prime pairs exactly at gap two.
  `log_positive_iff` therefore detects a twin start in $(X,2X]$,
  including the right boundary. `cofinal_iff` is unconditional.

### Conditional research reduction under Dirichlet GRH

* `transfer` and `log_transfer` compare the same block with the original
  contour statistic for each fixed character and sufficiently late
  contour indices. No shifted-variance asymptotic is assumed.
* **Open.** The integral annihilates the diagonal. Its strict positivity
  on arbitrarily large blocks still requires control of the off-diagonal
  terms. The Euler identities alone impose no such conclusion here.

## Four centered triangular statistics (Mixed TP-06, paper 4664)

Module [RodgersTwinBand](Analysis/RodgersTwinBand.lean), namespace
`RiemannResearch.Analysis.RodgersTwinBand`.

### Established finite and Fourier identities

* `kernel` combines the four normalized triangles of widths
  $2,5/2,7/2,4$ with coefficients $4,-5,-7,8$. Their sum vanishes on the
  diagonal and equals the sum of the two reflected windows of
  `LogZetaTwinBand`.
* Use the filtered atoms $p^{-1/2}$ at $(2X+2)\log p$ with
  $X<p\le2X+2$. At each width $a$, let $V_a$ be the Fourier energy of
  their difference from any finite positive measure $\nu$, weighted by
  the Fourier transform of $(1-|u|/a)_+$. Let $H_a$ be the two mixed
  triangle integrals minus the background self-integral. Denote the
  four-term linear combination above by $L$.
* `centered_identity` gives $L(V)+L(H)=2\mathcal C_X$ exactly for
  the filtered correlation on the same block. `crossing` gives
  $L(V)>-L(H)$ iff the block has a twin for $X\ge3$. `cofinal`
  permits varying the centering measure with the block.

### Open arithmetic estimate

* Prove $L(V)>-L(H)$ for unbounded $X$. The triangular kernels are
  motivated by [Rodgers, Theorem 2.4 and (10), (13)](https://brad-rodgers.github.io/gueandarith.MMJ.03312024.pdf).
  His comparison with ordinate GUE is a normalized fixed-test statement.
  The dyadic band here shrinks in $\log p/\log T$, where $T=(2X+2)/a$.
  The formal proof invokes no GUE assumption and makes no claim of a
  lower bound from that comparison. The paper estimate for unfiltered
  prime powers and the smooth background is outside this formalization.

## Characteristic two and the primorial residue mask (Mixed TP-06)

Module [PrimorialFrobeniusMask](Analysis/PrimorialFrobeniusMask.lean),
namespace `RiemannResearch.Analysis.PrimorialFrobeniusMask`.

### Established finite identities

* `invert` proves that the off-diagonal all-ones matrix on an
  even-sized alphabet is its own inverse in characteristic two.
  For an odd prime this applies to the local unit group after relabelling
  the unique excluded residue.
* `trivial_stabilizer` and `factor_kernel` concern a product of groups
  with one forbidden value per coordinate, each with a permitted alternative.
  If an onto homomorphism $\pi$ supplies those coordinates and the exact
  predicate factors through a group label $\rho$, then
  $\ker\rho\subseteq\ker\pi$. Applying this to Frobenius classes via
  Chebotarev is a separate paper argument.
* `odd_neighbor` and `odd_cofinal` show that at a twin start above
  three one of the neighboring dyadic counts is odd, and that unbounded
  odd counts are equivalent to twin infinitude. `binary_rank` identifies
  odd overlap with a masked-copy rank increase congruent to two modulo
  four, even over the binary field. The ranks are natural numbers.

### Open arithmetic estimate

* Obtain unbounded odd counts. No theorem here derives that conclusion
  from Dedekind GRH, from a field-degree bound or from invertibility.
  The effective Chebotarev comparison and the proper-power estimates
  are not used as formal inputs.

## A stationary cross-correlation with distinct offsets (Mixed TP-06, paper 4692)

Module [StationaryTwinAnchors](Analysis/StationaryTwinAnchors.lean),
namespace `RiemannResearch.Analysis.StationaryTwinAnchors`.

### Established fixed-block limits

* For $X\ge3$, put $\tau_n=2\pi/\log n$ for $X<n\le2X$.
  `separated` and `periodic` show that the offsets $\tau_n$ and
  $2\tau_n$ are disjoint, injectively indexed and leave the phases
  unchanged. The first list uses prime $n$ and the second uses prime
  $n+2$. Both phases use **the start frequency** $\log n$.
* `expansion` gives the exact two-list formula at finite height.
  `actual_limit` proves that the mean over actual positive zeta
  ordinates with multiplicity tends, at fixed $X$ and lag $h$, to
  $\sum_{X<p\le2X,\ p+2\ {\rm prime}}p^{ih}$ over primes $p$.
  `at_zero` specializes the limit to the exact dyadic twin count.
  The proof uses count-normalized fixed-frequency cancellation, with
  no domain-specific assumptions.

### Scope and open step

* The sampled centers are actual ordinates. The evaluations are at
  translated heights. The stationarity argument on the prime torus,
  the RH replacement by nearby distinct ordinates and the finite Walsh
  quadrature are on paper. There is no interchange of the height and
  block limits. It remains open to force positive mass in this fixed
  row for arbitrarily large blocks.

## Mixed square–cube mass on the shift-two row (Mixed TP-06, paper 4712)

Module [SquareCubeMass](Analysis/SquareCubeMass.lean),
namespace `RiemannResearch.Analysis.SquareCubeMass`.

### Established identities

* For fixed $X\ge3$, lag $h$ and any weight $w$, `expansion` and `actual_limit`
  evaluate the multiplicity-weighted average at positive zeta ordinates.
  The two arms have amplitudes $\sqrt{\Lambda}$ and respective frequencies
  $\log(n^3)/3,\log(m^2)/2$. The limit is exactly
  $\sum_{X<n\le2X}\Lambda(n)w(n^3,n^2)n^{ih}$. No hypothesis on the
  zeros is needed. The height limit is taken with the block fixed.
* `orientation` and `character_limit` recover $\chi(n)$ from
  $\chi(n^3)\overline{\chi(n^2)}$, including nonunits.
* Put $S(X,q)=\sum_{X<n\le2X}\Lambda(n)1_{(n^3+2n^2,q)=1}$.
  `mass_limit` gives this zero-lag limit. For the product $Q$ of all
  primes through $\sqrt{2X+2}$, including 2, `full_gate` and `full_mass`
  give exactly the sum of $\log p$ over twin starts. This removes all
  proper powers before estimation. `full_iff` proves cofinal positivity
  for $Q$ equivalent to infinitely many twin primes.
* `overlap` gives a finite support identity. Two tests omitting different
  primes from $Q$ have exactly the twin starts in common.
* `dilation_bound` and `no_fixed_dilation` test a direct application of
  [OpenAI, Theorem 3.1](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026).
  If both $sp$ and $tp$ are within $1/2$ of $p$ and $t\ge(1+d)s$,
  $d>0$, then $2pd\le 2+d$. No unbounded sequence of such labels
  survives a fixed relative dilation. This is a restriction on tracking
  an individual integer, without any claim about arbitrary unions.

### Conditional research reductions

* With Dirichlet GRH, `mass_estimate` has error at most
  $G(q)\cdot\mathrm{progressionBudget}(C,X,q)$ about $G(q)X/\varphi(q)$.
  Here $G(q)$ counts classes $a$ for which $a,a+2$ are units.
  The class $-1$ always qualifies. `prime_error` bounds the contribution
  of all nonprime starts by $\psi(2X)-\theta(2X)$.
* `small_moduli` and `quarter_positive` (Dirichlet GRH) give at least
  $G(q)X/(2\varphi(q))$ on prime starts alone for sufficiently large
  $X$ with $1\le q\le X$ and $Aq\sqrt X\log^2 X\le X$, for some fixed $A>0$.
  In particular both masses are positive uniformly for $q^4\le X$.
  This bound restricts the entire modulus.
* `one_deletion` assumes `ChenInput`. For every $B$, some block $X>B$
  has positive prime mass with every test, or after omitting just one
  prime $a>B$. Choose $X=\lfloor(p+1)/2\rfloor$. If $p+2=ab$ with
  $a<b$ prime, then $b^2\ge ab+b>2X+2$. For a square, only the one
  prime $a$ needs to be omitted. The rough semiprime input follows on
  paper from [Green and Tao, Theorem 6.1](https://arxiv.org/abs/math/0405581).

### Open obligations

* Dirichlet GRH and the Chen input are hypotheses in the indicated
  declarations. The latter is a published theorem in the required
  qualitative form, without a Lean proof in this development.
* Prove cofinal positivity **with every test present**. The estimates
  above do not force a shared start in two distinct relaxed rows.

## Stationary height schedules and the TP-06 departure test

Mixed paper-4790, building on papers 4692, 4712 and 4767. All cutoffs
count positive zero ordinates with multiplicity. Write $s(X)=X/\log X$
for $X\ge3$. The final results are in
[StationaryRound](Analysis/StationaryRound.lean), namespace
`RiemannResearch.Analysis.SharpStationary`.

### Exact identities and unconditional bounds

* [SignedSharp](Analysis/SignedSharp.lean) proves `signed_identity` and
  `signed_landau`. Removing the signed vertical-line term reduces the
  contour error to $O(\log(T+3)+1/(2-x))$ for $1<x<2$.
  [GammaAverage](Analysis/GammaAverage.lean) bounds its real integral on
  $[U,2U]$ by $18U/u$ when $u>0$, $U\ge10$ and $\log U\le Uu$.
* [StationaryPrimeGap](Analysis/StationaryPrimeGap.lean) proves `prime_gap`
  and `shift_gap` by a sieve upper bound. Both reciprocal-gap sums are
  $O(s(X))$. [StationarySupport](Analysis/StationarySupport.lean) includes
  proper prime powers. [StationaryCorner](Analysis/StationaryCorner.lean)
  bounds the sum of $1/(2\min(n,m)-\max(n,m))$ on any subrectangle by
  twice the sum of its side cardinalities.
* [StationaryArms](Analysis/StationaryArms.lean) retains the two Mangoldt
  amplitudes and gives the exact signed errors after a general kernel
  subtraction. [SelectedStationary](Analysis/SelectedStationary.lean) and
  [SelectedRecovery](Analysis/SelectedRecovery.lean) use the signed real
  integral and the maximum jump to select a height, including multiplicity.

### The coupled tensor probes

In namespace `RiemannResearch.Analysis.StationaryTensor`,
[TensorRank](Analysis/TensorRank.lean) and
[TensorLabel](Analysis/TensorLabel.lean) compute the actual copy-matrix
ranks over the binary field. The input to both masks is one label with a
dummy value. `label_count` identifies the rank excess with the twin count.
[TensorWire](Analysis/TensorWire.lean) compares a Kronecker product with
its restriction to the diagonal input. The shared-bit log-rank loss is
$\log 2$ precisely on each common active coordinate.

[StationaryTensor](Analysis/StationaryTensor.lean) identifies the weighted
rank loss with the full logarithmic mass times $\log 2$. The integer
rank moments give the five-residue and adjacent-drop tests unconditionally.
Under RH the two original signals recover the shared-label excess at the
uniform and selected scales. `uniform_sharp_mixed` bounds the pairwise
total variation by $O(WX^2/T)$ for off-diagonal weights of norm at most
$W$. This gives the corresponding unnormalized shared-bit approximation
in `recover_wires`. These finite matrix arguments use no external
geometric comparison theorem.

### Consequences assuming RH

* [SharpStationary](Analysis/SharpStationary.lean) gives `quadratic_round`
  and the finite comparison with the five first moments (`five_labels`,
  `departure`). [BiasEstimate](Analysis/BiasEstimate.lean) controls the
  normalized signed term and the residual separately.
  [StationaryHeights](Analysis/StationaryHeights.lean) proves `uniform_sharp`
  for every real lag, all sufficiently large $T$, and $3\le X\le T$.
  The original stationary and log-normalized full square–cube samples
  differ from the exact spectrum by $O(Xs(X)/T)$. After the explicit
  correction, the bound for both becomes $O(s(X)^2/T)$.
* `quadratic_rate` gives $O(1/\log Y)$ at $Y^2$ simultaneously through
  $Y$. For every $3\le X\le Y$, `sharp_round` suffices at every
  $T\ge C Y s(Y)$ and `corrected_round` at every $T\ge C s(Y)^2$
  for the corrected samples. Both recover the integer at zero lag.
* [SignedIntegral](Analysis/SignedIntegral.lean) and
  [SelectedGlobal](Analysis/SelectedGlobal.lean) yield `selected_round`.
  For every $X\ge3$ and $U\ge C s(X)^2$, each original real measurement
  rounds correctly somewhere in $[U,2U]$. The two witnesses may differ.
  This is an existence theorem. No claim of an algorithmic tie-breaking
  rule or optimality is needed for it.

### Remaining arithmetic obligation

These bounds allow the recovered integer to be zero. Neither the five
moment test nor the adjacent-block drop supplies arbitrarily late positive
counts. TP-06 remains open.

## Stationary recovery on growing blocks (TP-06)

Module [GrowingStationary](Analysis/GrowingStationary.lean),
namespace `RiemannResearch.Analysis.GrowingStationary`.

### Established contour and summation results

* `other_gap`, `two_kernel` and `separated_landau` isolate the prime 2
  over the entire open band $1<x<2$. With $L=\log(T+3)$, the centered
  Landau sum is $O(L^2+(1+1/\log x)L+1/(2-x))$ unconditionally.
* `stationary_error_expansion` and `mixed_error_expansion` retain the
  exact finite empirical errors. `row_bound` sums both reciprocal gaps.
  `mixed_tv_le` keeps the two square-root Mangoldt factors by symmetry.
  `countGate_spectrum` identifies the normalized full-gate diagonal.

### Conditional research reduction

* Assuming RH, `uniform_rows`, `uniform_stationary` and `uniform_mixed`
  give a common large-height range independent of the block. The uniform
  lag error is $O(X^2(L+\log X)/T)$ for the stationary arms. The mixed
  total variation bound has the same order times the off-diagonal weight
  bound, even with weights depending on the block and height.
* `simultaneous`, `simultaneous_round`, `mixed_round` and `all_blocks`
  give recovery by rounding the real part at zero lag for every
  $3\le X\le Y$ at one height $Y^2\log^2Y$ for all sufficiently large $Y$.
  The mixed count uses `countGate`. The original full gate measures log mass.
* Open inputs and conclusions remain separate. RH supplies the transfer
  from centered zeros to ordinates. TP-06 still requires positive counts
  on arbitrarily late blocks. Neither estimate gives this lower bound.

## Joint wire interaction and arithmetic detection (Mixed TP-06, paper 4738)

Module [TwinWireInteraction](Analysis/TwinWireInteraction.lean),
namespace `RiemannResearch.Analysis.TwinWireInteraction`.

### Established identities

* `sizes` evaluates the two finite output alphabets with one shared input bit.
  `interaction` gives $J(q)+J(r)-J(q,r)=(\log 2)S_{\rm pr}(X,qr)$
  without assuming coprimality. This is the finite wire model of
  [OpenAI, sections 4 and 8](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
  The module computes image sizes directly.
* `partial_interaction` restores any finite set of tests from two different
  omissions. `full_interaction` restores the complete primorial through
  $\sqrt{2X+2}$ and `cofinal` equates frequent strictness with twin infinitude.
* In a prime-start row omitting $a$, multiplication by $p+2$ modulo $a$
  kills precisely the private coordinates (`live_iff`). If $B_a$ sums $p+2$
  on this row and $A$ sums it on twin starts, `moment_split` gives
  $B_a=A+a k_a$ with $k_a$ natural. `moment_mod`, `moment_bound`,
  `strict_moment` and `crt_strict` show that for any collection of tested
  primes with product greater than $X(2X+2)$, strictness is equivalent to
  at least one of the integer moments being nonzero modulo its omitted prime.
* `two_losses` keeps the double-counted loss explicitly. `many_losses`
  bounds the loss for an arbitrary finite additional family.

### Conditional research reductions

* `small_strict` proves strictness for all sufficiently large blocks under
  Dirichlet GRH whenever $(qr)^4\le X$ for positive moduli $q,r$.
* `budget_strict` transfers a sum of individual cost bounds strictly below
  the initial prime mass to a positive interaction. `band_bound` gives a gap
  greater than $2(\log 2)M$ for any $M>0$ given initial mass at least $5M$,
  losses at most $145M/\ell$ and reciprocal sum at most $41/2000$.

### Open obligations

* The asymptotic lower linear sieve and Selberg upper sieve estimates for
  the two retained bands in Mixed paper 4746 remain paper arguments.
* Prove strictness with all middle primes restored. Neither the finite
  moment congruences nor the small-product estimate proves frequent
  nondivisibility for the actual one-prime deletions.

## Five first moments and adjacent blocks (Mixed TP-06, paper 4767)

Module [TwinWireInteraction](Analysis/TwinWireInteraction.lean),
namespace `RiemannResearch.Analysis.TwinWireInteraction`.

### Established results

* For $X\ge5$, `moment_lt_sq` proves $A_X<X^2$ by injecting twin
  starts into consecutive groups of six. In the strip
  $\sqrt X<\ell\le\sqrt{2X+2}$, `four_iff`, `at_most_three` and
  `five_iff` show that an occupied block has at most three vanishing
  residues. Among any five distinct labels, either all vanish or at
  least two survive. `many_tests` uses the PNT+ prime-counting increment
  to provide any fixed number of labels on every sufficiently large
  block. Thus the universal choice in `five_cofinal` is nonvacuous.
* With $F(n)=(n+2)1_{n,n+2\text{ prime}}$, `sweep_moment` gives
  $A_X+F(X)=A_{X-1}+F(2X-1)$. The difference of consecutive $B_3$
  modulo three is 2 at departures, 1 at arrivals, 0 otherwise
  (`step3_eq`, `departure_iff`, `departure_cofinal`).
  At $X\equiv2\pmod3$, `stable_tests` and `raw_drop` give the
  integer identity $B_3(X-1)=B_3(X)+F(X)$.
  The phase and a strict drop identify a twin start (`raw_drop_iff`).
* `adjacent_escape` and `adjacent_majority` show that a departure
  forces every shared prime to detect one of the two blocks and a
  majority of five shared primes to detect the same block.
  `one_place` and `majority_cofinal` equate twin infinitude with
  frequent detection at a fixed prime or frequent majority detection
  by any five tested labels selected by the full primorial.

### Open obligation

* Force a nonzero residue for the original single omissions on
  arbitrarily large actual blocks. The equivalences do not prove this
  direction from RH, GRH or ERH. TP-06 remains open.

## Signed primorial gap on shared labels and bits (TP-06)

Module [PrimorialTensorGap](Analysis/PrimorialTensorGap.lean) combines
the signed wheel of [PrimorialParity](Analysis/PrimorialParity.lean) with
the shared inputs of Mixed papers 4735 and 4738.

### Established results

* In `StationaryTensor`, `sharedLabelSum_eq` equates the weight of labels
  surviving in both coordinates with the weighted loss of bits from
  restricting the independent tensor to its diagonal. This holds for
  every real weight, even with repeated omissions.
* For $X\ge3$ and distinct omissions $a,c$, `lostBit_eq` and
  `sharedBitSum_eq` identify the common sites exactly. Write $d_n$ for
  the difference of the independent and diagonal log ranks divided by
  $\log 2$. The unit weight gives the rank excess
  $E=R_a+R_c-R_{a,c}-1=\sum_n d_n$ (`bit_count`). The weight $\log n$
  recovers the original wire interaction after multiplication by $\log 2$
  (`bit_log`).
* In `PrimorialProjection`, `clipped_tensor` identifies the product of
  the clipped rows site by site. `weighted_signed_tensor` allows an
  arbitrary real multiplier on the first row of the parity residual.
  `bit_pair` and `signed_tensor_eq` give both tensor formulas for
  the signed wheel under the original assumptions $1<X$, $q^4\le X$,
  `RowError X b e` and $8e\le\log X$. The wheel $q$ belongs to the
  projections. The two omission tests use the full cutoff $\sqrt{2X+2}$.
* `signed_tensor_split` retains the exact remainder
  $$
  \operatorname{signedWheel} =
  \frac{(\log X)^2}{X} E +
  \frac1X\sum_{X<n\le 2X}d_n
    \bigl(\log n\log(n+2)-(\log X)^2\bigr).
  $$
  `bit_surplus_pos` and `signed_gap_tensor` show that either the signed
  wheel, rank excess and wire loss all vanish, or the wheel strictly
  exceeds $E(\log X)^2/X$ with $E\ge1$ and positive wire loss.
* `band_tensor_eventually` gives the two exact formulas for the smooth
  spectral row on all sufficiently large blocks, uniformly in the
  allowed wheels and distinct omissions.

### Open obligation

* Force $E>0$ on arbitrarily large blocks. Exact calibration and strict
  surplus on occupied blocks leave TP-06 open.

## Signed gaps at all Dirichlet levels (TP-06)

[OpenAIConductors](Analysis/OpenAIConductors.lean) and
[ConductorSignedGap](Analysis/ConductorSignedGap.lean) use the statements in
[FormalConjectures.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean)
and [Main.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean).
These modules take the external theorem types as inputs.

### Established results

* [CyclotomicZeroOrders](Analysis/CyclotomicZeroOrders.lean) proves
  `continued_order` for any continuation, `primitive_order` by removing the
  nonvanishing Euler multiplier, and `conductor_fiber` by bijective lifting.
  For $q>0$, $\Re\rho>0$, $\rho\ne1$, `conductor_sum` and `conductor_inversion`
  give $M_q=\sum_{d\mid q} A_d$ and $A_q=\sum_{d\mid q}\mu(q/d)M_d$.
  Here $A_d$ sums orders over primitive characters of conductor $d$.
* [PoissonWindowEnergy](Analysis/PoissonWindowEnergy.lean) proves the
  finite-interval diagonal primitive (`diagonal_exact`), the off-diagonal
  bound `off_bound`, the signed four-term expansion `expand` and the
  integrated limit `boundary_limit` for bounded continuous remainders.
* [ConductorBoundaryEnergy](Analysis/ConductorBoundaryEnergy.lean) proves
  `window_exists` for a finite character family with regular endpoints and
  `regular_actual` by analytic factorization and compactness.
  `cross_energy` and `square_energy` recover the Gram entries of actual
  critical-line multiplicities for any two levels. `trace_limit` sums the
  Fourier norm squares from ConductorResidues and `coincidence_limit` separates
  the ordered cross-character terms. `strict_test` gives the exact
  threshold of the multiplicity count plus two for individual simplicity.
  `simple_of_trace_bound` applies this with a cofinal upper bound.
  These are local results. GRH identifies the line counts with full
  nontrivial counts. The sharp arithmetic upper bound, individual simplicity
  in all windows, and separation between characters remain open.
* [ConductorResidues](Analysis/ConductorResidues.lean) uses
  `mellin_prime_powers` to identify the negative logarithmic derivative for
  $\Re s>1$ and `mellin_residue` to extract each order by continuation.
  By `residue_parseval` the squared norm of the character Fourier synthesis
  equals the sum of squares of the orders. Equality with the sum of orders
  detects individual simplicity (`individual_simple_iff`, `primitive_simple_iff`).
  The additional terms in the square of the sum count ordered coincidences
  (`coincidence_split`, `separated_iff`). Both properties remain open.
* [CyclotomicEuler](Analysis/CyclotomicEuler.lean) proves
  `primitiveProduct_eq_dedekindZeta` for every $q>0$ and $\Re s>1$.
  Each character contributes the L-function at its primitive conductor.
  `cyclotomicEuler` specializes the identity to $q=(\prod_{p\le N}p)^N$,
  including $N=0$. The identity uses no zero-location hypothesis.
* [CyclotomicRamanujan](Analysis/CyclotomicRamanujan.lean) groups all roots
  by exact order. For a primitive $f$-th root $\zeta$, `powers_sum_eq_ramanujan`
  expresses $\sum_{j=0}^{f-1}(\zeta^k)^j$ as $\sum_{d\mid f}c_d(k)$ with
  $c_d(k)=\sum_{r\mid\gcd(d,k)}r\mu(d/r)$.
  `ramanujan_projector` uses the existing `ramanujanSum_divisor_sum` to get
  $f\mathbf 1_{f\mid k}$. This is the projector used in `evaluation_card`.
  See [Ramanujan (1918), equations (2.6) and (2.7)](https://ramanujan.sirinudi.org/Volumes/published/ram21.html).
* For $q=p^a m$ with $p\nmid m$, write $f=\operatorname{ord}_m(p)$.
  In [CyclotomicCharacters](Analysis/CyclotomicCharacters.lean),
  `evaluation_card` uses character orthogonality to count each $f$-th root
  with multiplicity $\varphi(m)/f$. In `primitive_local` precisely the
  characters lifted from level $m$ can contribute a nontrivial factor.
  [CyclotomicDecomposition](Analysis/CyclotomicDecomposition.lean) proves
  `cyclotomic_ideal_factor` with the same factor
  $(1-p^{-fs})^{-\varphi(m)/f}$. For $m=1$, $f=1$ and the conductor-one
  character supplies the entire factor. For $a=0$ this is the unramified case.
* [CyclotomicIrreducible](Analysis/CyclotomicIrreducible.lean) identifies
  the finite-dimensional irreducible complex representations of $G=(\mathbb Z/m\mathbb Z)^\times$
  with Dirichlet characters. With counting measure,
  [CyclotomicFourier](Analysis/CyclotomicFourier.lean) gives the orthonormal
  basis $\chi/\sqrt{\varphi(m)}$ of $L^2(G)$.
* In [CyclotomicTranslation](Analysis/CyclotomicTranslation.lean),
  $T_xF(u)=F(xu)$ has eigenvalue $\chi(x)$ on the character line for $\chi$.
  By [CyclotomicMultiplicity](Analysis/CyclotomicMultiplicity.lean) and
  `evaluation_card`, each $f$-th root has eigenspace dimension $\varphi(m)/f$.
  For $x=p\bmod m$, `primitive_local_det` equates the primitive denominator
  polynomial to $\det(I-zT_x)$. By `translation_det_fixed` this equals
  $(1-z^f)^{\dim\ker(T_x-I)}$. This also holds at ramified primes.
* [DedekindEulerProduct](Analysis/DedekindEulerProduct.lean) proves
  `dedekindZeta_hasProd_ideal` by sieving the absolutely convergent ideal
  series. `dedekindZeta_summable_ideal` proves absolute summability
  of the deviations of these factors from 1.
  [PrimeIdealFibers](Analysis/PrimeIdealFibers.lean) regroups
  it over rational primes with `hasProd_primesOver`. On the character
  side `primitiveProduct_hasProd` collects the finite family at each prime.
* `conductor_zero` removes the extra Euler factors of an induced
  character in the open strip, including at conductor one.
* `signed_corrected_eq` identifies the corrected residual minus both
  signed row terms with $W(X)$ for every row and positive projection
  modulus. `signed_gap_all_moduli` gives the one-pair gap for $X>1$.
  This identity retains the arithmetic correction terms.

### Conditional research reductions

* `of_openAI_grh` accepts the primitive theorem with its excluded
  integer set. It gives `Goldbach.GRH` for every character.
  `signed_gap_of_openAI_grh` gives powered primorial coverage and
  `ConductorGaps` without a cyclotomic factorization assumption.
* `continued_of_openAI` removes the pole factor from the entire
  function supplied for each number field. `fieldLines_of_dedekind`
  uses analytic uniqueness to transfer the line property to every
  continuation. `product_regular` proves holomorphy off 1 of the product
  of the inducing primitive L-functions.
* `grh_iff_cyclotomic_lines` identifies Dirichlet GRH with the strip-line
  property for every continued cyclotomic Dedekind zeta. The forward
  direction uses `continuedZeta_unique` and the primitive product. The
  converse uses only the powered primorial levels.
* `of_openAI_erh` and `signed_gap_of_openAI_erh` require only
  `ArithmeticKPZ.FieldLines`. The primitive product supplies the continuation
  by `product_regular` and the proved theorem `cyclotomicEuler`.
* `conductorRow_limit` and `conductorRow_error` use the character
  contour on units and the conductor-one contour on nonunits.
  `signed_gap_all_conductors` gives one eventual index for each fixed
  $X>1$ and finite level bound $N$, simultaneously for every character
  modulo $1\le q\le N$. Heights may differ across contours. There is no
  relation required between $N$ and $X$. The fourth-power restriction
  applies only to the parity wheel. `SignedCalibration` records the
  signed gap, all projection moduli and both tensor identities.

### Open obligations

* Check the direct solution imports in a common Lean and Mathlib build.
  This repository uses Lean 4.33.0-rc2. The cited OAI revision uses 4.34.1.
* TP-06 remains open. Both transfers allow a zero signed wheel. A proof
  of positivity on arbitrarily late blocks is still required.

### Direct solution imports for a compatible downstream build

The following invocation requires both projects. The local Bazel build
does not resolve the OAI namespace and checks only the implications above.

```lean
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import RiemannResearch.Analysis.ConductorSignedGap

open RiemannResearch.Analysis
open RiemannResearch.NumberTheory.GRHProgressions
open AllConductorPrimorial PrimorialProjection

theorem signed_gap_with_solution :
    ∃ g : Goldbach.GRH, allConductorGRH ∧ tower ∧ ConductorGaps g :=
  signed_gap_of_openAI_grh (@OAI.NumberTheory.GRH.trivialZeros)
    OAI.NumberTheory.GRH.generalized_riemann_hypothesis

theorem dedekind_with_solution : TwinSignTensor.DedekindGRH :=
  continued_of_openAI
    OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine

theorem field_lines_with_solution : ArithmeticKPZ.FieldLines :=
  OAI.NumberTheory.ERH.extended_riemann_hypothesis

theorem signed_gap_with_erh_solution :
    ∃ g : Goldbach.GRH, allConductorGRH ∧ tower ∧ ConductorGaps g :=
  signed_gap_of_openAI_erh field_lines_with_solution

#print axioms signed_gap_with_erh_solution
#print axioms signed_gap_with_solution
#print axioms dedekind_with_solution
#print axioms field_lines_with_solution
```

## Tensor rank and doubling chains (Mixed TP-06, paper 4785)

Module [TwinSignTensor](Analysis/TwinSignTensor.lean),
namespace `RiemannResearch.Analysis.TwinSignTensor`.

### Established results

* `label_size`, `onto_label` and `tensor_rank` use the same Boolean input
  for the two sign tests at each prime. Different primes have independent
  labels. For odd $v$, `signs` proves the union of the primitive-root
  tests for $2,-2$ is exactly $\operatorname{ord}_v(4)=(v-1)/2$.
  `mem_primes` and `mem_selected` specify the ranges, excluding 2 from
  the selected set. `rank_exact` computes the joint rank over any field.
  `weighted_log_rank` gives the corresponding sum of weighted local log ranks.
* `euler_bound`, `orbit_hit`, `forced`, `product_dvd` and `chain_weight`
  force the product of the selected primes through $2L$ to divide $6k$
  whenever $6k2^j-1$ and $6k2^j+1$ are prime for $0\le j<L$.
* `signed_jump`, `jump_double`, `residue_sum` and `invert_jump` recover
  the exact sampled jump from the actual row omitting 3, including the
  initial blocks. `exit_jump` proves a negative jump follows every twin
  center on its doubling ray.
* `defect_split` keeps both log-weight losses. `density_weight` uses
  the prime number theorem to pass from relative prime density to log
  density. `artin_pos` and `artin_limit` prove positivity and convergence
  of the Artin product. `moree_factor` evaluates the specialized factor.

### Conditional research reductions

* `chain_bound` and `bounded_exit` assume relative prime density
  $3\mathfrak A/2$ at index two for 4. For every $c>1/(3\mathfrak A)$
  and all sufficiently large $k$, the chain length and the first exit
  exponent are at most $c\log(6k)$. The exit statement requires an
  initial twin center.
* `conditional_chain_bound` takes both the zero hypothesis
  `DedekindGRH` (continuation off 1, agreement on the right and the
  critical-strip zero statement) and the implication `MoreeAtFour`.

### Open obligations

* Formalize the implication `MoreeAtFour` from the zero hypothesis to
  the natural density, specialized from [Moree, Near-primitive roots,
  Theorem 3](https://arxiv.org/abs/1112.5090). The finite factor
  calculation does not prove the prime distribution theorem.
* Establish arbitrarily late twin centers. A bound on cancellation
  alone does not supply new centers. TP-06 remains open.
