# FMZ, Parseval and compact Fourier tests of physical zeta pairs

## Uniform arithmetic endpoint and exact shell correction

[FMZUniformArithmetic](Analysis/FMZUniformArithmetic.lean) proves
`uniform_critical_tests_iff_subcritical_floor` and
`uniform_critical_tests_iff_quotient_subcritical_floor`. For a real direction,
let m be its rational rank, split off its complete integer kernel, and write
w for the resulting injective frequency on the quotient lattice. The actual
signed FMZ law converges uniformly over the critical Sobolev energy unit ball
if and only if, for every ε > 0, there is cε > 0 such that
`|w l| ≥ cε exp(-ε (1+‖l‖)^((m+2)/2))` for every nonzero quotient mode.
The threshold is uniform over all tests. Rank zero is included. There are no
RH, GUE, PCC, Landau-formula, or zero-density premises in these statements.
This strengthens the fixed-test criterion, which needs one exponent constant.

The arithmetic proof in [FMZEndpointArithmetic](Analysis/FMZEndpointArithmetic.lean)
includes `vanishing_inverseMass_iff_subcritical_floor`. Its quantitative
`inverseMass_le_of_prefactor_floor` gives
`X² D(X) ≤ 4 ε² 12^(d+2) Σ W_k⁻¹` when
`X ≥ 0` and `X ≥ 2(log 2 - log cε)`.
The prefactor affects only the starting threshold; the coefficient vanishes
with ε. `finite_inverseMass_of_pair_separation` isolates the reusable packing
step and is also used by the older bounded-mass proof.

[FMZDyadicAsymptotics](Analysis/FMZDyadicAsymptotics.lean) proves the exact
normalized shell defect identity and its first correction. With
`A_j = j 2^j F(c 2^j)` in the note's indexing, `j(2-A_j) → 2`.
The logarithmic tail consequently satisfies
`j(c 2^j log(2c 2^j) F(c 2^j) - 2c log 2) → 2c log c`.
The same correction is checked for the lattice example, its real even
symmetrization, and every nonzero direction's full-dimensional box example.
The first correction cancels at c = 1. These are unconditional exact-series
results. Source: Section 2 of the user-provided FMZ Sobolev endpoint note,
strengthened using the first moment of the geometric series.

## Critical Sobolev FMZ on translated orbit closures

For a real vector $α$ set $u_k=2π k·α$ and let $H$ be the closure of $tα$ in the unit torus. The test is the continuous representative with Fourier coefficients $a_k$ and $∑_k (1+‖k‖_∞)^{d+2}|a_k|^2<∞$.

- [TorusOrbitHaar](Analysis/TorusOrbitHaar.lean) constructs Haar probability on $H$. `orbitProjection_character` retains exactly the modes with $u_k=0$. `centered_torusLine_sum` subtracts $N(T)$ times the Haar average on $x+H$ from the finite sum over actual zero occurrences.
- [FMZCriticalWiener](Analysis/FMZCriticalWiener.lean) proves `signedError_tendsto_of_fixed_modulus` for arbitrary height-dependent phases. By aligning the residuals, `critical_wiener_error_iff` gives the exact criterion $∑_k |a_k| |\operatorname{ordinateMode}(T,u_k)-\operatorname{mainMode}(u_k)|→0$ iff $X∑_{0<|u_k|≤e^{-X}}|a_k|→0$. The converse concerns this absolute error.
- [FMZTorusTranslation](Analysis/FMZTorusTranslation.lean) identifies the von Mangoldt multiplier and proves the exact signed Fourier expansion `torus_signed_error_eq`. The theorem `critical_torus_FMZ_uniform_of_small_frequency_tail` gives uniform convergence over all translates for this fixed test under the punctured mass condition. The theorem `critical_torus_FMZ_uniform` specializes to $|u_k|≥c\exp(-B‖k‖_∞)$ on active nonconstant modes alone. The proof uses the established real-frequency estimate and has no Landau, density or RH premise.
- [CriticalSobolevOrdinateLaw](Analysis/CriticalSobolevOrdinateLaw.lean) supplies `rescale_exponential_floor` for the published-input and unconditional forms of the law. The earlier `criticalSobolev_FMZ_of_published_inputs` retains its explicit FMZ and Simonič hypotheses.

## Uniform covariance and second spectral moment on the orbit closure

Take labels $k_i$ in $ℤ^d$ and complex amplitudes $a_i$. Write $u_{ij}=2π(k_i-k_j)·α$, $w_i=(1+‖k_i‖_∞)^s$ with $s>1$ and $E=∑_i |a_i|^2 w_i^2$. All pairs are ordered. At the translate $x$, put $z_i=a_i e^{2πi k_i·x}$. The empirical Gram matrix $G_T$ averages the outer product of the vector with entries $z_i e^{iγu_i}$ over all zero occurrences, where $u_i=2π k_i·α$. Its orbit-Haar matrix $H$ keeps $z_i\overline{z_j}$ exactly when $u_{ij}=0$. The arithmetic matrix has entries $B_{ij}=z_i\overline{z_j}m(u_{ij})$ for the signed FMZ multiplier above. Its coefficient is $m(u)=-Λ(n)/(2π\sqrt{n})$ when $|u|=\log n$ for $n≥2$, and zero otherwise.

- [TorusGramIdentity](Analysis/TorusGramIdentity.lean) proves the sample and Haar formulas, including repeated labels. At each height with $N(T)>0$, `hsSq_excess` gives $\operatorname{tr}(G_T^2)-\operatorname{tr}(H^2)=‖G_T-H‖_{HS}^2$. The theorem `traceError_eigenvalues` writes the scaled error as a difference of sums of squared eigenvalues minus $‖B‖_{HS}^2$.
- [FMZUniformMultiplier](Analysis/FMZUniformMultiplier.lean) proves `uniform_window` and `uniform_iff_small` by interpolating the capped horizontal comparison. At reciprocal height a lower bound for each nonzero frequency in the window proves necessity.
- [TorusGramUniform](Analysis/TorusGramUniform.lean) proves `covariance_iff_small` and `secondMoment_iff_small`. For a fixed allowed family of labels the following three conditions are equivalent. Both limits are uniform over all finite lists drawn with repetitions from this family, all translations and $E≤1$.
  1. For every $ε>0$, eventually in $X$, **every** pair with $0<|u_{ij}|≤e^{-X}$ satisfies $X≤εw_iw_j$.
  2. $‖(N(T)/T)(G_T-H)-B‖_{HS}→0$.
  3. $(N(T)/T)^2(\operatorname{tr}(G_T^2)-\operatorname{tr}(H^2))-‖B‖_{HS}^2→0$.

  Two labels suffice for necessity. A floor $|u_{ij}|≥\exp(-A(1+‖k_i-k_j‖_∞)^q)$ on the nonzero gaps, with $A>0$ and $0≤q<s$, suffices.
- [TorusGramProfile](Analysis/TorusGramProfile.lean) proves `fixed_profile_iff` for a single possibly infinite list with $E<∞$. The Hilbert–Schmidt limit holds for arbitrary translating paths exactly when $X^2∑_{0<|u_{ij}|≤e^{-X}} |a_i|^2|a_j|^2→0$. The sum of squared entries is summable at every positive height with nonempty sample.
- [TorusGramSpeed](Analysis/TorusGramSpeed.lean) gives a second way to reach the fixed-profile criterion. In `orbit_speed_profile_iff` one only needs $∑_{i,j}|a_i a_j|^2 W(u_{ij})^2<∞$, where $W(v)=(1+|v|)(1+\log(1+|v|))$. For bounded active speeds, `bounded_speed_profile_iff` needs only $∑_i|a_i|^2<∞$ in addition to the same punctured-window test. There is no lattice-size restriction here.
- [TorusGramRate](Analysis/TorusGramRate.lean) proves `integer_gram_rate` for $2πα_i=\log b_i$ with any fixed positive integers $b_i$. For $p=\min(s,2)$ both errors in 2 and 3 are $O_{b,s}((\log\log T)^p/(\log T)^{p-1})$ at unit budget. No independence of the logarithms is required.
- [TorusGramSpectral](Analysis/TorusGramSpectral.lean) proves `moving_second_moment` and its unconditional integer specialization `integer_moving_second_moment`. With bounded budgets, rank, labels, amplitudes and translations may all depend on height. The formula is

$$
(\log T)^2\Big(∑_j λ_j(G_T)^2-∑_j λ_j(H)^2\Big)
= (2π)^2∑_{i,j}|a_i|^2|a_j|^2|m(u_{ij})|^2+o(1).
$$

By `spectralCoefficient_eq_vonMangoldt` and `resonanceWeight_log` each gap $|u_{ij}|=\log n$, $n≥2$, contributes $|a_i|^2|a_j|^2Λ(n)^2/n$. With two amplitudes of squared magnitude $1/2$, `balanced_pair_coefficient` gives $Λ(n)^2/(2n)$ for their gap. The coefficient uses the current list and can vary with height. These are second-moment statements. Individual eigenvalue asymptotics and implications for RH require separate arguments.

## Mesoscopic jumps and prime paths from a single zero occurrence

The dyadic window and the compact orbit use different probability spaces. The first chooses a starting height uniformly in $[T,2T]$. The second chooses a zero copy uniformly up to height $T$ and evaluates every prime coordinate at its ordinate.

| Lean module | Established results | Conditional research reductions and open Lean inputs |
| --- | --- | --- |
| [ActualOneRevolutionJumps](Analysis/ActualOneRevolutionJumps.lean) | `dyadic_count_mean` proves $\mathbb E C_t=m+o(1)$ from Riemann–von Mangoldt and the unit-interval count bound. `jump_energy_diagonal` bounds the oscillatory cross terms uniformly. The module also proves exact reflection, the whole-turn tilt budget, and the Gaussian endpoint covariance, including $-1/2$ for adjacent intervals. | `dyadic_one_revolution` includes the centered count and all selected modes in one vector. Open inputs are the scalar Maples–Rodgers limit and bounded first absolute moment of each unscaled contrast. The finite-dimensional jump transfer also requires the scalar projection laws and tilt estimates. The variance asymptotic and full mixed moments of the actual tests remain analytic results. |
| [GrowingPrimeCosineMoments](Analysis/GrowingPrimeCosineMoments.lean) | `first_primes_empirical_moment_transfer` proves convergence to zero of every fixed moment discrepancy between the actual empirical probability measure and Haar for $K\to\infty$, $\log K=o(\log\log T)$. The proof uses the unconditional normalized rational-character estimate, the signed-word expansion, and Bertrand's bound. | The Gaussian law additionally uses the iid Haar moment asymptotics and the Gaussian method of moments. |
| [PrimePhasePassageSchedules](Analysis/PrimePhasePassageSchedules.lean) | `quarter_mesh_rates` gives prime height, Fourier exponent, Fejér and edge coupling bounds. `quarter_schedule` and `sub_three_tenths_schedule` give their limits, including all row exponents $0<\alpha<3/10$. `eventually_fourier_box_polynomial_bound` gives the actual Haar-centered Fourier contribution through the full cutoff box. | The schedule limits and finite Fourier bounds are unconditional. |
| [PrimePhaseDirectedPassage](Analysis/PrimePhaseDirectedPassage.lean) | The actual scalar, continuous field and empirical law have independent row and mesh dimensions and support both row traversal conventions. The passage maximum, uniform stability, common-path removal and Gaussian mean/residual independence are checked. `residual_tendsto_of_brownian_marginal` transfers convergence of the full Brownian field to the residual field using the third comparison. | `jointLaw_tendsto_product_of_schedule` is a conditional research reduction to the product on $\mathbb R\times C(K)$. `quarter_jointLaw_tendsto_product` specializes it to the paper's concrete row order and the exact quarter mesh. Open Lean inputs are the composite-test Fejér approximation for actual versus Haar, the KMT/bridge row coupling, the Brownian comparison to the concrete Gaussian times residual-field law, and the DOV full-field limit. The one-point Tracy–Widom identification takes the sheet evaluation law as a further input. |

The analytic arguments are in [MesoscopicReflectedJumpCLT](RH/MesoscopicReflectedJumpCLT.md), [PrimeOrbitHermitianEdge](RH/PrimeOrbitHermitianEdge.md), and [PrimePhasePassageAirySheet](RH/PrimePhasePassageAirySheet.md).

## Stop loss in a moving central strip

[SignedOccurrenceSlidingDetector](Analysis/SignedOccurrenceSlidingDetector.lean) splits the full sliding stop loss into the adjacent tie mass and the stop loss of the distinct-height scan. Widths below all positive gaps attain the tie mass. Deleting exterior labels changes the stop loss by at most their number, uniformly in the width. The checked Ingham reduction uses the actual wide-band exterior estimate. The Selberg reduction assumes `UniformSelbergDensity a` with `a > 0` and an eventual strip half-width in $[0,1/2]$ whose product with $\log T$ tends to infinity. The exponent convention is that of [Simonič, JMAA 491 (2020)](https://arxiv.org/abs/1910.08274).

The conditional dyadic density theorem also takes Fujii's third-moment premise and the vanishing normalized stop loss of the retained scan. **Open**: prove that last estimate for the actual central occurrences. The zero-density bounds control exterior occurrences. At sufficiently small positive scan widths the repeated occurrences at a retained height still contribute in full.

## A moving radial zero detector

[ContinuousRadialZeroScan](Analysis/ContinuousRadialZeroScan.lean) proves that one regular
radius works simultaneously for every real subwindow of a bounded height range. The outer
Lebesgue measure of the starting heights that trigger a scan of width $h$ is at most $h$
times the inclusive dyadic exterior count, even if its threshold varies with the starting height.
The one-log rate uses `DyadicInghamOneLog`. Its unnormalized upper envelope exceeds $C\log S$
throughout the allowed range $0<g<\log S$ when $C>0$.


[DyadicMovingRadialDetector](Analysis/DyadicMovingRadialDetector.lean) recovers the exact
inclusive right exterior on $(a,b]$ from a difference of signed radial coefficients
at one common radius just outside $2^{-d}$. This keeps the order of boundary
zeros. A reading below one certifies $|\beta-1/2|<d$ throughout that interval.
The unconditional Ingham profile bounds occupied cells at its wider logarithmic margin.

**Conditional research reduction.** Under `DyadicInghamOneLog`, taking
$d=3g/(4\log S+2g)$ gives a bound $CS\log S\,e^{-g}$ simultaneously for nested
windows in $(S,2S]$. On a partition of at least $S\log S$ cells, the fraction
of alarms is at most $C e^{-g}$, even if each cell raises its own threshold.

- **Open in Lean.** Discharge the uniform, curved dyadic one-log estimate for
  actual zeros. Its detector and signed stop-loss reductions are already in the repository.

## A uniform measure bound for circle harmonics

[HorizontalHarmonicBlockTransfer](Analysis/HorizontalHarmonicBlockTransfer.lean) proves uniform
convergence of the actual signed horizontal correction at every circle harmonic up to the moving
cutoff, outside one set of positive scales of Hausdorff dimension at most $32447/56947$.
The hypotheses are individual block square bounds for the rows and their derivatives,
a weighted diagonal budget and comparison with the actual signed sum. The latter analytic
inputs for zeta are treated in [the written argument](RH/HorizontalTransferExceptionalDimension.md).
[HarmonicCellSquare](Analysis/HarmonicCellSquare.lean) constructs an integrated envelope for all
prefixes and [HarmonicCover](Analysis/HarmonicCover.lean) constructs the common Hausdorff cover.
[HarmonicDensityNumbers](Analysis/HarmonicDensityNumbers.lean) verifies the six rational exponent
branches. [HarmonicCentralDiagonal](Analysis/HarmonicCentralDiagonal.lean) proves the actual
weighted diagonal with every saving below $24500/56947$ from the six fixed-abscissa density
inputs, and every saving below $364/1095$ from the repository's unconditional Ingham bound.


For $c>0$ and $0<A\le B$, let $E$ be a measurable set of bad real frequencies. The Lebesgue measure of scales $\alpha\in[A,B]$ with $ck\alpha\in E$ for at least one positive integer $k$ is at most $B|E|/(cA)$. At each frequency $v>0$, an eligible index has reciprocal Jacobian $1/(ck)\le B/v$, and there are at most $v/(cA)$ eligible indices. Tonelli therefore bounds the entire harmonic union independently of its frequency cutoff.

[OrbitHarmonicSampling](Analysis/OrbitHarmonicSampling.lean) proves this bound and simultaneous eventual avoidance at every positive harmonic whenever the exceptional frequency measures are summable over height blocks. In the application $c=2\pi$. Estimates for the horizontal zeta correction on the real-frequency exceptional sets enter separately as analytic inputs.

Compact Orbit identifies “ZMF” with Ford–Meng–Zaharescu (FMZ). Its diagonal Parseval result groups equal prime characters before taking the Haar norm. This development also applies Parseval to the actual rounded Fourier amplitudes of the zero occurrences. Two different limits enter the calculation.

## The prescribed square-root frequency

Let $L=\log T$ and $M_2(T,u)=\sum_{0<\gamma\le T}(\beta-1/2)^2 e^{iu\gamma}$, counting each zero with its analytic multiplicity. If $u(T)/\sqrt L\to c\ne0$, a complex limit $z$ of $L M_2(T,u(T))/T$ is equivalent to the limit $c^2 z/2$ of the signed Landau-minus-ordinate sum divided by $T$. In particular, cancellation of the quadratic marked sum characterizes vanishing of the actual transfer at each such prescribed frequency.

The exact expansion and the curved Ingham estimate give a residual of order $O_B((\log L)^4/L)$, uniformly for $|u|\le B\sqrt L$. With a fixed one-log Selberg slope $a>0$ and prefactor $C$, the finite-height bound is $4CB^4/(a^4L)$ when $2B^2\le a^2 L$. Baluyot's Theorem 1.2.1 supplies slopes below $8/7$ analytically. The sharper bound retains its density input in Lean. The limiting equivalence uses the repository's proved Ingham bound. Cancellation of $M_2$ along any prescribed frequency is a separate arithmetic obligation.

[ActualSquareRootHorizontalTransfer](Analysis/ActualSquareRootHorizontalTransfer.lean)

## Pairing at a shrinking half-period

Put $w_i=(\log T/T)(\beta_i-1/2)^2$ and $z_i=e^{iu\gamma_i}$ for every actual zero occurrence. For any permutation $p$ of these occurrences the exact identity is

$$2\sum_i w_i z_i=\sum_i(w_{p(i)}-w_i)z_{p(i)}+\sum_i w_i(z_{p(i)}+z_i).$$

The absolute value of the second sum is at most $\sum_i |w_i|\,|z_{p(i)}+z_i|$. At $u(T)/\sqrt{\log T}\to c\ne 0$, if this bound tends to zero, cancellation of the transfer divided by $T$ is equivalent to cancellation of the signed first sum. The half-period $h=\pi/u$ gives $|z_{p(i)}+z_i|\le |u|\,|\gamma_{p(i)}-(\gamma_i+h)|$. A permutation preserving every ordinate has phase error $2\sum_i|w_i|$.

[ActualHorizontalHalfTurnMatching](Analysis/ActualHorizontalHalfTurnMatching.lean)

## The critical Sobolev endpoint

[CriticalSobolevOrdinateLaw](Analysis/CriticalSobolevOrdinateLaw.lean) proves the actual centered
ordinate limit at the critical Sobolev index. The active nonconstant modes satisfy an exponential
Diophantine lower bound. The precise analytical inputs are the uniform real-base Landau formula
of Ford–Meng–Zaharescu (Lemma 1) and the dyadic density estimate of Simonič (equation 5).
The real-frequency estimate and the full Fourier synthesis are in [FMZRealLandauBand](Analysis/FMZRealLandauBand.lean)
and [FMZGeneralFrequencyAssembly](Analysis/FMZGeneralFrequencyAssembly.lean).


For a Fourier test on the (d)-torus with coefficients (a_k), finite energy
$\sum_k |a_k|^2(1+\|k\|_\infty)^{d+2}$ gives absolute summability and
$J\sum_{\|k\|_\infty>J}|a_k|\to0$ for real $J\to\infty$.
[FMZCriticalSobolev](Analysis/FMZCriticalSobolev.lean) proves this at
$s=d/2+1$. The proof bounds the inverse-weight lattice tail and applies
Cauchy–Schwarz to the remaining Sobolev energy.

## Weak tails for a fixed prime-coordinate test

For an absolutely summable Fourier expansion on a finite prime set, let $w=1+\log n+\log m$ be the height and $u=|\log(n/m)|$ the absolute phase frequency. Write $F_v(J)=\sum_{v_i>J}|a_i|$. The [split-tail theorem](Analysis/ActualPrimeTorusFMZWeakTail.lean) proves the signed, height-normalized FMZ limit under $JF_w(J)\to0$ and $J\log(2J)F_u(J)\to0$. The main term is the Haar integral against the prime-axis Poisson density. Each zero occurrence enters with its multiplicity. Since $u\le w$, the single condition $J\log(2J)F_w(J)\to0$ also suffices.

The [capped second-moment estimate](Analysis/FourierWeakTail.lean) controls the low frequencies. The arithmetic height cutoff is $\log T/8$ and the frequency cutoff is $\log T/(16\log\log T)$. Mixed prime exponents may cancel in the latter. This theorem concerns one-ordinate Fourier tests.

## Completeness of the ordinate probes in the legal Pareto space

In the real Pareto space with mass $P(n)=1/[n(n+1)]$ at $n\ge1$, write
$c_\gamma(n)=\cos(\gamma\log n)$ and $e_m=\mathbf1_{\{m\}}$. Each of the
following averages counts the analytic copies of every positive zeta zero.
The module [ParetoOrdinateCosineCompleteness](RH/ParetoOrdinateCosineCompleteness.lean)
proves the strong limit
$$
R_{T,m}=\frac1{N(T)}\sum_{0<\gamma\le T}c_\gamma(m)c_\gamma
\longrightarrow d_m e_m,
\qquad d_1=1,\quad d_m=\tfrac12\quad(m>1).
$$
The Lean index for physical site $m$ is $m-1$. Fixed-frequency cancellation
gives the limit at each site by the cosine product formula. The summable
Pareto weights promote these limits to convergence in Hilbert norm.
Selberg density at slope two suffices for the fixed-strip hypothesis of
`recovery_tendsto_of_fixedStrip`. The actual normalized displacement moment
also supplies that hypothesis unconditionally.

- `actualRow_span_dense` gives completeness of the cosine probes in the
  ambient Pareto space. `projected_actualRow_span` gives completeness of
  their orthogonal projections in the closed legal space $V$.
- `first_recovery_landau_error_of_selberg_two` bounds the physical coordinate
  error between $R_{T,1}(n)$ and $\Re L_T(\log n)/N(T)$ by
  $2CT(\log n)^2/[3N(T)\log T]$ for $1\le n\le T$, assuming the project's
  slope-two density bound at height $T$ with constant $C$.
- `rh_iff_first_recovery_defect` gives
  $\mathrm{RH}\iff\|(I-P_V)R_{T,1}\|_P\to0$. Its limit as a vector always
  exists and equals $(I-P_V)e_1$. Proving this vector vanishes remains open.
  At a critical-line zero the finite arithmetic Mellin kernel has a zero row
  by `MellinFrequency.kernel_row_zero_of_zeta_zero`.

## Completeness on a positive fraction of the ordinate sample

[Positive occurrence density](RH/ParetoOrdinatePositiveShare.lean) strengthens
the reconstruction theorem. For a set of heights $S$, write $d_T(S)$ for
the fraction of the original zero occurrences through $T$ whose height
lies in $S$. The empty sample has share zero. If $\limsup_T d_T(S)>0$,
then the real span of $c_t$ for $t\in S$ is dense in $L^2(P)$ by
`positive_share_span_dense`. In particular $S$ can consist entirely of
selected zero ordinates. The selection can depend on their prime phases.

For $v\ne 0$, put $a_n=P(n)v(n)$ and $\chi_n(x)=\prod_{p\mid n}x_p^{v_p(n)}$.
The readout $F_v(x)=\sum_{n\ge1}a_n\Re\chi_n(x)$ is continuous on the
infinite prime torus. The estimate $\sum_n|a_n|n^{1/4}<\infty$ makes
$t\mapsto F_v((p^{it})_p x)$ real analytic on every translated orbit.
An identically zero restriction would give $F_v=0$ by density of the flow
and then $v=0$ by full-sample completeness. Consequently the translated
zero sets at times $1/(j+1)$ eventually miss each point. Translation
invariance and continuity of probability from above give Haar mass zero
for the original zero set. The unconditional occurrence Haar limit on
closed bands gives, for each $a>0$, some $\varepsilon>0$ such that
$
d_T\{t:|\langle c_t,v\rangle_P|\le\varepsilon\}<a
$
for all sufficiently large $T$.

Let $Q_r=I-P_{V_r}$, where $V_r$ uses conductors $2,\ldots,r+1$, and
$q_r=Q_re_1$. For **every** schedule $r(T)\to\infty$,
`rh_iff_frequent_finite_small_readings` proves
$
\mathrm{RH}\ \Longleftrightarrow\
\exists a>0\ \forall\varepsilon>0\ \forall T_0\ \exists T\ge T_0:
\quad d_T\{t:|\langle c_t,q_{r(T)}\rangle_P|\le\varepsilon\}\ge a .
$
The positive fraction is fixed across tolerances. The inner product equals
$1/2-\langle c_t,P_{V_{r(T)}}e_1\rangle_P$.
The second criterion, `rh_iff_positive_share_projected_below`, asks for
positive upper occurrence density of $t$ for which
$\inf_n(P_Vc_t)(n)>-\infty$. Each lower bound can depend on $t$. Indeed,
the bounded-above annihilator theorem then gives $c_t\in V$.

For the legal first-site Möbius trial write $h_N=e_1-v_N$ and
$\eta_N^2=\|h_N\|_P^2/(N+1)$. The PNT gives $\eta_N\to0$. For
$r\ge 2N+1$ the exact identity and its tail bound are
$
\langle c_t,q_r\rangle_P=\langle Q_rc_t,h_N\rangle_P,\qquad
|\langle c_t,q_r\rangle_P|^2\le \eta_N^2 A_N(Q_rc_t),\qquad
A_N(g)=(N+1)\sum_{n>N} P(n)g(n)^2 .
$
The raw estimate $A_N(c_t)\le1$ holds for every $t,N$.
By `adaptive_tail_escape_of_not_rh`, if RH fails, every budget
$B_N$ with $B_N\eta_N^2\to0$ satisfies
$
\lim_{M\to\infty}\limsup_{T\to\infty}
d_T\{t:\exists N\ge M,\ \exists r\ge2N+1,\ A_N(Q_rc_t)\le B_N\}=0.
$
This allows both choices to depend on the individual occurrence.

**Open arithmetic estimate.** Obtain a positive fraction for all tolerances
in the finite reading criterion. A sufficient input would be a positive
fraction at arbitrarily large cutoffs for every $M$ in the adaptive test,
for example with a fixed finite budget. Global norm contraction of $Q_r$
does not imply contraction of the physical tail.

## Projected Pareto tails and the first atom

[Two-rank identities](RH/ParetoProjectedTailDrop.lean) and
[uniform bounds](RH/ParetoProjectedTailUniform.lean) use the full physical
tail $D_N$ beyond $N$. Write $Q_r=I-P_{V_r}$, $q_r=Q_re_1$,
$d_r=\|q_r\|_P^2$, $H_N=\|h_N\|_P^2$ and $\delta=\|q\|_P^2$.
Here $H_N=(N+1)\eta_N^2$.

**Unconditional.** For $u=Q_k x$, $v=Q_r x$, $k\le r$, the exact
`projected_tail_centered` identity is
$
\|D_N(v-bu)\|^2+\|\operatorname{head}_N(v-bu)\|^2
=(1-b)^2\|v\|^2+b^2(\|u\|^2-\|v\|^2).
$
`projected_tail_determinant` gives the denominator-free optimal centering.
For $r\ge2N+1$, `first_site_tail_defect` retains the Cauchy remainder
$\|D_N(h_N-bq_r)\|^2=H_N-2bd_r+b^2\|D_Nq_r\|^2$.
For $N>0$ and $k\le r$ this yields, with `first_site_two_rank`,
$
\delta^2\le d_r^2\le H_N\|D_Nq_r\|^2
\le 2H_N(d_k-d_r)+16(k+1)^3\eta_N^2.
$

`uniform_tailAverage_sublinear` proves $A_N(Q_rc_t)=o(N+1)$ uniformly
over **all** ranks and all real heights. For $k_j\le r_j\le k_{j+1}$,
put $C=\sum_{j<J}(k_j+1)^3/(N_j+1)$. Then `moving_height_log_budget`
bounds $\sum_{j<J}\|D_{N_j} Q_{r_j}c_{t_j}\|^2$ by
$(5\sqrt C+2+\log(J+1))^2$ for arbitrary $t_j$.
`fixed_height_budget` replaces the logarithmic term $2+\log(J+1)$ by
the square root of the residual energy drop for a common input.
For $N_j+1\ge25(k_j+1)^3(j+1)(j+2)$ and $J>0$,
`simultaneous_projected_tail` gives one $j<J$ with energy at most
$(3+\log(J+1))^2/J$ for every $t$ and every rank in $[k_j,r_j]$.

**Equivalence and open estimates.** `rh_iff_cofinal_first_tail_product`
equates RH with arbitrarily small $H_N\|D_NP_{V_r}e_1\|^2$ at arbitrarily
large $N$ and some $r\ge2N+1$. `rh_of_cofinal_two_rank` is a sufficient
rate condition. For $N_j>0$, $r_j\ge2N_j+1$ and $0\le w_j$ with
$w_j H_{N_j}\le1$, `weighted_first_site_bound` gives
$
\delta^2\sum_{j<J}w_j
\le(\sqrt{8C}+\sqrt{d_{k_0}-d_{k_J}})^2.
$
`rh_of_weighted_first_site_blocks` requires a sequence of blocks with
positive weight and right side divided by total weight arbitrarily small.
This arithmetic input and the adaptive positive-share budget remain open.
The uniform sublinear result supplies no rate relative to $H_N$.

### Scalar form of the weighted first-site criterion

[Scalar comparison](RH/ParetoFirstSiteScalar.lean) uses $a=8(k+1)^3/(N+1)$,
$b=d_k-d_r$, $P=H_N(\sqrt a+\sqrt b)^2$ and $X=H_N\|D_Nq_r\|^2$.
For every $\varepsilon>0$, `weighted_first_site_iff_scalar` equates the
block test at that tolerance with a single $P<\varepsilon$ for $N>0$,
$r\ge 2N+1$, $k\le r$. The proof retains all gaps between intervals
and handles $H_N=0$ separately. The right side $B$ of `first_site_two_rank`
satisfies $B-P=H_N(\sqrt a-\sqrt b)^2$ and $P\le B\le 2P$.
`weighted_first_site_iff_cofinal_two_rank` proves equivalence with the
old cofinal rate condition. For fixed $N$, replacing $(k,r)$ by
$(\min(k,2N+1),2N+1)$ cannot increase $P$.

**Unconditional.** With $z=d_k q_r-d_r q_k$, `firstSiteCenteredCost_bound`
and `firstSiteCenteredCost_le` give
$$
d_k^2 X \le H_N\left(d_r\sqrt a+
  \sqrt{d_kd_r b-\|\operatorname{head}_N z\|^2}\right)^2 \le d_kd_r P .
$$
Thus $X\le P$ and $d_k X\le d_r P$ (`first_site_two_rank_sharp`).
For admissible $r$, `firstSiteProduct_lower` yields $d_kd_r\le P$.

[Crossing rank](RH/ParetoFirstSiteCrossing.lean) fixes $R=2N+1$ and
takes the first $K=K_N$ with $d_K-d_R\le 8(K+1)^3/(N+1)$.
Write $\eta_N=$ `firstSiteLoadBound N`. For any $k\le R$,
$$
8K^3\eta_N^2\le P(k,R,N),\qquad
P(K,R,N)\le32(K+1)^3\eta_N^2 .
$$
`firstSiteCrossing_sublinear` proves $K_N^3/(N+1)\to0$ unconditionally.
Using $\eta_N\to0$, `weighted_first_site_iff_crossing` removes the
rank optimization entirely.

**Conditional research reduction.** `rh_of_firstSiteCrossing` implies RH
from $\liminf_{N\to\infty} K_N^3\eta_N^2=0$ (**Open**).
Here $K_N^3\eta_N^2=H_N K_N^3/(N+1)$. Under failure of RH,
`firstSiteMobiusError_energy_atTop_of_not_RH` forces $H_N\to\infty$.
Also `firstSiteCrossing_stretched_of_not_RH` gives some $a>0$ such that
$K_N>\exp(b\,\mathrm{firstSiteConductorProfile}(N))$ eventually
for every $3b<2a$, via the existing stretched load estimate.

## GUE and Selberg density in the squared legal projection error

Write $b_T=R_{T,1}$, $r_\gamma=(I-P_V)c_\gamma$ and $E_T=\|(I-P_V)b_T\|_P^2$.
[ParetoOrdinatePairError](RH/ParetoOrdinatePairError.lean) proves that $E_T$
is the signed sum of $\langle r_\gamma,r_{\gamma'}\rangle_P$ over all ordered
zero occurrences, divided by $N(T)^2$. Under the actual-ordinate sine second
moment, the number of pairs with $|(\gamma-\gamma')\log T/(2\pi)|\le q$,
divided by $N(T)$, tends to $1+2\int_0^q(1-\operatorname{sinc}(\pi u)^2)\,du$
for every fixed $q>0$, with $\operatorname{sinc}(x)=\sin(x)/x$.
At the squared-count normalization the fixed-window contribution to $E_T$
tends to zero unconditionally by the local zero-count bound below. The sum over the complementary
pairs tends to $(1-K_V(1,1))/2$, where $K_V$ is the discrete legal projection
on normalized Pareto atoms.

[ParetoOrdinateLandauRecovery](RH/ParetoOrdinateLandauRecovery.lean) compares
$b_T$ with the real centered Landau trace divided by $N(T)$ on $1\le n\le K$,
continued by zero for $n>K$. Under Selberg density at exponent two with
constant $C$ at height $T$, the squared norm of the difference is at most
$24[2CT/(3N(T)\log T)]^2+1/(K+1)$ for each integer $K\le T$ and $N(T)>0$,
$T>1$. Under uniform slope two, taking $K=\lfloor T\rfloor$ gives the same
limiting squared projection error. This also equals the
limit of the sum outside each fixed unfolded window. RH is equivalent to
$K_V(1,1)=1$. This diagonal value remains to be established.

[ParetoOrdinateInghamRecovery](RH/ParetoOrdinateInghamRecovery.lean) gives a
second proof of the strong Landau limit on the same integer head. For the
Ingham rate $I(d)=4d/(3-2d)$ the least $b$ satisfying $2d\le I(d)+b$ on
$0\le d\le1/2$ is $5-2\sqrt6$. Taking $b=1/8$ bounds the count at
$\sigma=3/4$ strongly enough that $T^{1/4}N(3/4,T)\le N(T)$ eventually.
Consequently the normalized Landau traces on $n\le T$ have absolute value at
most $2n^{1/4}$, with square summable against the Pareto weights. Fixed
integer-log Landau limits then give strong convergence to $e_1$. The
limiting squared error formula follows unconditionally from these project
theorems. The weak-star result identifies it with the distant zero-pair sum
unconditionally. Selberg density at slope two supplies the finite-height
comparison displayed above.

## Weak-star limits in the unfolded gap variable

[ParetoOrdinateGapWeakStar](RH/ParetoOrdinateGapWeakStar.lean) represents the
original ordered pairs as signed measures on the one-point compactification
of the gap line. For weights of absolute value at most one, division by
$N(T)^2$ places all the measures in the weak-star compact dual unit ball.
At each fixed unfolded width the unconditional Cauchy row bound gives
$O(N(T)\log(T+3))$ pairs. Consequently, if the total signed mass tends to
$d$, the whole weak-star limit is $d\delta_\infty$. For the legal residual
pairs at any cofinal finite rank, $d=(1-K_V(1,1))/2$. The separated
quarter intervals contribute $(1-K_V(1,1))/32$ at infinity. A zero $s$ with
$\Re s>1/2$ forces $d\ge(2\Re s-1)|(1-2^{-s})/s|^2>0$, so the signed sum
outside each fixed window has the same positive lower bound. RH is equivalent
to a nonpositive liminf for this signed sum at any one fixed width. Absolute
tightness of the residual pair tails would also force RH. This tail estimate is open.

## Condition (iv) and the frequency of zero first spacings

For the original zero occurrences, let $A_T$ count tied adjacent pairs
strictly inside the cutoff and let $D_T$ be the number of occupied heights.
Then $A_T+D_T=N(T)$. Each block of $m\ge2$ occurrences contributes $m-1$
ties, so at most $2A_T$ occurrences lie in nonsingleton blocks. Under the
first marginal of Arias de Reyna–Rodgers condition (iv), Portmanteau at
$\{0\}$ gives $A_T/N(T)\to0$. Hence singleton ordinates and simple critical
zeros both have limiting occurrence proportion one. For a Borel set $S_T$
containing zero, even one exceptional zero forces its empirical first-gap
mass to be at least $1/N(T)$ at every later nonempty cutoff. A strict upper
bound below $1/N(T)$ on cofinal cutoffs would prove RH and simplicity. This
unnormalized estimate is open. Vanishing of $A_T$ at cofinal cutoffs is
equivalent to RH together with analytic simplicity at all nontrivial zeros.
The sine Palm expected count in $(0,r]$ is
at most $\pi^2r^3/9$. A one-sided upper comparison of the actual first-gap
mass in $[0,r_T]$ with this pair integral, accurate to $o(1/N(T))$ at cofinal
cutoffs, suffices when $N(T)r_T^3\to a$ and $\pi^2 a/9<1$.
[Lean proof](Analysis/ActualFirstGapMarginal.lean).
[Theorem 2(iv) and Section 5.2](https://arxiv.org/abs/2311.13441).

## Absolute Gaussian recovery and the two-prime Fejér certificate

Write $N=N(T)>0$, $C=\sum_\gamma m(\gamma)^2$, $E=C-N$, and $L=\log T/(2\pi)$.
Every original positive ordinate occurrence keeps its multiplicity. With $a>0$,
$U=\sum_{\gamma_i\ne\gamma_j}\exp(-aL^2(\gamma_i-\gamma_j)^2)$ sums ordered pairs.
The reconstructed power $R(a,T,b)$ satisfies
$|E+U-N(R-1)|\le3N\exp(-b)$ for every $b\ge0$. At $b=\log(12N)$ put
$S=N(R-1)$. A strict upper bound $S<1$ forces $E<5/4$, hence $E=0$ by parity.
Conversely $E=0$ gives such an upper bound at a sufficiently large positive integer
precision. Existence at arbitrarily large cutoffs is equivalent to RH and analytic
simplicity of every nontrivial zero. The cofinal upper bound is **open**.
[Absolute certificate and global equivalence](Analysis/GaussianAbsoluteCollision.lean).

If $\delta>0$ bounds the unfolded separation of every pair of different ordinates
from below, $U\le N^2 e^{-a\delta^2}$. Thus $a\ge\log(4N^2)/\delta^2$ gives
$U\le1/4$, $|S-E|\le1/2$, and the exact integer decoder
$E=2\lfloor(S+1)/2\rfloor$. If there are no positive gaps, $U=0$.
For an attained positive gap $d$, its two orientations force
$a d^2>\log(8/5)$ whenever the certificate passes.
The actual width-two packing bound also gives $4a>\log(2W/15)$ at every sufficiently
large passing cutoff, with $W=T\log T/(2\pi)$. These are necessary bounds.
The minimum-gap formula is sufficient and its uniform arithmetic control is open.

At physical frequency $u=h\log T$ the signed amplitude is
$\mathcal L_T(u)-\sum_{j=1}^{J}u^{2j}H_{2j,T}(u)/(2j)!$, where
$H_{2j,T}(u)=\sum_\rho e^{iu\gamma}(\beta-\tfrac12)^{2j}$ with multiplicities.
The exact integrand retains the signed cross term with the reflected Landau sum
and the square of the whole horizontal correction. The verified choice is
$J=\lceil(\log(N+1)+|h|\log T+1+b)/(2\log 2)\rceil$.
One order at $B\log T$ suffices on $|h|\le B$. The full integral uses all real
frequencies. Its Gaussian weight has standard deviation $\sqrt a/(\sqrt2\pi)$
in $h$. In the proved tangent band $|u|\le(4/3)\log T$, the Fourier weight is at
most $(8/3)\sqrt{\pi/a}$. This tends to zero along passing cutoffs.
The uniform rational prime main term has the additional numerator and frequency
restrictions in [RationalLandauMovingBand](Analysis/RationalLandauMovingBand.lean).

The full integral can also be certified on a finite interval. At
$B^2=(2a/\pi^2)\log(4\sqrt2\,(N+1)^2)$, discarded absolute power is between
zero and $1/4$. Integrating the signed squared amplitude over $[-B,B]$ and
subtracting $N$ gives the band excess $S_B$. At a nonempty cutoff $T>1$,
existence of a positive integer precision with $S_B<1$ is equivalent to $C=N$.
Under the same separation precision, $|S_B-E|\le 1/2$ and
$E=2\lfloor(S_B+1)/2\rfloor$. The discarded power and the unequal-height mass enter
with opposite signs. Every Taylor order used in the integral is bounded by the order at $B\log T$.
The remaining arithmetic estimate is the strict bound $S_B<1$ along cofinal cutoffs.
[Finite Fourier band and cofinal equivalence](Analysis/GaussianCollisionFiniteBand.lean).

The two-prime Fejér test uses a finite rectangle of rational words in $2$ and $3$.
At each nonempty height above one, existence of a Gaussian test $S<1$ is equivalent
to existence of a Fejér test $F_M<N+2$. Its zero word forces
$N^2<(N+2)(M+1)^2$. Signed Landau reconstruction gives $1/4$ absolute error
for the entire Fejér average as well, uniformly in $M$. Existence of a signed
reconstructed Fejér value below $N+7/4$ is likewise equivalent to $C=N$. Increasing Taylor order
reduces reconstruction error. A cofinal upper estimate for either actual power
requires additional arithmetic control.
[Frequency and precision estimates](Analysis/GaussianCollisionBandwidth.lean).
[Two-prime Fejér certificate](Analysis/TwoPrimeCompactCollision.lean).

## Fluctuations after subtracting the actual occurrence mean

Let $q=(I-P_V)e_1$ for the physical first-site indicator and let
$Y_\gamma=\langle c_\gamma,q\rangle_P$. Center $Y_\gamma$ by its mean over
all original zero occurrences at each cutoff. For every integer $k\ge2$ its
covariance with $\cos(\gamma\log k)$ tends to
$\frac12\langle e_k,q\rangle_P$. Finite Cauchy–Schwarz bounds the square of
every such covariance by the empirical variance. If that variance tends to
zero along any unbounded cutoff sequence, all coordinates of $q$ after
the first vanish. The legal conductor-two residue has first value $1/2$,
so its orthogonality to $q$ eliminates the first coordinate as well.
Thus vanishing of this unscaled centered variance is equivalent to RH.
If RH fails, a fixed cosine covariance bounds this variance away from zero
at all sufficiently large cutoffs, and the standardized observations have
uniformly bounded support. Vanishing of the actual variance remains open. [Lean proof](RH/ParetoOrdinateCenteredFluctuations.lean).

For the limiting law itself, put $a_m=P(m)q(m)$ and choose independent
uniform phases $U_p$ on the unit circle for the primes. Set
$Z_m=\prod_{p\mid m}U_p^{v_p(m)}$. At a uniformly sampled original
occurrence, $Y_\gamma-\overline Y_T$ converges in distribution to
$\sum_{m\ge2} a_m\operatorname{Re} Z_m$. Indeed, every nontrivial
character of a finite vector $(\exp(i\gamma\log p))_p$ has frequency
$\log r\ne0$ for a positive rational $r\ne1$. Fixed-frequency ordinate
equidistribution and Weyl's criterion give joint Haar measure on each
finite prime torus. Cauchy–Schwarz gives $\sum_m |a_m|\le\|q\|_P$, so the
tails of the cosine series are uniformly small, and the first coefficient
is removed by centering in the limit. Haar character orthogonality then gives
$\lim_T\operatorname{Var}_T(Y)=\tfrac12\sum_{m\ge2}a_m^2$. This derivation
uses the fixed-frequency theorem described by
[Ford and Zaharescu, Section 1](https://arxiv.org/abs/math/0405459).

The exact limit is formalized in
[ParetoOrdinateVarianceBounds](RH/ParetoOrdinateVarianceBounds.lean).
For any Pareto vector $v$, `rowObservationVariance_tendsto` gives
$\sigma^2(v)=\tfrac12\sum_{m\ge2}(P(m)v(m))^2$. For the first-site
residual put $\delta=\|q\|_P^2$. Its first coefficient is $\delta$, and
the signed sum of the other odd coefficients is $-\delta$. The exact tail
mass $1/(M+1)$ and finite Cauchy–Schwarz give
$$
\delta^3/32\ \le\ \sigma^2(q)\ \le\ \delta/12 .
$$
Consequently a limiting variance at most $\varepsilon$ gives
$\delta^3\le32\varepsilon$. A zero $s$ with $\Re s>1/2$ forces
$$
\sigma^2(q)\ \ge\ \frac1{32}
\left((2\Re s-1)\frac{|1-2^{-s}|^2}{|s|^2}\right)^3 .
$$
Here the normalized Mellin vacancy is $2\delta$.

Write $q_r=(I-P_{V_r})e_1$. At every height the variance difference
between $q_r$ and $q$ is at most
$(\|q_r\|+\|q\|)\sqrt{\|q_r\|^2-\delta}$. In particular every cofinal rank
schedule gives the same limit. For a physical Fourier head through $M$,
put $C_T(u)=N(T)^{-1}\sum_\gamma\cos(u\gamma)$, counting multiplicities,
and $a_m=P(m)q_r(m)$. The head variance is the quadratic form with entries
$$
\tfrac12[C_T(\log(m/n))+C_T(\log(mn))]
       - C_T(\log m)C_T(\log n).
$$
The absolute error from replacing the full variance by this head is at most
$4\|q_r\|^2/\sqrt{M+1}$, uniformly in $T$. These estimates allow independent
choices of cofinal ranks, heights and physical cutoffs. Fixed-frequency FMZ
limits evaluate the quadratic form for fixed coefficients. The open arithmetic
estimate is a vanishing upper bound for the signed form along cofinal finite
residuals. The critical-line Mellin kernel identity
`MellinFrequency.kernel_row_zero_of_zeta_zero`
concerns Mellin evaluations of legal atoms. Its zero row supplies no such upper
bound for the cosine observations.

[ParetoFirstSiteFourierGram](RH/ParetoFirstSiteFourierGram.lean) gives a
height-uniform arithmetic bound. Write
$d_r=\det(G_r^{\rm tail})/\det(G_r)=2\|q_r\|^2$. For every $M\ge 1$,
`finiteFourierVariance_le_gram_det` gives
$$
 F_{T,r,M}\le\left(\tfrac12-\tfrac1{M+1}\right)\frac{d_r(1-d_r)}2 .
$$
Subtracting the first coefficient removes the constant cosine. The two factors
in the estimate are the Pareto mass of sites $2,\ldots,M$ and the squared
Hilbert norm remaining after deleting the first coordinate of $q_r$.

On $T=r=j$, $M=j+1$, put
$A_j=\tfrac12\sum_{n=2}^{j+1}(P(n)q_j(n))^2$.
`finiteGramDiagonal_eq_inverseGram` expresses $A_j$ as a half-sum of squared
pairings through the finite inverse Gram matrix. The arithmetic truncation has an exact
remainder. By `finiteGramDiagonal_remainder`, the omitted half-sum is at
most $1/[4(M+1)(M+2)]$ after physical site $M$, uniformly in legal rank.
Both $F_{j,j,j+1}$ and $A_j$ converge to
$L$. Their difference tends to zero by
`finiteFourierVariance_sub_gramDiagonal_tendsto`. The limit theorems also allow independently growing cutoffs.
`rh_iff_finiteGramDiagonal_liminf` identifies the remaining obligation.

[First-site Gram certificate](RH/ParetoFirstSiteGramCertificate.lean) proves
$\operatorname{finiteGramDiagonal}(r,M)\le 10439/10500000<10^{-3}$ for every
$r\ge59$ and every arithmetic head $M$. The same upper bound holds for $L$.
Eleven residue atoms of period dividing $60$ give rational trials for the
first five point indicators. Signed polarization controls sites $2$ through
$5$. A bound on the residual norm covers all later sites. Lean checks the
head sums and the periodic tail enclosures in exact rational arithmetic.

[First-site Möbius loads](RH/ParetoFirstSiteMobiusLoads.lean) uses the legal
trial $v_N=(I-D_2)c_N$, where $c_N$ is the canonical Möbius approximation
to the constant and $D_2$ is the unscaled integer dilation. Its error
$h_N=e_1-v_N$ vanishes on physical sites $1,\ldots,N$. The prime number
theorem gives $\eta_N=\|h_N\|/\sqrt{N+1}\to0$. Consequently
$|\langle g,h_N\rangle_P|\le\eta_N$ for every test whose physical values
have absolute value at most one. In particular this holds simultaneously
for every residue atom. For $N\ge1$ and $r\ge2N+1$, let $c_{r,i}$ be the
finite inverse-Gram coefficients of $e_1$. Then
$\|q_r\|^2=-\sum_i c_{r,i}\langle r_{i+2},h_N\rangle_P$.
[First-site coefficient growth](RH/ParetoFirstSiteGramGrowth.lean) proves
$\sum_i |c_{r,i}|\to\infty$ along all ranks. Each odd-prime coefficient
functional equals one on $e_1$. A sum over $m$ distinct odd primes takes
the value $m$ on $e_1$ and has absolute value at most one on every residue
atom. The resulting finite tests, combined with the Möbius bound, force
the divergence.

[Moving conductor estimate](RH/ParetoFirstSiteGramConductorTail.lean) removes
a growing range in absolute value. Write $\ell_{N,d}=\langle g_d,h_N\rangle_P$,
index $c_{r,d}$ by physical conductor $2\le d\le r+1$, and put
$\Phi(N)=((6+\log N)\log(6+\log N))^{1/11}$. For some $b>0$,
$K_N=\lfloor\exp(b\Phi(N))\rfloor$ tends to infinity and satisfies
$K_N=o(N^\varepsilon)$ for every $\varepsilon>0$. Uniformly over every legal rank,
$\sum_{d\le K_N}|c_{r,d}\ell_{N,d}|=O(\exp(-3b\Phi(N)))$.
At $r=2N+1$, the signed sum above $K_N$ tends to $-\|q\|^2$.

[Reciprocal tail and moving trial](RH/ParetoFirstSiteGramTrialTail.lean)
also removes the first-site contribution at the higher conductors. Let
$H_{r,K}=\sum_{K<d\le r+1}c_{r,d}/d$. If $m\le r$ and $m+1\le K$, then
$H_{r,K}^2\le42(\|q_m\|^2-\|q_r\|^2)$. In particular $H_{r,K}\to0$
uniformly in the rank as $K\to\infty$. At each physical site $1\le n\le K$,
the high-conductor pairing with $e_n$ is exactly $H_{r,K}/(n+1)$.
For the actual Möbius trial $v_N$ and $r=2N+1$, the remaining quantity is
$\sum_{d>K_N}c_{r,d}\langle g_d,v_N\rangle_P\to\|q\|^2$.
Its vanishing remains open.

The finite [Möbius transposition](RH/MobiusColumnPairing.lean) writes the
signed sum as $-\sum_{j=1}^{r+1}x_r(j)(B_j-B_{j+1})$, with $B_{r+2}=0$.
Here $B_j=\sum_{K<jm\le r+1}\mu(m)\ell_{jm}$ for $K\ge1$. When $2j>r+1$
and $K<j\le r+1$, this column consists of the single load $\ell_j$.

The [aggregate coefficient estimate](RH/ParetoFirstSiteGramPrefix.lean) gives
$\sum_{2\le d\le\min(K,r+1)}|c_{r,d}|\le2\sqrt{2}\,K^{3/2}\|x_r\|_P$.
Uniform tightness of the projection tails improves the left side to
$o(K^{3/2})$ uniformly over all ranks. The [moving cutoff](RH/ParetoFirstSiteGramCutoff.lean)
removes every $0<b\le2a/3$ whenever $\eta_N\le D\exp(-a\Phi(N))$ eventually,
including the endpoint. The remaining trial pairing still has limit $\|q\|^2$.

**Conditional reduction.** For trial loads let
$E_N=\sum_{j=1}^{r+1}j(j+1)(B_j-B_{j+1})^2$, with $r=2N+1$.
For $m+1\le K_N$, the squared high-conductor pairing is at most
$\|x_r-x_m\|_P^2 E_N$. If RH fails, $E_N\to\infty$ by taking $m=K_N-1$.
A bounded cofinal subsequence of $E_N$ would suffice for RH.
**Open.** Prove decay of the product or cancellation of the signed pairing. The available reciprocal-charge
bound controls the point-source term. The dyadic trial still contributes its own loads.

**Open.** Prove $\liminf_{j\to\infty} A_j=0$ by an arithmetic estimate.

## Dyadic dilation and the physical first-site marginal

[MellinDilationFirstSite](RH/MellinDilationFirstSite.lean) proves that normalized
dyadic dilation multiplies each critical-line Mellin feature by the phase
$2^{-it}$. The correlation determinants agree at every finite rank on the
same frequency tuple, including repeated frequencies. Every dyadically
dilated legal vector vanishes at site $1$. For the original legal space,
the one-conductor marginal is $1/(2\log 2)$ and the exact two-conductor
marginal is approximately $0.7245114070$. Both give lower bounds for
$K_V(1,1)$. Determinant data alone cannot recover this physical evaluation.

## A separated pair of height intervals suffices for the first-site criterion

[ParetoOrdinateHeightBands](RH/ParetoOrdinateHeightBands.lean) uses the original
multiplicity labels in two intervals $(aT,bT]$ and $(cT,dT]$. Dividing their
signed residual Gram sum by $N(T)^2$ gives the unconditional limit
$(b-a)(d-c)(1-K_V(1,1))/2$ for fixed positive endpoints in $(0,1]$.
The intervals $(T/4,T/2]$ and $(3T/4,T]$ give $(1-K_V(1,1))/32$.
RH is equivalent to this statistic falling below each positive tolerance at
arbitrarily large heights. The centered Landau estimators give the same
limit by Ingham recovery. Selberg density at exponent two at the band endpoints
bounds the finite-height change of estimator.

[ParetoOrdinateFiniteBands](RH/ParetoOrdinateFiniteBands.lean) proves the same
limit for finite legal ranks increasing at any rate. The two band load vectors
paired through the inverse residue Gram matrix tend to $K_V(1,1)/32$.
Reaching $1/32$ is equivalent to RH. In particular, `rh_iff_landau_finite_band`
expresses RH as a nonpositive liminf with the legal rank and each Landau head
cut off at the integer part of its height. A single right-half-strip zero
forces a persistent positive lower bound here. The liminf estimate is open.

## Exact inversion at a fixed height using primes 2 and 3

For the finite occurrence sample at height $T$, put $Z_T(u)=\sum_j e^{iu\gamma_j}$ and $N_T=\#\{j\}$. The map $t\mapsto(e^{it\log 2},e^{it\log 3})$ is injective. With $n=M+1$, $W_n=\{0,\ldots,n-1\}^2$, and $\omega_a=a_1\log2+a_2\log3$, define
$$
E_{T,n}(s)=\frac1{n^4}\sum_{a,b\in W_n}
      \cos\bigl(s(\omega_a-\omega_b)\bigr)\,
      |Z_T(\omega_a-\omega_b)|^2.
$$
The sum uses finitely many characters on the compact two-prime torus at each $n$. The multiplicity labels include every occurrence of a zero. Lean proves
$$
\lim_{n\to\infty}E_{T,n}(s)
=\#\{(i,j):\gamma_i-\gamma_j=s\}.
$$
Hence the entire finite pair measure can be recovered, and summing the atoms against a test gives its exact finite-height integral. At $s=0$, the limit is $C_T=\sum_y m_T(y)^2$, where $m_T(y)$ counts all occurrence labels at ordinate $y$. Here there is a finite upper certificate
$$
\max(C_T,N_T^2/n^2)\ \le\ E_{T,n}(0),\qquad
\lfloor E_{T,n}(0)\rfloor=C_T\quad\text{eventually for each fixed }T.
$$
The first lower bound follows from the product Fejér kernel on differences, which is nonnegative and equals one on coincident ordinates. The second follows from the $n^2$ terms with $a=b$. For arbitrary translations of all ordinates, $Z_T(u)$ picks up a common unit phase; its modulus and the sums above are invariant.

A symmetric off-line pair or a multiple zero forces $C_T-N_T\ge2$ eventually. Consequently
$$
\mathrm{RH}\ \text{and simple nontrivial zeros}\ \Longleftrightarrow\
\text{for arbitrarily large }T\text{ there is a finite }n\text{ with }E_{T,n}(0)<N_T+2.
$$
Every such certificate requires $n^2>N_T^2/(N_T+2)$. Every fixed window eventually fails the strict certificate as the height increases. This is an absolute finite-count condition. The fixed-height inversion gives no uniform word cutoff or upper estimate as $T$ grows.

Lean files: [TorusCollisionReconstruction](Analysis/TorusCollisionReconstruction.lean), [TwoPrimeCompactCollision](Analysis/TwoPrimeCompactCollision.lean), [TwoPrimeGapAtoms](Analysis/TwoPrimeGapAtoms.lean).

## Two primes on consecutive zero occurrences

Use the genuine interior gaps of the list through height $T$, repeating each
zero according to its analytic multiplicity. For a positive width $M$, put
$K_{p,M}(d)=|M^{-1}\sum_{a=0}^{M-1}p^{iad}|^2$ and sum the product
$K_{2,M}(d)K_{3,M}(d)$ over the adjacent gaps to obtain $S_M(T)$.

**Established.** At fixed $T$, the score tends to the number of tied interior
gaps, and bounds this integer from above at every positive width. In particular,
$$
\sum_\tau m_\tau(m_\tau-1)<2
\quad\Longleftrightarrow\quad \exists M\ge1,\ S_M(T)<1.
$$
The cofinal version is equivalent to RH together with simplicity of every
nontrivial zero. The signed Fourier expansion evaluates the frequencies
$(a-c)\log 2+(b-d)\log 3$ on the actual consecutive gaps. For $T\ge0$ it gives
$\max(N(T)-1,0)-S_M(T)\le (M-1)(\log 2+\log 3)T$. Thus widths
$M=o(\log T)$ have normalized score tending to one.

**Open.** Produce the strict unnormalized upper bound at arbitrarily large
heights. In fact, all rectangles with $(M-1)\log 6\le b\log T$ eventually fail for each $b<1/(2\pi)$. The published uniform inverse-logarithmic Landau band $\log n\le(\log T)/8$ lies within this exclusion.

**Verified first-zero bandwidth bound.** The following estimate uses the first zero of each geometric sum.
Fix $0<\theta<1$ and suppose $M\log 3\le\theta\log T$. Choose
$1<a<1/\theta$. Since the sum of all interior gaps is at most $T$ and
$N(T)\sim T\log T/(2\pi)$, a fraction at least $1-1/a-o(1)$ of the gaps
satisfy $d\le 2\pi a/\log T$. For those gaps and $p=2,3$, put $x=d\log p$.
Then $Mx/2\in[0,\pi a\theta]$ and
$K_{p,M}(d)=(\operatorname{sinc}(Mx/2)/\operatorname{sinc}(x/2))^2$
with $\operatorname{sinc}(0)=1$. The numerator has a positive minimum on
that compact interval and the denominator is at most one. Thus
$S_M(T)\gg_\theta N(T)$ throughout this range. Any cofinal certifying
sequence must have $\liminf M\log 3/\log T\ge1$. The Lean theorem uses the
extended-real lower limit so divergence to $+\infty$ is included.

**Signed cancellation at an explicit width.** At a positive interior gap $d$ let
$r(d)=\max_{p=2,3}|p^{id}-1|$ and put $B(T)=\sum_{d>0}4/r(d)^2$, summing
once per interior edge. The geometric-series identity bounds the coordinate
with the larger chord, and the other normalized coordinate has modulus at
most one. If $J(T)$ is the number of tied interior edges, then
$
0\le S_M(T)-J(T)\le B(T)/M^2.
$
Taking $M_*(T)=1+\lceil\sqrt{(N(T)+1)B(T)}\rceil$ makes this remainder
strictly less than $1/(N(T)+1)$ at every height. At this width $S_{M_*}(T)<1$
is equivalent to $J(T)=0$. For the signed sum $R_M$ over unequal word pairs,
the exact identity is $M^4 S_M=R_M+\max(N(T)-1,0)M^2$.
A tied edge contributes one to the score at every width. Excluding even one
persistent tied edge at cofinally many cutoffs remains open.

In the all-pair Fourier formula, retaining the diagonal and both
orientations of consecutive pairs gives $N(T)+2S_M(T)\le E_{T,M}(0)$.
Its zero-word contribution requires $N(T)^2<(N(T)+2)M^2$ to certify
$E_{T,M}(0)<N(T)+2$. The largest word is $X=6^{M-1}$. Substituting the
uniform rational Landau error allowance term by term gives a squared
allowance of at least $C^2X^5/M^4$ for this word against the unit word.
At large widths satisfying the necessary condition this allowance alone
exceeds $N(T)+2$, even before transferring the real-part weights to
ordinate phases. An estimate for the signed adjacent trace or a sharper
estimate for the averaged all-pair power remains open.

[ConsecutiveTwoPrimeCollision.lean](Analysis/ConsecutiveTwoPrimeCollision.lean)
· [ConsecutivePrimeKernelBandwidth.lean](Analysis/ConsecutivePrimeKernelBandwidth.lean)
· [Uniform rational Landau estimate](Analysis/ActualUniformRationalLandau.lean)
· [Inverse-logarithmic precision](Analysis/ActualRationalLandauLogPowers.lean)

## Bandwidth required for the triangular Fourier certificate

Write $F_T(R)$ for the triangular average of $|Z_T(u)|^2$ over
$[-R,R]$ with weight $(1-|u|/R)/R$. If $N_T\ge 6$, a certificate
$F_T(R)<N_T+2$ requires
$$
  R>\frac{N_T^2}{2T(N_T+2)}.
$$
For fixed $0<c<1/(4\pi)$, every positive bandwidth $R\le c\log T$
therefore fails the certificate at all sufficiently large heights. This
bound follows from the contribution of frequencies near zero and applies
even when the ordinates are simple. The upper bound $F_T(R)<N_T+2$ at
arbitrarily large $T$ remains open.

The generic bound is `triangularBandEnergy_coherent_lower` in
[OrdinateTriangularIntegral](Analysis/OrdinateTriangularIntegral.lean).
The actual-zero declarations `bandwidth_necessary_for_actualTriangular_certificate`
and `eventually_log_band_fails_certificate` are in
[ActualZeroTriangularIntegral](Analysis/ActualZeroTriangularIntegral.lean).

## Selberg comparison on a triangular Fourier window

[ActualSelbergTriangularComparison](Analysis/ActualSelbergTriangularComparison.lean)
proves `selberg_two_triangular_trace_error` for the same zero occurrences
as the collision certificate. Write $Z_T$ for the ordinate sum and $L_T$
for the centered Landau sum. For $0\le R\le\log T$, the Selberg density
bound with slope two and constant $C$ at height $T$ implies
$$
\int_{-1}^{1}(1-|x|)
 \left|\frac{Z_T(Rx)-L_T(Rx)}{T}\right|^2\,dx
 \le \frac{4C^2R^4}{135(\log T)^2}.
$$
The triangular fourth moment is exactly $1/15$. The density premise is
explicit. At a radius proportional to $\log T$, this upper bound is of
order $(\log T)^2$ for fixed $C>0$. The strict upper certificate for every
projected ordinate to be simple remains open.

## Consecutive gaps and all-pairs power

[HomometricConsecutiveGaps](Analysis/HomometricConsecutiveGaps.lean) proves that two sorted lists with the same size, first point, last point, and Fourier power at every real frequency can have different adjacent counts. In [Bloom’s example](https://doi.org/10.1016/0097-3165(77)90013-9), the width-four counts are three and four. A second pair of nine-occurrence lists has three and two tied neighbors. The declaration `sum_difference_power` proves the common-power identity for sums and differences of any two finite real samples.

For actual zeta zeros, let $H(\tau)$ count the occurrences at an occupied height, $C=\sum_\tau H(\tau)^2$, and $Z$ count the tied consecutive pairs. [MicroscopicFirstGapVacancy](Analysis/MicroscopicFirstGapVacancy.lean) proves $Z=N-\#\{\tau\}$ and the finite identity $C=N+2Z+\sum_\tau(H(\tau)-1)(H(\tau)-2)$. In particular $C=N+o(N)$ suffices for $Z=o(N)$. The three-prime adjacent transform uses the chronological indices $j,j+1,j+2$ in its input.

## Signed Haar energy at the PCC scale

Let $D_T=T\log T/(2\pi)$ and let $f$ be real, smooth, even and compactly supported. The Fourier transform uses $e^{-2\pi i v x}$. Three-prime words on $2,3,5$ give a positive mesh $h_T<T^{-3}$ for all sufficiently large $T$. For each $k\in\mathbb Z$, put
$$
b_{T,k}=\int_{\operatorname{round}(v\log T/h_T)=k}\widehat f(v)\,dv,\qquad
A_{T,k}=Z_T(kh_T).
$$
Write $b^+=\max(b,0)$ and $b^-=\max(-b,0)$. The two circle functions with Fourier coefficients $\sqrt{b_{T,k}^{\pm}}A_{T,k}$ are defined in Haar $L^2$ at fixed $T$. Parseval converts the rounded physical test **exactly** to
$$
\frac{\|F_{T,+}\|_2^2-\|F_{T,-}\|_2^2-f(0)C_T}{2D_T}.
$$
Every integer cell is included; $\widehat f$ need not have compact frequency support. Multiplying each coefficient by a phase of modulus one preserves the two norms. The frequency rounding has vanishing error at this normalization. Thus the limits of these signed Haar energies characterize ordinary positive-gap PCC. Positive rational inner and outer radii give a countable family of smooth plateau tests whose endpoint inequalities also determine it, using continuity of the sine gap mass. The zero-index Fourier cell has width $h_T/\log T$. For $|\widehat f|\le C$ its normalized contribution is eventually at most $C/(\pi T^2)$ in absolute value. The separate collision subtraction $f(0)C_T/(2D_T)$ remains in the exact statistic.

Lean files: [RoundedFourierCellParseval](Analysis/RoundedFourierCellParseval.lean), [MontgomerySignedHaarCriterion](Analysis/MontgomerySignedHaarCriterion.lean), [MontgomeryRationalPlateau](Analysis/MontgomeryRationalPlateau.lean), [MontgomeryRationalHaarEnvelope](Analysis/MontgomeryRationalHaarEnvelope.lean), [RoundedFourierZeroCell](Analysis/RoundedFourierZeroCell.lean), [MontgomeryNonconstantHaarCriterion](Analysis/MontgomeryNonconstantHaarCriterion.lean).

## Translated Gaussians and the absolute collision threshold

Let \(N=N(T)>0\), \(d_{ij}=(\log T)(\gamma_i-\gamma_j)/(2\pi)\), and
\(P_s=\int_{\mathbb R}|Z_T(h\log T)|^2w_a(h-s)\,dh\) for \(a>0\), where
\(Z_T(u)=\sum_i e^{iu\gamma_i}\) uses every original occurrence. The translated
Gaussian transform gives the exact deficit
\[
P_0-P_s=\sum_{i,j}e^{-a d_{ij}^2}
  \bigl(1-\cos(2\pi s d_{ij})\bigr).
\]
For \(B\ge0\), the true power outside \([-B,B]\) is bounded by
\(2e^{-\pi^2B^2/a}P_B\le 2e^{-\pi^2B^2/a}P_0\).
The signed reconstructed integral over the band differs from the true band
power by at most \(1/4\) in ordered-pair units. Choosing
\[
B_\star^2=\frac{a}{\pi^2}\log\frac{8(N+2)}3
\]
makes a reconstructed integral below \(N+1\) imply \(P_0=C+U<N+2\)
at the same precision. Both an off-line reflected pair and a multiple
critical zero would have \(C\ge N+2\).

For every sufficiently high pass the width-two packing bound gives
\(4a>\log((T\log T/(2\pi))/12)\). The cofinal strict upper bound remains
open. The equivalence with RH and simplicity is proved in
[GaussianCollisionTranslatedBand](Analysis/GaussianCollisionTranslatedBand.lean).
The classical Fourier input is the transform of a translated Gaussian.
[Equation (21.7.5)](https://books.physics.oregonstate.edu/GMM/ftransex.html)

For any prescribed inner radius \(H=H(T)\ge0\), a local zero-count estimate
bounds the central part of the **signed reconstructed** integral. There is an
absolute \(K>0\) such that at every sufficiently large height its contribution
over \(|h|\le H\) is at most \(D_T(H)/\sqrt a\), where
\[
D_T(H)=\pi e^{H^2}\bigl(KN\log(T+3)+1/4\bigr).
\]
At reference precision \(\pi^2\), the physical Gaussian on each pair is
dominated by \(4/(4+(\gamma_i-\gamma_j)^2)\) once \(\log T\ge1\).
The local zero count bounds the sum of this Cauchy kernel for each occurrence.
This argument includes all multiplicities.

Choose a positive integer \(a\) with \(H\le B_\star\) and
\(D_T(H)/\sqrt a\le1/4\). The remaining cofinal condition is that for some
such \(a\) the reconstructed integral over \(H<|h|\le B_\star\) is strictly
less than \(N+3/4\). This condition is equivalent to RH together with
simplicity of all nontrivial zeros. With \(L=\log T\), the inverse-logarithmic
Taylor precision theorem reaches \(|u|\le4L/3\) for \(u=hL\). Its geometric
comparison extends to \(4L/3+\sqrt L\). Taking \(H(T)=4/3+1/\sqrt L\)
puts the entire remaining integral beyond that comparison frequency.
For rational \(u=\log(n/m)>0\), the numerator condition
\(\log n+3u/2\le\theta L\) implies \(u\le2\theta L/5\), since
\(\log n\ge u\). The outer integral upper bound remains open.
[GaussianCollisionOuterBand](Analysis/GaussianCollisionOuterBand.lean) ·
[RationalLandauInghamTangent](Analysis/RationalLandauInghamTangent.lean)

## What FMZ supplies at fixed frequencies

At fixed nonzero rational frequencies, the squared FMZ main terms yield an unconditional collision-subtracted all-pair series on the $T^2$ scale under the module's weighted summability hypothesis. A fixed prime-power cosine mode even tends to positive infinity after division by $D_T$. The mixed balanced three-prime ratio words have zero arithmetic main term when nontrivial. In the active mesh, the nonzero order $k$ is the balanced rational word with prime exponents $(-ka,k(a-b),kb)$. Its prime-power main term vanishes exactly. Writing $r_{T,k}$ for the actual one-ordinate FMZ residual in its height normalization gives $Z_T(kh_T)=T r_{T,k}$ for $k\ne0$ and $Z_T(0)=N_T$. The physical signed test can consequently be expressed at its original scale using
$$
\frac{T^2\sum_{k\ne0} b_{T,k}|r_{T,k}|^2-C_T f(0)}{2D_T}.
$$
The difference from the full rounded expression is the normalized central-cell term bounded above. Controlling the displayed sum as the words and cells vary with $T$ is the specific FMZ remainder problem for PCC. The weights $b_{T,k}$ can have either sign. The fully composed theorem is `exists_two_three_five_rational_noncentralFMZ_envelopes`. If $f_{r,s}$ is one on $[-r,r]$ and zero outside $(-s,s)$, write $X_T(f_{r,s})$ for the displayed statistic and $G(q)=\int_0^q(1-\operatorname{sinc}^2(\pi u))\,du$. Ordinary positive-gap PCC holds exactly when, for every rational $0<r<s$ and every $\epsilon>0$, eventually $G(r)-\epsilon\le X_T(f_{r,s})\le G(s)+\epsilon$.

The amplitude error estimate retains the collision correction. A cofinal bound below $N_T+2$ for the weighted actual power from any cosine-inverse test equal to one at zero and nonnegative on positive gaps also yields RH with simple zeros. For Fourier weight $w$ and model amplitude $B$, define $H=\int |w||Z-B|^2$ and $E=\int |w||B|^2$. The difference of the signed spectral powers is bounded by $H+2\sqrt{EH}$. Applying this to actual compact tests requires hypotheses at the physical normalization on both the energy error and the collision term.

A circle model illustrates loss of uniformity. The probability density $1+\cos(2\pi n x)$ agrees with Haar on every fixed finite collection of Fourier coefficients for all large $n$. Its nonconstant Fourier energy stays $1/2$. Its autocorrelation integrated over the unfolded width $q$ gives $q+\sin(2\pi q)/(4\pi)$. Fixed-mode convergence alone does not authorize the moving-scale limit. No such discrepancy is asserted for zeta itself.

Lean files: [MontgomeryFixedRationalPairSeries](Analysis/MontgomeryFixedRationalPairSeries.lean), [MontgomeryThreePrimeFMZResidual](Analysis/MontgomeryThreePrimeFMZResidual.lean), [MontgomeryThreePrimeFMZCriterion](Analysis/MontgomeryThreePrimeFMZCriterion.lean), [MontgomeryAmplitudeResidual](Analysis/MontgomeryAmplitudeResidual.lean), [MontgomeryFixedModesEscape](Analysis/MontgomeryFixedModesEscape.lean).

The open statements are the signed physical Haar-energy asymptotics for PCC and the cofinal two-prime upper certificate for RH with simple zeros. Neither is assumed in the fixed-height reconstruction.

[Compact Orbit, current proofs](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html) · [Compact Orbit, November 18 notation](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/november-18.html) · [Ford, Meng and Zaharescu, simultaneous fractional parts of zeta zeros](https://arxiv.org/abs/1511.06814) · [Earlier prime and Mellin sine-kernel transfer](THEOREM_CATALOG_PRIME_BULK_KERNEL_TRANSFER.md).
