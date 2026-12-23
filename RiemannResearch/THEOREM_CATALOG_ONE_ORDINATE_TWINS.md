# One-ordinate tests for infinitely many twin primes

[OneOrdinateTwinCriterion.lean](Analysis/OneOrdinateTwinCriterion.lean) uses
`RiemannResearch.Analysis.OneOrdinate`. The block counts the first member
in $(x,2x]$ even when its partner lies beyond the right edge.

## Conditional comparison for three-prime cofactor leakage

[ParetoSieveBudget.threeFactorShortfall](Analysis/ParetoSieveBudget.lean)
gives $hbj-c\ge 11/3800$ on $1/5\le h\le 1/4$ when the two-divisor
multiplier satisfies $b\ge 56/45$, the three-prime mass satisfies
$j\ge (27/12)(1-3h)^2$, and the scaled credit satisfies
$c\le (6/5)(207/6080)$. The arithmetic identifications and bounds for
these coefficients are open formalization obligations. The independent
signed lower bound for actual shift-two rows remains open.

The balanced subregion with least cofactor exponent $21/64$ has a separate
scalar estimate. `cofactor_product_lower` bounds the denominator on the
three-factor simplex, and `balancedCofactor_budget` checks that eight
right rectangles less the restricted charge exceed $149/2000000$.
Connecting these coefficients to the arithmetic counts remains open.

## Signed profile on the frequency lattice

[OrdinateLatticeProfile](Analysis/OrdinateLatticeProfile.lean) uses
`RiemannResearch.Analysis.OrdinateLatticeProfile`. For the profile $F$
below, `signed_moments` proves that when $w\ne0$ and $\cos w=1$,
$(1-\cos(wt))\,dt$ has mass one on $[1,2]$. Its averages of $1/t$
and $1/t^2$ are $-w\Im F(w)$ and $-w^2\Re F(w)$ respectively.
`lattice_bounds` puts these in $[1/2,1]$ and $[1/4,1]$ for
$w=2\pi n$ with nonzero integer $n$. These deterministic estimates
require a frequency comparison before application to logarithmic prime phases.

## Observed centering on a dyadic ordinate interval

[OrdinateAnnularCenter](Analysis/OrdinateAnnularCenter.lean) uses
`RiemannResearch.Analysis.OrdinateAnnularCenter`. Put $z=uS$,
$J(z)=\int_1^2 e^{izy}dy$, $M(z)=\int_1^2(\log y)e^{izy}dy$,
$F(z)=M(z)-M(0)J(z)$ and $\Delta f(u)=f(2S,u)-f(S,u)$.
Write $A$ for the actual phase sum, $G$ for the gamma trace and $L$
for the logarithmic trace below. Set $D(f)=\Delta f(u)-\Delta f(0)J(z)$.

- `log_increment` separates the constant density term from $M(z)$.
- `signed_center` proves for $S>0$ that the observed sum
  $\Delta A(u)-(N(2S)-N(S))J(z)$ equals
  $SF(z)/(2\pi)+D(A-G)+D(G-L)$.
- `uniform_center` bounds the combined error by
  $4C(1+\log(2S+4))(1+2S|u|)+K/S$ for all $S\ge1$ and real $u$.

Positive zero labels in $(S,2S]$ retain analytic multiplicity.
No RH, nonempty interval, support hypothesis or pair count is assumed.

## Uniform logarithmic comparison for the actual trace

[OrdinateLogTrace](Analysis/OrdinateLogTrace.lean) uses
`RiemannResearch.Analysis.OrdinateLogTrace`. Write
$L(T,u)=\int_0^T e^{iut}\log(t/(2\pi))\,dt/(2\pi)$ and
$R(T,u)=G(T,u)-L(T,u)$ for the gamma trace $G$ below.

- `signed_correction` expresses $R$ as the integral of the signed
  difference of the densities, retaining the interval below one.
- `correction_increment` gives $|R(T,u)-R(S,u)|\le C/S-C/T$ for
  $1\le S\le T$. `uniform_correction` gives $|R(T,u)|\le B$ for $T\ge1$.
- `uniform_log_trace` bounds the deviation of the actual sum from
  $L(T,u)$ by $C'(1+\log(T+4))(1+T|u|)+B$ for $T\ge1$.

All constants are uniform in real $u$, including zero. Analytic multiplicities
are retained. No RH, simplicity or prime-pair lower bound is used.

## Uniform trace against the gamma density

[OrdinateGammaTrace](Analysis/OrdinateGammaTrace.lean) uses
`RiemannResearch.Analysis.OrdinateGammaTrace`. With positive ordinate
labels through $T$ and $D(t)=N(0,t)-\int_0^t\mu(s)ds$, `signed_error`
identifies the trace minus the gamma-density transform with
$D(T)e^{iuT}-iu\int_0^T D(t)e^{iut}dt$.
`uniform_trace` bounds its norm by $C(1+\log(T+4))(1+T|u|)$
for every $T≥0$ and real $u$. For a positive count,
`normalized_cosine` bounds the difference of real parts per label.
All three results retain multiplicities and require no RH. The
evaluation of the smooth integral and a positive signed lower bound
are separate obligations.

## Summable weights on the unmatched band

[GramDistanceMass](Analysis/GramDistanceMass.lean) uses
`RiemannResearch.Analysis.GramDistanceMass`. For $h=|q-p|$, `fiber_bound`
bounds each fiber by twice the cardinality of `FMZPrimeBlocks.shiftSet`.
After deleting $q=p$ and $q=p+2$, `summable_transfer` gives convergence
to zero of the signed sum times $\log X/X$ for any block-dependent
marks dominated by a fixed summable envelope in $h$.
By `inverse_square`, the sum of $1/|q-p-2|^2$ is $o(X/\log X)$.
No RH or uniform shifted-pair asymptotic is needed. The signed trace
approximation and the independent positive excess remain separate tasks.

## One-sided error at two heights

[OneSidedGram](Analysis/OneSidedGram.lean) uses
`RiemannResearch.Analysis.OneSidedGram` and the bands below.
`residual_split` gives $E_V+J_V=2R_V$ on unmatched cells, with signed
doubled trace $J_V$ and square sum $R_V$. Under RH for zeta,
`harmonic_gap` (unconditional) and `doubled_row` give a trace budget
$J_V^+$ using the reciprocal integer distances. For $T,U≥9$ with
positive analytic counts, `upper_error` gives uniform positive constants
in the bound
$
 S_U/N_U-S_T/N_T-2(N_U-N_T)H
 ≤ (2R_U^++J_U^+)/N_U+J_T^+/N_T .
$
Here $R_U^+$ is `squareBudget` and $J_V^+$ is `traceBudget`.
The omitted term is $-2R_T/N_T≤0$. If $N_U>N_T$ and the variation
exceeds this budget plus $2(N_U-N_T)k$, `above_level` gives $H>k$.
An independent lower bound on the variation remains open.

## Signed variation at two heights

[TwoHeightGram](Analysis/TwoHeightGram.lean) uses
`RiemannResearch.Analysis.TwoHeightGram`. For natural $X$ take primes
$p$ in $(X,2X]$ and $q$ in $(X+2,2X+2]$, excluding $q=p$ and keeping
$|\log(p+2)-\log q|≤1/8$. Write $S_V$ for the sum of
`ShiftedGramCancellation.off` over those cells, $N_V=N(0,V)$ counting
analytic copies and $H$ for the number of twin starts in the lower block.

- `balance` isolates the exact match contribution at one height.
  With $D=S_U/N_U-S_T/N_T$ and $d=N_U-N_T$, `variation_exact` cancels
  the entire cell count and gives $D-2dH=E_U/N_U-E_T/N_T$ for the signed
  unmatched remainders, provided both prefixes are nonempty.
- `variation_bound` assumes RH, $T,U≥9$ and $N_T,N_U>0$. It bounds
  $|D-2dH|$ by the sum $B$ of the two normalized budgets with uniform
  constants. Each row uses its unmatched count and the harmonic doubled-trace
  estimate from `row_cancellation`. `threshold_iff` shows that if the actual error is strictly
  below $d$, then $D>d$ is equivalent to a pair in the block.
- `above_level` uses RH and $0<N_T<N_U$ at heights at least nine.
  For any real $k$, $D>2dk+B$ implies $H>k$. This allows budgets
  exceeding the contribution of one pair.

An independent arithmetic lower bound for the signed variation on
unbounded blocks remains open.

## Signed cancellation over distinct zero labels

[ShiftedGramCancellation](Analysis/ShiftedGramCancellation.lean) uses
`RiemannResearch.Analysis.ShiftedGramCancellation`. Write $A(u)$ for the real
trace at height $T$, $N=N(0,T)$ and $L=\log(T+3)$.

- `signed_split` proves $O(u)+N+A(2u)=2A(u)^2$ for every real $u,T$.
  Here `off` sums the difference and sum cosines over ordered distinct
  labels, retaining different copies of the same zero.
- `harmonic_row` is unconditional. On $S=Q\setminus\{a\}$, $m=|S|$,
  with positive integer sites at most $Y$ and $b\equiv a\bmod w$,
  $w\ge1$, it gives $\sum_S 1/(2u_b)\le (Y/w)H_m$, where
  $u_b=|\log a-\log b|$. Here $H_0=0$.
- `doubled_trace` assumes RH, $T\ge9$ and $u_b\le1/8$.
  It bounds $\sum_S|A(2u_b)|$ by
  $B_w(m)=m(DL^2+2)+(DLY/w)H_m$ for a uniform $D>0$.
- `row_cancellation_spaced` bounds $\sum_S|O(u_b)+N|$ by
  $2[2m(CL^2+2)^2+8(CLY/w)^2]+B_w(m)$ under the same hypotheses.
  `row_cancellation` is the integer version $w=1$. Both cardinality
  terms now count only unmatched columns.

## Shift two at linear Mellin height

[ShiftedGramContour](Analysis/ShiftedGramContour.lean) uses
`RiemannResearch.Analysis.ShiftedGramContour`. Take prime starts
$X<p\le2X$, prime partners $X+1<b\le2X+2$, and $a=p+2$.
`cols` applies the closed $1/8$ band and $b\equiv a\bmod w$.
Neither filter deletes a match. Write $C_X$ for the number of starts
with $p+2$ prime. The endpoint $2X+2$ is retained even at the last start.

- `total_split` gives $\sum_{p,b}f(u_b)=C_X f(0)+\sum_{p,b\ne a} f(u_b)$.
  For $f=O+N$ the unit is $2N^2-N$. Under RH, `raw_error` and `linear_error`
  bound the remainder by the sum of the spaced row costs, the latter
  using the exact `dyadicRead` at $T=K(X+1)$.
- `capped_split` uses $f(u)=O(u)+N-2\min(A(u)^2,N^2/4)$.
  With RH, a resolving contour, nonempty positive-height count and a
  positive lower cutoff below the first zero, the exact sum is
  $(3N^2/2-N)C_X-\sum_{p,b\ne a} A(2u_b)$. The contour bound includes
  equality at $|A(u_b)|=N/2$.
- `linear_capped_error` bounds the latter remainder by $\sum_p B_w(m_p)$.
  `half_unit` and `linear_half_iff` give the strict half-unit test. For
  $w=1$ and every sufficiently large $X$ at the stated height, RH implies
  $C_X>0$ iff the capped total exceeds $(3N^2/2-N)/2$.
- `prime_cols` and `prime_total` show that for $X\ge2$ the filters
  $w=1$ and $w=2$ agree on all ordinary-prime rows.
- `linear_uniform` assumes RH. One $K$ works for all accuracies and
  all moduli. The sum of the full odd-row doubled-trace bounds is
  eventually smaller than any fixed positive fraction of the matched
  mass. It bounds the absolute capped error simultaneously for all
  moduli. The sharper aggregate sieve rate in the linked note is a
  paper deduction.

**Open.** Obtain this signed lower estimate for arbitrarily large $X$
independently of pair counts. The theorem recovers the integer, including
zero. No simplicity or pair-correlation hypothesis enters.
See [the spacing and contour estimates](SHIFTED_GRAM_HARMONIC.md)
for the additional paper bounds.

## Short log ratios at a shifted site

[ShiftedGramLeakage](Analysis/ShiftedGramLeakage.lean) uses
`RiemannResearch.Analysis.ShiftedGramLeakage`. For $a=p+2$ and column $b$,
put $u=|\log a-\log b|$. The energy is the square of the real part of
the actual ordinate sum at $u$ for $u≤1/4$ and zero otherwise.

- `energy_self` and `row_split` separate the exact diagonal
  $N(0,T)^2 1_{a\in Q}$ from nonnegative leakage. All copies are retained.
- `short_trace` uses RH to give $C(L^2+L/u)+2$ for the absolute real
  trace at $0<u≤1/4$, $T≥9$, $L=\log(T+3)$.
- `gap_sum` bounds the sum of inverse squared nonzero integer gaps by four.
  `gap_moments` gives $2H_m/w$ and $4/w^2$ for the two reciprocal gap
  moments in a residue class. `row_leakage_spaced` uses the latter.
  Thus `row_leakage` bounds the unmatched energy by
  $2|Q|(CL^2+2)^2+8(CLY)^2$ under RH whenever $a$ and all columns in
  the finite natural set $Q$ belong to $[1,Y]$.

This bounds the cost in the shifted row test. A lower estimate for the
total energy exceeding the cost remains open.

## Tuple counts after changing zero weights

[StableOrdinateTuples](Analysis/StableOrdinateTuples.lean) uses
`RiemannResearch.Analysis.StableOrdinateTuples`.

- `row_expansion` puts weight $1-w_i$ on each occurrence, retaining
  analytic multiplicities and the height denominator $T$.
  `full_eq_spectral` identifies the original trace with
  `PrimeWordSampling.spectralScore` for $n>1$.
- `change_bound` bounds the absolute change on $1<Z≤n≤Y$ by
  $2π\sqrt Y\sum_i|w_i|/(T\log Z)$ for $T>0$.
- `stable_counts` uses RH for zeta. For some fixed $K>0$, suppose
  $1<T≤Y^2$, $16KY\log Y≤T$, $1<Z$ and
  $32π\sqrt Y\sum_i|w_i|≤T\log Z$. For finite starts and offsets with
  every tested endpoint in $[Z,Y]$, the sum of products of the adjusted
  plateau readings equals the exact prime tuple count.
  `deletion_counts` specializes to deleting any set of labels satisfying
  the same bound with its cardinality in place of the weight norm.

The count may vanish. This gives no independent prime-pair lower bound.

## Exact half-mass comparison

[MarkedHalfMass](Analysis/MarkedHalfMass.lean) uses
`RiemannResearch.Analysis.MarkedHalfMass`. Write $N=N(0,T)$,
$A(u)=\Re\,\mathrm{ordinateSum}(T,u)$, $c_n=\mathrm{coeff}(n)/T$,
$F_n=c_n A(\log n)$ and $S=\sum_{n\in\mathrm{sites}(X)} F_n F_{n+2}$.

- `trace_copies` and `row_split` remove exactly one occurrence from $F$.
  `contact_exact` computes the sum of the removed row products as
  $C_n=c_n c_{n+2}(A(\log(n+2)-\log n)+A(\log(n+2)+\log n))/2$.
- `site_total` and `score_total` sum the raw scores over all deleted roots,
  giving $(N-2)S+\sum_{n\in\mathrm{sites}(X)} C_n$.
- `mass_half_iff` proves that for $N>0$ and the variation budget below
  at most $1/2$, the mean clipped weight exceeds $1/2$ exactly when
  this raw total exceeds $N/2$. No hypothesis on zero location is needed.

A lower bound for the displayed signed total remains open on growing blocks.

## Sensitivity to deleting one zero label

[MarkedRootVariation](Analysis/MarkedRootVariation.lean) uses
`RiemannResearch.Analysis.MarkedRootVariation` and the prefix probes of
`UnifiedPrimeOrdinate`. For $N=N(0,T)>0$ count every zero occurrence.
Write $a_n=|\mathrm{coeff}(n)/T|$ and
$D=4(N-1)\sum_{n\in\mathrm{sites}(X)}a_n a_{n+2}$.

- `erased_row`, `row_bound`, `row_difference` and `row_variation` remove
  one label, retaining ties. The common sum cancels between two deletions.
- `signed_difference` expands the difference of the two gap-two scores
  before clipping. `score_variation`, `weight_variation` and `root_centered`
  bound the change and the deviation from the mean clipped weight by $D$.
- `covariance_identity` and `covariance_bound` give
  $|W-mB|\le D B$ for the marked sum, mean weight and unmarked bulk sum,
  each normalized by $N$. The test is any nonnegative continuous compactly
  supported probe on the unfolded differences of distinct labels.

This finite estimate requires no zero-location hypothesis. It leaves both
the arithmetic size of $m$ and the bulk correlation law open.

## Signed sine taper with a positive circle multiplier

[DyadicTaperProduct](Analysis/DyadicTaperProduct.lean) uses
`RiemannResearch.Analysis.DyadicTaperProduct`.
See the [derivation and dyadic parameter choices](DYADIC_TAPER_PRODUCT.md).

- `tent_mode`, `shifted_mode`, `ampV_nonneg`, `expansion`, `ampV_sum`,
  `V_nonneg`, `normalizer` and `V_pos` give the actual Haar expansion and
  $b^2≤NV(0)$ for $0<b≤1/2$, $M>0$, $N=d(M-1)+1$.
- `near` and `far` give the half-height comparison and the bound
  $N64^{-d}$ beyond $2b$ when $Mb≥4$, without $3N≤4^d$.
- `bandwidth`, `pay_sum`, `grouped_budget` and `mix_product` give degree
  at most $n+d(M-1)$, exact unit absolute mass before and after grouping
  by frequency, and the two-time product identity.
- `sine_choice`, `half_wave`, `half_cos`, `central` and `central_response`
  yield $1/8$ on the central half for the ceiling choice.
  `exterior` supplies the alias-safe sign, and `absolute_far` bounds
  the absolute response beyond $2b$.
- **Conditional research reduction.** `quadratic_gap` converts uniform
  bounds on two means and the raw phase to a centered gap. `detects`
  applies `window_transfer` with unit weights. **Open in Lean** are the
  actual block estimates for the stated schedule and cofinal strict
  readings. The former have a paper deduction under RH in §5 of the
  linked note. **Open on paper** is independent cofinal positivity.

## Localization on the Haar circle

[DyadicCircleLocalization](Analysis/DyadicCircleLocalization.lean) uses
`RiemannResearch.Analysis.DyadicCircleLocalization`.

- `reflected_distance` and `reflected_tent` compare the two translates
  by $z$ and $-z$ in cycles. For $b>0$ and continuous even $K≥0$,
  `reflected_response` proves $(1-‖x‖/b)V(0)≤V(x)$ with
  $V(x)=\int K(z)(b-‖x-z‖)_+\,dz$ under probability Haar measure.
- `kernel_even` and `circle_bounds` specialize to the kernel below.
  With $M,d$ positive integers, $N=d(M-1)+1$, $b>0$, $Mb≥4$ and
  $3N4^{-d}≤1$, the center is positive. The ratio $V(x)/V(0)$
  is at least $1/2$ on $‖x‖≤b/2$ and at most $N8^{-2d}$ on $‖x‖≥2b$.
  Haar averaging here concerns the multiplier. No arithmetic lower bound
  or distribution of the marked ordinates is assumed or proved.

## Circle mass and finite cosine support

[DyadicCircleMass](Analysis/DyadicCircleMass.lean) uses
`RiemannResearch.Analysis.DyadicCircleMass`. On the period-one circle with
probability Haar measure, take $χ(t)=e^{2πit}$, $M>0$, $d≥0$ integers
and $N=d(M-1)+1$. For the powered kernel $K$ in DyadicTentMultiplier,

- `weight_nonneg`, `phase_pow`, `synthesis`, `weight_sum` and `kernel_eq`
  give $K$ as a squared polynomial modulus with nonnegative weights
  $a_i$ on $0≤i<N$ summing to one.
- `mode`, `mode_nonneg` and `mode_vanish` compute the cosine integral at
  each natural $h$ as $\sum_{i+h<N}a_i a_{i+h}$. It vanishes for $h≥N$.
- `mass`, `mass_surplus` and `mass_lower` give $\int K=\sum_i a_i^2$ and
  $2(N\int K-1)=\sum_{i,j<N}(a_i-a_j)^2$. This supplies the mass input
  to `DyadicTentMultiplier.normalized_bounds` for this phase and measure.
  The first-character chord bound is supplied in the specialization above.

## Localization by a triangular convolution

[DyadicTentMultiplier](Analysis/DyadicTentMultiplier.lean) uses
`RiemannResearch.Analysis.DyadicTentMultiplier`.

- `kernel_bound` bounds the normalized geometric sum to power $2d$
  by $C^{-2d}$ at $2M\,\mathrm{dist}(o,z)\ge C>0$, using $M>0$,
  a unit character value and $4\,\mathrm{dist}(o,z)\le |χ(z)-1|$.
- `integrable_tent`, `inner_mass` and `outer_mass` handle the integral of
  a continuous kernel against $(b-\mathrm{dist}(x,z))_+$ on a compact
  metric probability space. The inner estimate uses the tail at $b/4$.
  The exterior estimate splits at distance $b/2$ from $x$.
- `normalized_bounds` gives $V(o)>0$, $V(x)/V(o)\ge1/6$ within $b/2$,
  and $V(x)/V(o)\le N8^{-2d}$ at distance at least $2b$. It assumes
  the continuous unit phase and chord inequality everywhere, positive
  $M,d,b,N$, $Mb\ge4$, $1\le N\int K$, and $3N4^{-d}\le1$.
  The circle mass estimate above supplies the indicated input for the
  first character. This comparison needs no zero-statistics assumption.

## Fourier synthesis of the signed sine taper

[DyadicSineTaper](Analysis/DyadicSineTaper.lean) uses
`RiemannResearch.Analysis.DyadicSineTaper`.

- `flux_step`, `edge_transform`, `raw_transform` and `raw_mass`
  telescope the discrete Wronskian and retain both endpoint terms.
  The pair frequencies are $k-i-1$ for $0≤k≤n+1$ and $0≤i<n$.
- `amp_pos`, `mass_pos`, `raw_nonneg` and `unit_budget` give
  nonnegative raw weights and unit absolute coefficient sum for
  $n>0$, $(n+1)θ=π$, $0<θ≤h≤π$ and $\cos h<1$.
- `synthesis` and `dyadic_synthesis` evaluate the two-time response
  at every common base height, with physical lags $2π(k-i-1)/\log X$.
  This gives the squared norm representation for `exterior_response`.
  The identity requires only $(n+1)θ=π$ with Lean's total division.
  Positive excess and actual phase separation are independent obligations.

## Exterior sign of the logarithmic cosine window

[DyadicCosineWindow](Analysis/DyadicCosineWindow.lean) uses
`RiemannResearch.Analysis.DyadicCosineWindow`.

- `cosine_factor`, `cosine_positive_iff` and `normalizer_pos` give the
  exact signed product, the positivity arc between adjacent periodic
  copies, and the positive denominator for an arc of length in $(0,1)$.
- `coord_order`, `coord_shift` and `dyadic_sign` prove that for integer
  $X≥3$ and $4≤a≤(X+2)X$ the normalized cosine window is positive
  exactly on $X+2<a≤2X+2$. The open logarithmic arc ends at $2X+3$.
- `exterior_response` supplies the exterior sign in `window_transfer`
  given a response equal on the intersection to the window times a
  squared norm, and the above band. Fourier synthesis with unit absolute
  coefficient sum and an independent positive reading remain separate.

## Signed dyadic transfer

[DyadicPhaseWindow](Analysis/DyadicPhaseWindow.lean) uses
`RiemannResearch.Analysis.DyadicPhaseWindow`.

- `mix_sub`, `mix_bound`, `matched_mix` and `response_le_one` give the signed
  linear comparison. Unit absolute coefficient sum preserves the uniform
  error bound regardless of the number of time pairs.
- `shifted_card` counts starts in $(X,2X]$ by filtering the transported
  intersection $(P+2)∩Q$ at $X+2<a≤2X+2$.
- **Conditional research reduction.** `window_transfer` uses the nonempty
  common label block, positive variances, kernel bounds and off-diagonal
  defect inequality of `twoTime_error`. Matched products must be real
  and nonnegative, at most $M$ inside. The response must be nonpositive
  on exterior matches. The real reading equals the signed matched sum
  plus the real unmatched remainder. It is bounded above by $M$ times
  the inside count plus the unmatched error from `twoTime_error`.
  The finite statement needs no RH or simplicity. Establishing separation
  for the actual marks, checking a concrete taper and independently
  beating the error on unbounded blocks remain separate obligations.

## Centered phases on a common dyadic block

[DyadicPhaseCoherence](Analysis/DyadicPhaseCoherence.lean) uses
`RiemannResearch.Analysis.DyadicPhaseCoherence`. Both families use the
same multiplicity-counted labels in $(T,2T]$.

- `raw_ratio`, `raw_self`, `centered_defect`, `coherence_self` give reference
  cancellation, the raw diagonal, the exact signed centering correction
  and the centered diagonal. Diagonals use nonempty labels and the
  centered diagonal also requires positive variance.
- **Conditional research reduction.** `coherence_cap`, `gap_of_raw`,
  `lag_two_error`, `modulated_error` bound the signed error from lag-two
  overlap by $|P||Q|(1-δ)^k$ even at a sampled height. Use nonempty
  labels, positive variances, a unit diagonal kernel bounded by one
  in absolute value, $δ≤1$ and the off-diagonal defect inequality.
  The raw sufficient condition may be applied at a pair-dependent
  scale before taking a common lower bound.
- **Conditional research reduction.** `twoTime_factor`, `twoTime_diagonal`
  and `twoTime_error` retain the complex phases at distinct times.
  For arbitrary complex coefficients on finite A and B, subtract the
  matched mass from the product of the two absolute coefficient sums
  before multiplying by $(1-δ)^k$. The signed remainder is exact. Use
  positive variances and nonempty labels, a unit diagonal on the
  intersection and the kernel bound and defect estimate off diagonal.
  Transport A by adding two before forming the intersection for twins.
- **Open in Lean.** Supply quantitative variance and defect bounds for
  actual phases. **Open.** Independently lower bound the signed reading
  beyond its error infinitely often. This comparison does not establish
  recurrence, a law for the bulk process or an Airy scaling limit.

## Pareto arrivals and equation (3)

[ParetoTwinArrival](Analysis/ParetoTwinArrival.lean) uses
`RiemannResearch.Analysis.ParetoTwin`. The [proof note](Analysis/ParetoTwinArrival.md)
identifies the transformed rows with the support of the Pareto projection.

- `silent_iff`, `full_of_columns`, `first_le_arrival` and `arrival_dichotomy`
  bound the four-row arrival from its first nonzero contrast. Any extra
  delay satisfies $T_n^3\le8192 n$.
- `shell_identity` retains the delay exactly. `silent_lower` transfers a
  count of blocks with vanishing contrasts to an energy lower bound.
- `no_twins_cap` gives $KD S(X)\le20$ under its explicit block size,
  fiber and no-twin hypotheses. `fiber_bound` supplies $D=1$.
- `equation_three_iff` proves the unconditional equivalence between
  positive cofinal dyadic energy and unbounded twin starts.
- **Open** — prove `PositiveEnergy` independently, even assuming RH.
  The paper's sieve inputs, the moving projection estimate and the
  two-column moment comparison are outside this Lean verification.

## A second screen on the lower partner

[TwinDoubleScreen](Analysis/TwinDoubleScreen.lean) uses
`RiemannResearch.Analysis.OneOrdinate.RoughVaughan`.

- `divisor_split` and `divisor_balance` split the Möbius inversion for
  the lower von Mangoldt weight at any divisor cutoff Q.
- `lower_screen_exact` retains precisely the discarded prime-power
  contribution. `discarded_exact` gives the change in the signed large
  divisors as that contribution minus the change in the short sum.
- `double_balance` applies the second screen only to the nonprime
  upper partners with at most three factors counted with multiplicity.
- `mass_of_double_screen` gives at least 0.009 M of genuine pair mass
  when total mass is at least 3.1055 M, the retained short and long
  sums are at most 2.2935 M and 0.5 M respectively, the high-factor
  mass is at most 0.3028 M and combined power errors are at most
  0.0002 M. All five inequalities are inputs. The distribution estimates
  and the required signed bound on unbounded windows remain outside Lean.

## Signed tail on partners with at most three factors

[TwinVaughanFactorSplit](Analysis/TwinVaughanFactorSplit.lean) uses
`RiemannResearch.Analysis.OneOrdinate.RoughVaughan`.

* `factor_split` partitions `screenMass` into `primeMass` and the composite
  classes `fewFactors` and `manyFactors`, counting factors with multiplicity.
  `factor_balance` expands only the former into `screenShort` and `allTail`
  for B < n−2 on that class. `square_cap` charges the latter to `squareCost`
  plus the positive excess `squareLoss`, keeping all prime powers.
* `mass_of_factor_split` gives `primeMass - powerError` at least M/50.
  `pair_of_factor_split` extracts a pair for M > 0. Require screenMass ≥
  2.770 M, screenShort on fewFactors ≤ 2.311 M, squareCost on manyFactors
  ≤ 0.338 M, squareLoss there plus powerError ≤ 0.001 M, and allTail on
  fewFactors ≤ M/10, with the cutoff condition above.

The finite statements use no RH. For a sixth-root screen the last signed
sum concerns products of two or three primes. The analytic bounds are
separate inputs. The signed estimate on unbounded blocks remains open.

## Cofactor selection in the signed Vaughan sum

[TwinVaughanCofactorGain](Analysis/TwinVaughanCofactorGain.lean) uses
`RiemannResearch.Analysis.OneOrdinate.RoughVaughan`.

* `cofactor_selection` restricts the signed divisor sum to any set of quotients.
* `cofactor_prime_leg_error` bounds the error from retaining only prime divisor legs by the unsigned mass of the omitted proper powers, uniformly in that quotient set. The signed prime-leg estimate remains open.
* `sum_cofactorRow` partitions `compositeTail` by all divisor quotients.
  `mass_le_pairs` bounds `reciprocalMass` by a finite factor-pair sum.
  `selected_cap` charges the selected signed rows to reciprocal mass and
  `excessCharge`, retaining prime powers.
* `mass_of_cofactor_cut` gives a lower bound of 29 M / 10000 for
  `primeMass - powerError`. `pair_of_cofactor_cut` extracts a shift-two pair.
  Both require a full quotient envelope, a selection within it, B < n−2,
  M > 0, E ≤ M / 10000, primeShort ≥ M−E, allTail ≥ −E, powerError ≤ E,
  selected mass ≤ 221/1000, selected excess at rate 3001 M / 1000 ≤ E,
  and signed complement ≤ M/3 + E.

These finite implications use no RH. Establishing the bounds jointly on
unbounded windows, especially the signed complement, remains open.

## Signed Vaughan sums by small-prime part

[TwinVaughanFibers](Analysis/TwinVaughanFibers.lean) uses
`RiemannResearch.Analysis.OneOrdinate.RoughVaughan`. Take n as the upper
partner. The shifted argument is n−2.

* `shortPart_on_rough` and `tail_on_rough` evaluate the signed split at equal
  cutoffs on a lower partner with no nonunit divisor through the cutoff.
  The short weight is its logarithm and the tail is its Mangoldt weight minus that logarithm.
* `coeff_eq`, `coeff_zero`, `split_exact`, `split_at`, `shifted_exact` and
  `tail_difference` give the convolution split and the change of cutoff.
* `large_balance` and `screen_difference` keep all signs and prime powers.
  `fiber_test` partitions by an arbitrary key. `nonunit_variation` bounds
  the sum of absolute nonunit fiber totals given a uniform signed test.
* Conditional research reduction • `pair_of_saving`, `pair_of_unit_fiber`.
  On a finite block with n−2 > B, the latter requires primeShort ≥ M−E,
  allTail ≥ −E, powerError ≤ E, nonunit variation ≤ E and the unit
  compositeTail strictly below M−4E. The key range must contain 1 and all
  observed keys. For the smooth-part key the last strict cap is the central
  open estimate. Open in Lean • all analytic bounds on unbounded blocks,
  including the signed test input. These finite results do not prove twins.

## Positive excess near the square root

[TwinSurvivorSieve](Analysis/TwinSurvivorSieve.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` uses the actual multiplier q
in `pairHits`, `pairGram` and `pairSurvivors`, so square applications pass q².

* `screenedMultipleRows_bound` sieves a and qa−2 for any q ≥ 2 with no
  prime divisor through R, counting `screenedMultipleRows`.
* `terminal_cost_exact` partitions positive excess by the least divisor.
* `terminal_cost_bound` assumes p > R, p+2 ≤ M ≤ (t·2^D)², 2 ≤ R ≤ t,
  y ≤ 1 and y ≤ 0 on partners having a prime factor through t.
  It bounds cost by (log 4/log t) times
  (64 DM/log² R + 2048 R²(R+1)²(t·2^D−t)/log⁴ R).
  Open • signed credit above this bound on unbounded windows.

## Quadratic minorant without a parity weight

[TwinQuadraticMinorant](Analysis/TwinQuadraticMinorant.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`. For z ≥ 2 and
z < n = p+2 ≤ z⁴, put d = rootHits p, the number of distinct prime divisors
of n at most √n. After excluding prime factors ≤ z, use the weight
y(p)(1−d)(3−d)/3. No Liouville or Möbius sign is required.

* `quadraticMinorant_row` gives the exact deficit y(p)/3 on screened
  rows with d = 2 and zero elsewhere. `rootHits_two_square` gives a
  repeated prime and a factor list of length three on these rows.
  `quadraticMinorant_credit_exact` sums this identity over the full
  dyadic prime block without dropping endpoints or signed rows.
* For 0 ≤ y ≤ 1, `quadraticMinorant_cost` gives zero positive excess.
  For n ≤ M and 2 ≤ R ≤ z, `quadraticMinorant_loss` bounds three times
  the deficit by 2 M log 4 (squareSieveLoss R z)/(z log z).
  `quadraticMinorant_credit_lower` therefore bounds the signed credit
  below by minus one third of this explicit square-repetition loss.

Strict positivity of the signed credit remains open.

## Rough Liouville test at 9/35

**Conditional research reduction.** [TwinRoughLiouville](Analysis/TwinRoughLiouville.lean)
and [TwinRoughArc](Analysis/TwinRoughArc.lean) use
`RiemannResearch.Analysis.TwinRoughLiouville`.

* `balance` counts the signed rough rows exactly with multiplicity. Given
  the two eventual sieve bounds in `SieveBounds`, `frequent_gain` gives
  at least 0.0002048 times the scale in surviving twins at a cofinal
  crossing of 0.155. `unbounded_of_liminf` transfers the strict criterion.
* `spectrum_integral` recovers the signed sum. `split_bias`,
  `bias_lt_of_arcs` and `unbounded_of_arcs` transfer one-sided integral
  bounds. `liminf_farey` and `unbounded_of_farey` use the explicit sampled
  sum `remainder` under `Dissection`. The [paper argument](Analysis/TwinRoughArc.md) restricts the
  remaining sum to large conductors of two characters and their quotient.
* **Open.** Bound that signed remainder as in (A). The GRH estimates and
  sieve bounds are paper inputs. `Dissection` and `SieveBounds` remain
  open in Lean. No theorem here establishes the requested
  liminf or infinitude of twins from the zero hypotheses.

## The cubic threshold is the parity wall

[TwinMobiusScreen](Analysis/TwinMobiusScreen.lean) now records the exact
endpoint at which the rough Möbius screen stops being an independent
almost-prime statistic.

* `rough_cost_zero_of_cube` assumes only p+2 ≤ z³ on every prime row and
  y ≤ 1. Its positive excess is exactly zero: a composite with μ(p+2) = −1
  must have a detected prime factor through z.
* `rough_credit_eq_weighted_twins` additionally assumes z < p+2 and gives
  the exact full-block identity

      credit x (rough z y) =
        ∑ p ∈ primeRows x, y(p) primeBit(p+2).

  The weights may have either sign. Proper powers and the right endpoint are
  retained. Thus taking the screen to the square-root scale does not bypass
  parity: a positive rough credit is already the desired weighted twin lower
  bound. A useful one-sided estimate must remain below the cubic threshold or
  obtain its positive credit independently.

## Centered tent on first powers at shift two

[TwinCenteredTent](Analysis/TwinCenteredTent.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`.
For n = p + 2 on the prime rows take 2 ≤ R ≤ z ≤ u ≤ v,
v = z 2^D, log v + log z = 2 log u, v < n ≤ M ≤ min(z^5,z²u),
0 < L ≤ log(n/z³), and 0 ≤ y ≤ 1.

* `centeredTent` charges the difference factorCharge v − 2 factorCharge u,
  normalized by log(n/z³), on odd Liouville survivors.
* `centeredTent_copies` identifies the missing multiplicities with the tent
  min(log(q/z),log(v/q)). The exact `centeredTent_row` includes cubes.
* `centeredTent_cost` bounds L times the positive excess by
  4 log 2 log 4 M (squareSieveLoss R z + 1/z)/(z log z).
  Taking M = 4z³, u = 4z, v = 16z, L = log 2 and R near z^(1/4)
  gives O(M^(2/3)/log³ M) on the corresponding large dyadic windows.
  The outer roughness and parity weights remain. Signed positivity is open.

## Odd square divisors and the full credit correction

[TwinLiouvilleOddSquare](Analysis/TwinLiouvilleOddSquare.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`.
For n = p + 2 ≤ M on the prime rows, 0 ≤ y ≤ 1, L > 0, let
V₁ = oddSurvivor z (logReading u L y) and V = liouvilleVote z u L y.
Write A(R,s) = squareSieveLoss R s for 2 ≤ R ≤ s.

* `oddSquareRows_size` and `oddSquareRows_cap` give q²s < n and
  at most M A(R,s)/q² odd screened rows for each prime q > s.
* `oddSurvivor_cost_odd_support` retains each row once.
  When u > 0, L ≤ 3 log u − log n throughout and either w ≤ z
  or L ≤ log u − log w, `oddSurvivor_cost_all_scales` bounds
  cost(V₁) by 2 M log 4 A(R,w)/(w log w) with 2 ≤ R ≤ w.
  `oddSurvivor_cost_below_cube` gives zero if every n < (w+1)³.
* For 2 ≤ R ≤ z ≤ u, `oddSquareRows_copies` uses
  `extraCopies_tail_bound` in [TwinLiouvillePowers](Analysis/TwinLiouvillePowers.lean)
  for the cubes and all higher powers. `oddSurvivor_loss_all_scales` bounds
  credit(V₁) − credit(V) between zero and
  2 M log 4 (A(R,z) + 1/z) log(u/z)/(z L log z), without a charge floor.
* If L ≤ log(u/w), `oddSurvivor_cost_tent` gives a factor of
  2 log 2 / L relative to the unweighted cost bound by extending the
  majorant endpoint to at least u² while keeping the reading fixed.

Taking R near the fourth root of s saves two logarithms for large s
without the previous lower bound on M. Signed positivity remains open.

## Two-form bound for repeated factors at shift two

[TwinLiouvilleScreen](Analysis/TwinLiouvilleScreen.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`.
Let V₁ = oddSurvivor z (logReading u L y), with u > 0, L > 0,
0 ≤ y(p) ≤ 1, n = p + 2 ≤ M and L ≤ 3 log u − log n on all prime rows.
An effective cutoff w can satisfy either w ≤ z or L ≤ log u − log w.
`oddSurvivor_cost_support` restricts the excess sum to survivors of w
having a square divisor q² for some prime w < q ≤ u.

`screenedSquareRows_bound` sieves a and q²a−2 simultaneously, allowing
composite a. `screenedSquareRows_band`, `repeatSupport_split` and
`oddSurvivor_cost_sieved` give a free-radius estimate with a separate
large-root tail. For w ≥ 2, log w ≥ 1 and 16384 w⁶ ≤ M,
`oddSurvivor_cost_log_cube` gives

    cost x V₁ ≤ 131 M log(4) / (w log³ w).

The bound concerns positive excess. An independent lower bound for
the signed first-power credit above this threshold remains open.

## Dropping higher powers from the Liouville charge

[TwinLiouvillePowers](Analysis/TwinLiouvillePowers.lean) uses the same
namespace as TwinLiouvilleVote. Write C for the full credit and C₁ for
the credit of `oddSurvivor z (logReading u L y)`. The parity test still
counts all factors. Only the inner charge uses distinct primes.

`occurrenceCharge_survivor` and `oddSurvivor_correction` retain the
exact contribution of every occurrence after the first.
`oddSurvivor_expansion` uses first powers for the inner progressions.
For n = p + 2 ≤ M, `extraCopies_bound` bounds the total number of
occurrences beyond the first at a prime q by M/(q(q−1)).
For 2 ≤ z ≤ u, L > 0 and 0 ≤ y ≤ 1, `oddSurvivor_loss` gives

    C₁ − C ≤ 4 M log(4) (log u − log z) / (z log z L).

If L ≤ 3 log u − log n on each row, `oddSurvivor_cost` also bounds
the positive excess of the distinct-prime vote by C₁ − C. A lower bound
for C₁ exceeding the displayed error on unbounded windows remains open.

## Liouville sign and repeated prime factors

[TwinLiouvilleVote](Analysis/TwinLiouvilleVote.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`. For n = p+2 let
H count log⁺(u/q) once per prime factor occurrence. On rows surviving z
with odd Ω(n), `liouvilleVote` is y(p)(1−H/L). It is zero elsewhere.
`occurrenceCharge_exact` retains the truncation remainder.
For u ≥ 1, L > 0, weights in [0,1] and L ≤ 3 log u − log n on every row,
`liouvilleVote_cost_zero` proves zero positive excess for arbitrary z.

Take z ≥ 2, 0 < M ≤ min(z⁵,z²u), max(z,u) < n ≤ M and L = 3 log u − log M > 0.
`occurrenceCharge_triple` and `liouvilleVote_balance` give the exact
weighted twin count minus credit as the sum of y(p) log(M/n)/L over
surviving odd composite partners, including repeated triples. For 2 ≤ R ≤ z,
R < p, weights in [0,1] and 0 ≤ log(M/n) ≤ D with D ≥ 0,
`liouvilleVote_transfer` bounds this nonnegative gap by

    (64 M / log²R + 2048 R²(R+1)² / log⁴R) D / L.

There is no additional square term. Open — an independent strictly positive
lower bound for the signed credit on arbitrarily large windows.

## Discrete endpoints, outer progressions and parity

In `RiemannResearch.Analysis.OneOrdinate.MobiusScreen` the following
modules extend the [square-mask note](Analysis/TwinSquareMask.md).

- [TwinSquareMaskThreshold](Analysis/TwinSquareMaskThreshold.lean).
  For u positive, 0 < L ≤ log u − log t and 0 ≤ y ≤ 1, it suffices
  that every prime above t have cube larger than the partner.
  `logVote_excess_zero_of_prime_cubes` only requires zero weight on
  prime squares above that threshold. `squareMask_cost_zero_of_prime_cubes`
  allows the largest prime whose cube is at most M. On a surviving prime
  cube with positive base weight, `squareMask_cube_excess_iff` detects
  leakage exactly when L > log u − log q. There is no prime-row
  existence assertion for q³−2. `modEightMask_cost_zero` (t ≥ 2) and
  `residueMask_cost_zero` prove two congruence alternatives.
  `modEightMask_loses_twin` checks the loss of (71,73).
- [TwinSquareMaskOuter](Analysis/TwinSquareMaskOuter.lean).
  `hits_mobius_indicator` and `outerProgressions_exact` remove the
  entire outer sieve. `squareMaskedSigned_outer_expansion` uses three
  ordinary progression transforms of y, y times the square indicator
  and y times μ(p+2), with signs +, −, − and moduli d and dq for
  d dividing the z-primorial and z < q ≤ u prime.
- [TwinSquareMaskParity](Analysis/TwinSquareMaskParity.lean).
  In the cubic range below with p+2 > max(z,u),
  `squareMaskedSigned_parity_balance` gives A□ + 4G + 2R = 6T.
  Here G counts surviving negative signs including twins, T counts
  twins and `parityRemainder_nonneg` gives R ≥ 0. All are weighted by y.
  `negative_composite_charge_ratio` gives H/L ≥ 3 at negative-sign
  composites. `squareMaskedSigned_neg_of_rough` and
  `squareMaskedSigned_eventually_neg` prove the finite and limiting
  implications from dominance of the negative-sign mass.

**External estimates.** Section 11 derives eventual negativity for unit
weights when log z ≤ (log x)^α, 0 < α < 1/2, using Hughes, Corollary 10
and classical sieve inputs. These analytic estimates and section 12's
near-cube-root bounds are paper arguments. Independent strict positivity
at a suitable larger cutoff or with other weights remains open.

## Two-sided logarithmic credit transfer

[TwinSurvivorSieve](Analysis/TwinSurvivorSieve.lean) and
[TwinLogTransfer](Analysis/TwinLogTransfer.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` use the generalized
complete means in TwinSieveGram. For M ≤ z⁵, M ≤ z²u and L = 3 log u − log M > 0,
`survivor_neg_three`, `survivor_neg_charge` and `logVote_negative_exact`
give the exact vote y(p) log((p+2)/M)/L on surviving negative-sign composites.
For 2 ≤ R ≤ z, R < p and max(z,u) < p+2 in [M/2,M], write

    U = 64 M / log²R + 2048 R²(R+1)² / log⁴R.

`survivorRows_log_bound` bounds the survivor count by U.
`logVote_credit_transfer` bounds the absolute error from the weighted twin
count by U log(2)/L + M log(4)/(z log z), for all weights in [0,1].
`fifth_normalized_transfer` uses x = (t⁵−2)/2 and R = t, including u = t²
with z ≥ t^(3/2) and u = t³ with z ≥ t, when 2 max(z,u) ≤ t⁵.

**Conditional research reduction.** `signed_progression_minorant` keeps
the signed progression error for any pointwise sieve minorant.
`twins_of_frequent_masked_progression_margin` combines that exact
minorant with the quartic square-and-cube mask: on frequently many dyadic
windows, positivity of one finite progression main term plus its complete
signed error forces an actual shift-two prime pair beyond every bound.
Only the rowwise minorant on those windows is required; there is no
uniformity in other shifts. The frequent positive margin is an open provider.
`logVote_aux_lower` transfers a second reading's lower bound, and
`signed_sieve_margin` proves the strict sign of the logarithmic constant.
The [derivation](Analysis/TwinLogTransfer.md) applies an external weighted
sieve. Open — prove the one-sided combined progression estimate for
1−μ(p+2), or supply another independent credit lower bound.

The paper argument extends to θ/a = 9/2, with θ = 27/50,
a = 3/25 and b = 1323/2650. The numerical certificate
`signed_sieve_margin_nine_halves` proves that
θ log(371/36) − log(7/2) − θ/96 is positive. The bound θ/96 for
the extra upper sieve integral is external. Hypothesis (H) at 27/50
for the weighted sequence remains open.

## Signed loss from masking squares

[TwinSquareMaskLoss](Analysis/TwinSquareMaskLoss.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` treats the cubic range
2 ≤ t, 0 < u, 0 < L ≤ log u − log t. On all prime rows assume
0 ≤ y(p) ≤ 1, p+2 ≤ t³ and L ≤ 3 log u − log(p+2).
Let A and A□ be twice the original and masked credits and E the original
positive excess. Then `squareMaskedSigned_balance` gives A□ + 2E = A + J,
where J is the sum of the negative parts of the screened square readings.
If p+2 ≤ B², `logVote_prime_root_exact` reindexes 2E by primes t < q ≤ B
with q²−2 in the rows and the screen retained. `logVote_cost_prime_cap`
bounds 2E by the count of primes in that band.

For every natural m ≥ 2, u = m³, L = log m, arbitrary natural z and
p+2 ≤ m⁶, the same weight bounds give `sixth_power_mask_loss`,

    A − A□ ≤ (log 4 / log m) m³.

When z² ≥ m³, `sixth_power_mask_correction` gives the reverse correction

    J log m = ∑ y(q²−2) log(m²/q),

over primes z < q ≤ m² with q²−2 in the prime rows. For z ≥ 2,
`band_log_gap_cap` bounds the sum of log(B/q) over primes z < q ≤ B
by 2(B−z−1)₊ log 4 / log z. Thus `sixth_power_mask_gain` yields

    A□ + 2E − A ≤ 2(m²−z−1)₊ log 4 / (log z log m).

If also p+2 ≥ m⁴ throughout, `sixth_power_mask_upper_window` gives
A□ + 2E = A exactly. Independent signed positivity remains open.

## Perfect-square masking: zero leakage and signed positivity

[TwinSquareMask](Analysis/TwinSquareMask.lean),
[TwinSquareMaskExpansion](Analysis/TwinSquareMaskExpansion.lean), and
[TwinSquareMaskOptimization](Analysis/TwinSquareMaskOptimization.lean)
use the exact square correction from commit d0e5010b.
The full argument and paper-level extensions are in
[the square-mask note](Analysis/TwinSquareMask.md).

For natural t ≥ 2, u > t, positive L ≤ log(u/t), partner bound p+2 ≤ t³,
and row weights 0 ≤ y ≤ 1, a positive logarithmic excess is possible only
at a pure prime square p+2 = q² with q > t. The reusable declarations
factorCharge_deficit_rough and logVote_excess_pure_square are in TwinSignedRough.
The truncated correction is exact at D=t by logVote_cost_cubic_exact.

The mask squareMask deletes exactly perfect-square partners; it does not
impose squarefreeness. squareMask_cost_zero proves zero positive leakage.
squareMask_prime preserves every genuine twin weight. The full vote equals
the base weight when its prime partner exceeds both cutoffs.
sixth_power_squareMask_cost_zero gives the exact specialization

    M=m⁶, t=D=m², u=B=m³, L=log m, m≥2.

squareMaskedSigned_mobius_expansion is an exact signed progression formula:
each masked mass is the original prime-row mass minus its square-partner
mass minus its unchanged Möbius mass. The outer sieve is retained.
squareMaskedSigned_square_subtraction preserves negative square readings;
the removed mass is not replaced by its positive part.

For fixed u, increasing positive L increases the masked signed statistic.
Increasing z up to t increases it under the stated row hypotheses.
When t ≤ u < p+2 ≤ t³, squareMaskedSigned_cube_exact identifies the value
at z=t with twice the weighted twin count, and
squareMaskedSigned_le_cube_cutoff shows no natural z improves it.

**Conditional research reduction — Open provider.**
twins_of_squareMasked_positive deduces unbounded twins from frequent strict
positivity of this actual masked signed statistic. No RH or simplicity
premise is required for the finite identities. A proof of independent
positivity under RH is not supplied. The two-sided O(√M log M) masking
perturbation estimate in the note remains a paper deduction.

## Screen just below the cube root

[TwinSieveExcess](Analysis/TwinSieveExcess.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` proves
`logVote_cost_box`. Take natural t ≥ 2, z > 0, 4h ≤ z. On the prime rows
in (x,2x] suppose p+2 ≤ min(t⁵,(z+h)³,B²), 0 ≤ y(p) ≤ 1 and y(p) ≤ c
on p+2 = q² with q prime, where c ≥ 0. For V = logVote z (t²) (log t) y,

    2 cost(x,V) ≤ c · #(primes in (z,B]) + 8h².

Apart from prime squares, a positive excess requires p+2 = q²b
with z < q ≤ z+2h and z < b ≤ z+4h. With t = R², R = 2^D and
t⁵ ≤ (z+h)³, `logVote_cost_near_cube` takes B = t²R and bounds twice
the cost by

    c · (t² + (log 4 / log(t²)) · t²R) + 8h².

The cap c can be zero when the reading vanishes on shifted prime squares.
Neither theorem gives a lower bound on the signed credit.

## Screened positive excess at shift two

[TwinSieveExcess](Analysis/TwinSieveExcess.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` proves
`logVote_cost_screened`. Let t = R², 2 ≤ r ≤ t ≤ z and v = z·2^D
with natural parameters. Suppose 0 ≤ y(p) ≤ 1 and p+2 ≤ min(t⁵,v²z)
for prime rows in (x,2x]. With V = logVote z (t²) (log t) y, put
A = 64t⁵/log² r and B = 2048r²(r+1)²/log⁴ r. Then

    2 cost(x,V) ≤ 3t²R + (log 4 / log z) (2A/z + Bv).

`logVote_cost_band` restricts mixed leaks p+2 = q²b to z < q ≤ v
because both q and b survive the screen. `band_reciprocal_bound`
sums a majorant A/q² + B over that prime band. The proof uses the nonnegativity
lemma `charge_nonneg` from `TwinSignedRough`. The finite bound applies
in particular at t = 2^(6j), z = 2^(10j−1), v = 4z, r = 2^(2j)
for positive j. The signed credit lower bound remains open.

## Total positive excess at shift two

[TwinSieveExcess](Analysis/TwinSieveExcess.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` proves
`logVote_cost_dyadic`. Let t = R² = 2^D with R ≥ 2 natural and
L = log t. Assume p + 2 ≤ t⁵ and 0 ≤ y(p) ≤ 1 on every prime row
in (x,2x]. For any natural screen cutoff z, put V = logVote z (t²) L y.
Then

    cost(x,V) ≤ 3t²R/2 + log(2) log(4) t⁴ (512/L⁴ + 73728/L⁶).

For t ≥ 2, u = t·2^D and f(q) ≤ A/q² + B on primes t < q ≤ u with
A,B ≥ 0, `band_tent_bound` bounds the sum of f(q) times
min(log(q/t),log(u/q)) by log(2) log(4) (4A/t + 2Bu) / log t.
The two estimates use opposite ends of each dyadic interval.
A signed credit lower bound on unbounded windows remains open.

## Complete-period bound and mixed leakage

[TwinSieveGram](Analysis/TwinSieveGram.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` uses the product
`sieveWeight` of 2/p minus the hit indicator over prime divisors p of
odd squarefree d, with zero on the other indices. Write G for the sum
of the empty-set values on 1 ≤ d ≤ R. Then `sieveWeight_bound` gives
a unit absolute cap and `sieveMass_le_weight` gives sieveMass R ≤ G.
For prime q > R, `pairGram_le_weight` proves H ≤ G by averaging
translations one prime coordinate at a time.

For natural 2 ≤ R ≤ t < q with q prime, assume p + 2 ≤ M for every
prime p in (x,2x]. With J = ⌊M/q²⌋, `mixedLeaks_log_bound` gives

    N(q) ≤ 64 J / (log R)² + 2048 R²(R+1)² / (log R)⁴.

Here N(q) counts the mixed rows defined below with arbitrary natural u.
No signed credit bound follows. The strict surplus remains open.

## Harmonic lower bound for two-form sieve weights

[TwinSieveMass](Analysis/TwinSieveMass.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` defines `oddPairMass`
as the sum of 1/(rs) over positive odd r,s ≤ K with rs squarefree.
For every natural K, `squarefree_pair_quarter` proves that at least a
quarter of the reciprocal product mass of the odd box survives.
For every integer R ≥ 1, `sieveMass_lower` gives

    (log R)² / 64 ≤ sieveMass R = ∑_{d ≤ R odd squarefree} τ(d)/d,

where τ counts positive divisors. This bounds G from below whenever
the surviving weights majorize these summands and are nonnegative
elsewhere. TwinSieveGram applies this to the centered product.

## Finite upper sieve for mixed partners

[TwinPairSieve](Analysis/TwinPairSieve.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` bounds the mixed count N(q) defined below.
For q ≥ 2, R ≤ t and p + 2 ≤ M on all prime rows, put J = ⌊M/q²⌋.
At a = i + 1, `pairHits` records those divisors k > 1 of d dividing a
or q²a − 2. Write w_d(i) = c_d(pairHits), with arbitrary real c_d,
and take |w_d(i)| ≤ B_d for all i and 1 ≤ d ≤ R. Set G = ∑_d c_d(∅).
With H = `pairGram`, the sum over d,e ≤ R of the mean of w_d w_e
over a period of length de, `mixedLeaks_sieve` gives

    N(q) G² ≤ J H + 2 (∑_{1 ≤ d ≤ R} d B_d)².

The primes on each mixed row exceed R, so there is no small-prime
exception. TwinSieveGram estimates both G and H for explicit weights.

## Which partners contribute positive excess

[TwinSignedRough](Analysis/TwinSignedRough.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` takes natural 2 ≤ t < u ≤ t²,
L = log u − log t and arbitrary natural sieve cutoff z. On a row p let
n = p + 2 ≤ u²t and 0 ≤ y(p) ≤ 1. With the same vote V as below,
`logVote_excess_iff` characterizes V(p) > 1ₚᵣᵢₘₑ(n). Precisely, the sieve
must pass, y(p) must be positive and `leakShape` must hold. For some
prime q > t this means

* n is q², q³ or q⁴, or
* n = q²a with a prime, a ≠ q, a > t and qa > ut.

For prime rows p in (x,2x] assume these size and weight bounds on every
row. Count all rows of the first type by P (`powerLeaks`) and those
of the second type for a fixed q by N(q) (`mixedLeaks`), dropping the sieve
and weights from both counts. Then `logVote_cost_shapes` gives

    2 L · cost(x,V) ≤ L P + ∑_{t < q ≤ u prime} N(q) min(log(q/t), log(u/q)).

Each N(q) counts simultaneous primes a and q²a − 2 on the specified rows.
The mixed weight is at most L/2. The inequality uses no prime indicator
on the full shifted partner and no cancellation assumption.

**Open.** By `logVote_credit` and `frequent_surplus` a strictly larger
lower bound on L A over unbounded admissible windows would suffice.
The classification alone gives no such lower bound.

## Exact correction on square progressions

[TwinSignedRough](Analysis/TwinSignedRough.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` uses the signed vote V,
charge H and signed sum A defined below. Let z be any natural sieve
cutoff, u ≥ 1, B natural and 0 < L ≤ log u. On each prime row p in
(x,2x] put n = p + 2. Require n ≤ B², L ≤ 3 log u − log n and 0 ≤ y(p) ≤ 1.

For primes q ≤ B, sum over rows where q² divides n and either q ≤ D
or q² = n. On rows surviving the sieve take y(p) max(L − H(n), 0),
and zero elsewhere. This sum C(D) is `squareDebit`. It uses no Möbius
value or primality indicator on n. By `unique_square_of_deficit`, two
distinct prime square divisors force H(n) ≥ L. Consequently
`logVote_cost_exact` gives

    2 L · cost(x,V) = C(B).

For natural 2 ≤ t ≤ D and M ≤ B², further assume n ≤ M on all rows
and L ≤ log u − log t. Put R = 2 L · cost(x,V) − C(D).
Then `logVote_cost_truncated` proves

    0 ≤ R,
    R D (log t)² ≤ 2 M log 4 (log 4 + 1) (log(D/t) + 2 log 2),
    R = 0 if M ≤ D² t.

The correction retains the exact pure-square contribution at every D.
A remaining positive row has n = q²k with q > D and k > t, which
explains the cutoff for exactness.

**Open.** In the exact range it suffices by `frequent_surplus` and
`logVote_credit` to show L A > C(D) on arbitrarily large windows.
The identity supplies no lower bound on the signed statistic.

## A second logarithm from the cofactor

[TwinSignedRough](Analysis/TwinSignedRough.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` keeps the signed
reading V and signed sum A below. Let z be any natural sieve cutoff.
Take natural t ≥ 2, u ≥ 1, M ≤ B² and real 0 < L ≤ log u − log t.
On all prime rows p in (x,2x] require n = p + 2 ≤ M,
L ≤ 3 log u − log n and 0 ≤ y(p) ≤ 1. Then `logVote_cost_thin` gives

    (2 L · cost(x,V) − L π(B)) t (log t)² ≤ 4 M log 4 (log 4 + 1) log 2.

For positive excess n has a prime square divisor q². If n = q² k with
k > 1, `cofactor_of_deficit` gives k prime above t or q dividing k.
Indeed if k were composite with least prime a distinct from q, then
(qa)² ≤ n, so the charges of q and a together reach L. For r < q ≤ 2r,
K = ⌊M/r²⌋, there are at most π(K) − π(min(K,t)) + ⌊K/r⌋ possible k.
The prime band and the cofactor count each supply a logarithm.
The separate L π(B) pays for pure squares k = 1.

**Open.** Use the smaller of this bound and the previous bounds on cost.
By `logVote_credit` and `frequent_surplus`, it suffices to prove

    L A > L π(B) + 4 M log 4 (log 4 + 1) log 2 / (t (log t)²)

on unbounded windows. The signed lower bound is still missing.

## Shift two on square progressions

[TwinSignedRough](Analysis/TwinSignedRough.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` retains exactly the same
signed sum A and vote V as below. For natural z, positive natural u,
natural B and real L > 0 require, on each prime row p in (x,2x],
n = p + 2 ≤ B², L ≤ 3 log u − log n and 0 ≤ y(p) ≤ 1. Write

    d(q) = log u − log q
    W(q) = max(0, min(2d(q), L − d(q)))
    P = ∑_{q prime ≤ u} W(q) ∑_{p prime in (x,2x], q² | n, q² < n} y(p).

Here `repeatWeight_le` bounds 3W by 2L. By `logVote_credit` and
`logVote_cost_progressions`,

    2 L · credit(x,V) = L A
    2 L · cost(x,V) ≤ P + L π(B).

For n = q²k with k > 1, a prime divisor of k gives the upper bound 2d(q)
on the charge deficit even when that divisor is q. The q term itself
gives the other bound L − d(q). Pure squares cost at most L per root.
The progression sum uses neither a Möbius sign nor a primality test on n.
No auxiliary t is needed. The remaining strict inequality P + L π(B) < L A
on unbounded windows would suffice by `twins_of_squareProgressions`.
No signed lower bound is proved.

## Positive excess of the logarithmic reading

[TwinSignedRough](Analysis/TwinSignedRough.lean) uses
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`.
The reading `logVote` is half the signed summand below, zero off the
sieve. By `logVote_credit` its credit equals A/2.

For any natural sieve cutoff z take natural t ≥ 2, u ≥ 1, M and real L > 0.
Assume L ≤ log u − log t. On all prime rows in (x, 2x] require n = p + 2 ≤ M,
L ≤ 3 log u − log n and 0 ≤ y(p) ≤ 1. Then `logVote_cost` gives

    2 L t log t · cost(x, logVote) ≤ 4 M log 4 log 2.

This controls actual positive excess before summing signed errors.
Every positive row has some q² ∣ n with q prime and 2 L times the row
excess at most log(q/t). The general lemma `square_log_tail` bounds the
resulting weighted sum by applying the square count at t, 2t, 4t, … .
The threshold t need not coincide with z.

**Conditional research reduction.** `twins_of_logVote` uses the same
signed statistic A as `signed_log_expansion`. The new sufficient threshold
is 4 M log 4 log 2 / (L t log t). For M = m⁵, u = m², t = m and L = log m
with m ≥ 2 it is 4 m⁴ log 4 log 2 / (log m)² for any z.
**Open.** Prove a strictly larger lower bound for A on arbitrarily large
admissible windows. Negative contributions remain in A.

## Logarithmic divisor weights at shift two

[TwinSignedRough](Analysis/TwinSignedRough.lean) in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen` also gives a signed
lower bound with independent cutoffs. Write H(n) for `factorCharge`,
the sum of log(u/q) over distinct primes q ≤ u dividing n.
For u positive and n > 1 composite with μ(n) = −1,
`charge_of_negative_composite` proves H(n) ≥ 3 log u − log n.

Take natural z ≥ 2, u ≥ 1, M, and real L > 0. On every prime row in
(x, 2x] suppose n = p + 2 ≤ M, L ≤ 3 log u − log n and 0 ≤ y(p) ≤ 1.
Use `logReading` to multiply y(p) by 1 − H(n)/L. This keeps y(p)
unchanged on prime partners above u by `logReading_prime`.
Let A be the sum of the modified reading times 1 − μ(n) on the rows
with no prime divisor of n at most z. Then `signed_log_error` gives

    A − 2 (credit x y − cost x y) ≤ 2 M log 4 / (z log z).

There is no lower bound on z in terms of M. The signed statistic changes.
By `signed_log_expansion` it equals the original signed sum minus the
sum over primes q ≤ u of log(u/q)/L times the original signed sum on
q ∣ p + 2. The correction keeps negative readings.

**Conditional research reduction.** `twins_of_signed_log` transfers
strict crossings to unbounded twin primes at shift 2.
**Open.** Lower-bound A independently above the square-divisor error on
arbitrarily large admissible windows. Control of the unrestricted
Möbius average alone does not bound the signed progression terms.

## Signed rough rows

[TwinSignedRough](Analysis/TwinSignedRough.lean) works in
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`. For natural z ≥ 2
and p + 2 ≤ M on the prime rows in (x, 2x], `square_tail` bounds the
number of rows with some prime q > z satisfying q² ∣ p + 2 by
2 M log 4 / (z log z). This applies before sieving.

Now assume 2^D ≤ z, M ≤ z³ 2^D, z < p + 2 and 0 ≤ y(p) ≤ 1 on the rows.
On those rows where no prime ≤ z divides p + 2, `signedRough` sums
y(p)(1 − μ(p + 2)). The unsigned part counts all survivors with weight y.
By `signed_rough_error`, this sum exceeds twice the weighted twin count
by at most

    2 M log 4 / (z log z) + D(D+1) M (log 4 / log z)³ / 6.

The two terms pay for square divisors and negative-sign composites.
For unity weights this compares a raw sieve count minus a restricted
Möbius sum with twice the number of twins.

**Conditional research reduction.** `twins_of_signed_rough` applies
`frequent_surplus` to the original readings.
**Open.** Show that the signed statistic strictly exceeds this error on
arbitrarily large admissible windows by an independent arithmetic estimate.
Theorem 1 of [Lü, Wang and Wu](https://arxiv.org/abs/2610.20242v2)
concerns the unmasked sum and is unused in these proofs.

## Dyadic bound on leakage

[TwinDyadicLeakage](Analysis/TwinDyadicLeakage.lean) uses the namespace
`RiemannResearch.Analysis.OneOrdinate.MobiusScreen`. For natural z ≥ 2,
D ≥ 0 with 2^D ≤ z and M ≤ z³ 2^D, assume p + 2 ≤ M on the prime rows.
The reading may depend on the window and need only be bounded above by one.
Keep the rows with negative Möbius sign and no prime divisor of p + 2
up to z. Then `dyadic_rough_cost` bounds the positive excess of this
reading by D² M (log 4 / log z)³. For each pair of lower dyadic endpoints
r, s, the third prime is at most M / (r s). The estimate `band_cap_log`
charges this last band at the actual cap. No prime-pair input is used.

Under the same assumptions, `ordered_rough_cost` sharpens the bound to
D(D+1) M (log 4 / log z)³ / 12. A leaking composite is squarefree with
three distinct prime factors greater than z. All six orders occur in
the cover. The first two band indices satisfy i + j < D by the product
bound, leaving D(D+1)/2 boxes. A triple determines at most one row.

For M positive, `dyadic_rough_scaled` bounds the cost times (log M)² / M
by 16 (log 4)³ D² / log z. With readings in [0,1] and z < p + 2,
`dyadic_credit_limit` gives vanishing error on this scale between retained
credit and the original surplus when D² / log z tends to zero.

**Conditional research reduction.** `twins_of_ordered_credit` uses the sharper
threshold in `frequent_surplus` at shift 2, with readings in [0,1] and
z < p + 2 on each row. The earlier `twins_of_dyadic_credit` still applies.
**Open.** Prove independently on unbounded windows that retained credit
strictly exceeds D(D+1) M (log 4 / log z)³ / 12. The unmasked sign
estimate does not establish this inequality.

## Möbius credit on actual prime rows

Fix \(R_x=\{p\ {\rm prime}:x<p\le2x\}\), \(N_x=|R_x|\). Keep the
partner \(p+2\) even beyond \(2x\). For a mask \(K\subseteq R_x\) let
\(C_-(K)\) and \(C_+(K)\) count the rows with \(\mu(p+2)=-1,+1\)
respectively, and \(U(K)=C_-(K)+C_+(K)\). Then
\[
 C_-(K)=U(K)-C_+(R_x)+C_+(R_x\setminus K).
\]
This keeps the exact signed correction. [TwinMaskedSignCredit](Analysis/TwinMaskedSignCredit.lean)
proves the identity, its marginal lower bound, eventual transfer under
explicit normalized limits, and its specialization to the moving cube mask.
These are actual arithmetic rows. No assignment of zeros, marked sites or
surrogate prime scores is needed for this credit calculation.

**Analytic deduction on paper.** Theorem 2 of [Lü, Wang and Wu,
*On the Hardy–Littlewood–Chowla conjecture*, v2](https://arxiv.org/html/2610.20242v2)
states that each sign has counting function \((A_2/2+o(1))\pi(x)\),
where \(A_2=\prod_{q>2}(1-1/(q(q-1)))\) over primes. Subtract at \(x,2x\)
and use the prime number theorem to obtain the same density on \(R_x\).
This is an external preprint input. Its asymptotic is not formalized by the
finite transfer declarations.

For a fixed finite set \(S\) of odd primes take \(K_S=\{p\in R_x:
q\nmid p+2\ (q\in S)\}\). The prime number theorem in fixed progressions
and CRT give
\[
 U(K_S)/N_x\longrightarrow A_2 r_S,\qquad
 r_S=\prod_{q\in S}\frac{q(q-2)}{q(q-1)-1}.
\]
Indeed at \(q\in S\) the local probability becomes \(1-1/(q-1)\)
in place of \(1-1/(q(q-1))\) for squarefreeness. To pass from finitely
many square tests to global squarefreeness, truncate at \(Y\ge\max S\).
The fraction admitted by the truncation but not squarefree, even before
applying \(K_S\), tends for fixed \(Y\) to the truncated product minus
\(A_2\), by Theorem 2 summed over signs. This difference tends to zero
as \(Y\to\infty\). No growing-modulus prime number theorem is used.

Consequently \(\liminf C_-(K_S)/N_x\ge\max(0,A_2(r_S-1/2))\).
The bound gives \(A_2/10\) for \(S=\{3\}\) and \(A_2/82\) for
\(S=\{3,7\}\). For \(S=\{3,5\}\) the signed coefficient is
\(-A_2/38\); the two marginal densities alone permit zero retained
negative credit. A positive lower bound there needs joint information.

**The moving band.** On \(x=m^3-1\) one may also reject every row with a
prime \(m<q\le2m\) dividing \(p+2\), at cost \(O(N_x/\log m)\) rows.
For each such \(q\), the [Montgomery–Vaughan Brun–Titchmarsh
inequality](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) bounds the prime
rows in the reduced class \(-2\bmod q\) by \(2x/((q-1)\log(x/q))\).
The prime number theorem gives \(\sum_{m<q\le2m}1/(q-1)=O(1/\log m)\).
The finite inequality `band_credit_loss` majorizes the lost credit by the sum of these progression counts for any row weights bounded above by one, including signed weights. The same upper bound holds for the rows rejected by the weaker
\(p+2<(q+h)^3\) rule of `moving`, for any \(h\). Thus the \(A_2/82\)
credit survives this band test. The band bound says nothing comparable
about the additional requirement `hits m p = 0`.

**Why the fixed-screen credit cannot be combined with a small cost at this scale.**
For \(y(p)={\bf1}_{K_S}(p){\bf1}_{\mu(p+2)=-1}\), also allowing the
moving band veto above, every twin row survives for sufficiently large \(m\).
The full positive excess then equals \(C_-(K)-B(x)\), where \(B(x)\)
counts twins with first member in \((x,2x]\). Independently \(B(x)=o(N_x)\):
for each fixed \(Y\), a twin row eventually avoids every odd prime
\(q\le Y\) in its partner. Fixed-modulus PNT and CRT bound its upper
relative density by \(\prod_{2<q\le Y}(1-1/(q-1))\) over primes.
This tends to zero by divergence of the prime reciprocal sum.
Consequently the cost for the \(\{3,7\}\) mask itself has liminf at least
\(A_2/82\) after division by \(N_x\), even with the moving band veto.
A strict saving of a fixed fraction of its credit is impossible at this
scale. A positive *unnormalized* difference remains possible.

**Comparison with the ordinate readings.** With sites in the window,
`credit_eq_moment` expands the raw moment into actual prime-indexed
rows, and `moment_balance` retains both signs of the aggregate row error.
The `Reading` structure allows an arbitrary real frequency; it does not
identify the sampled frequency with a zeta zero. The arithmetic Möbius
row used here has no proved equality to such a cosine reading.
Transferring its credit to a spectral construction needs a signed or
one-sided comparison on the very same retained rows.

**Remaining estimate.** In `moving_signed_balance`, \(K\) enforces
both the band test and `hits m p = 0`. For \(h=\lfloor\sqrt m\rfloor\),
an independent positive lower bound \(C_-(K)\ge\delta m^2\) along an
unbounded sequence would dominate the existing \(O(m^2/\log m)\) cost
and prove infinitely many twins. Equivalently one can budget the exact
signed masked sum via \(2C_-(K)=U(K)-\sum_{p\in K}\mu(p+2)\).
Neither the fixed-mask density nor the raw cosine identity supplies that
joint estimate. No simplicity, GUE or ratios estimate is used here.

## Finite identity

For readings whose sites lie in the window, `moment_balance` gives
$M(x)-B(x)=E_+(x)-E_-(x)$. Here $M$ is the raw cosine moment and $B$
is the actual twin count. The sums `rowExcess` and `rowDeficit` take the
positive and negative parts of each prime row's error after summing
over labels. Missing partners remain in that error.

## Conditional research reductions

| Declaration | Sufficient input or equivalence |
|---|---|
| `unbounded_twins_of_margin` | An upper bound on the signed overcount and a strict crossing of that bound on the same arbitrarily large blocks suffice. |
| `unbounded_twins_of_row_surplus` | With sites in the window, $M(x)>E_+(x)$ on arbitrarily large blocks suffices. This allows a shrinking surplus and requires no zero-lag estimate. |
| `twins_iff_dyadic_threshold` | With sites in the window and $c_j-1<E_+-E_-\le c_j$ eventually at $x=2^j$, infinitely many twins are equivalent to $M(2^j)>c_j$ for arbitrarily large $j$. For $c_j=E_+$ the error condition reduces to $E_-<1$. |
| `unbounded_twins` | The normalized version uses both fields of `Estimates` and a fixed positive excursion of `scaledCos`. It applies the one-sided margin with half that gain times `scale`. |
| `twins_of_spectral_vote_crossing` | Under RH, an eventually admissible common-height schedule and the frequent strict bound $2<X^2\,\mathrm{credit}_X$ force infinitely many actual shift-two prime pairs. The strict crossing remains an open arithmetic input. |

## Centered phase moments on prime rows

[OneSidedTwin](Analysis/OneSidedTwin.lean) defines `centeredCrossRow` on a
finite family of upper primes. `centeredCrossRow_error` bounds the error at
one shifted site using the raw off-diagonal and diagonal errors and the
centering correction. `centeredCrossRow_cost` sums the bound on actual prime
rows for any weight of absolute value at most one with unit diagonal.
Estimating those errors for a particular ensemble and proving positive
credit are separate arithmetic obligations.

## Signed lag-two screen

[`TwinKernelExcess.lean`](Analysis/TwinKernelExcess.lean) keeps the
lag-two subtraction signed and excludes every shifted false positive
from the candidate columns.

| Declaration | Checked conclusion |
|---|---|
| `cutSum_centered_exact` | Exact finite completion-of-squares identity for an arbitrary fitted column mean. |
| `cutSum_centered_upper` | For every $r>0$, the unknown $k$-column contribution is at most $kc+Q/(4r)+k(1-q)r$, where $Q$ is the centered square sum and $|D|q=k$. No division by $|D|$ is used. |
| `screened_cost_centered_upper` | One lag-two-independent screened subset controls the full false-positive cost by its retained signed term plus the same mean/variance penalty. Proper endpoints and all shifted exclusions remain explicit in the witness. |

**Open.** For the actual readings, prove an independent bound and a
strict crossing on arbitrarily large common blocks. The row error
contains the partner's prime indicator, so the identity alone gives
no frequency estimate. The two analytic limits in `Estimates` remain
hypotheses for the normalized criterion.
