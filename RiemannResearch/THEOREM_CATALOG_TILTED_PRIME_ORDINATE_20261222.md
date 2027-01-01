# A mixed upper bound for prime tuples and zeta occurrences

**22 December 2026 · Conditional research reduction.** [Lean source](Analysis/TiltedPrimeOrdinate.lean),
namespace `RiemannResearch.Analysis.TiltedPrimeOrdinate`. The estimate
`Bound` is **Open**, even with RH and Dirichlet GRH. The forward implications in Section 3
use neither as an extra premise. [Section 8](#8-lean-results-and-remaining-inputs)
identifies the formal results in Sections 4–7 and the remaining paper arguments.

## Composite Mellin transfer on growing bands

**Conditional research reduction.** The [Lean source](Analysis/CompositeMellinTransfer.lean)
uses namespace `RiemannResearch.Analysis.CompositeMellinTransfer`.
The [GRH paper](https://rh-grh-simplicity-gue-hardy-littlewood.dreamymeter1.chatgpt.site/grh)
records Notes 440, 458 and 493, with the score and both cutoff choices.

- `expansion` retains both directed mixed terms and the divisor pair with
  their signs in the actual complex Mellin band. `three_errors` bounds its norm.
  `energy` controls the difference of squared norms.
- `losses`, `width_identity`, `from_progressions` and `enlarged_comparisons`
  give the frequency and error bookkeeping for the progression estimates.
- `note493` uses `Comparisons` at each of the two enlarged widths.
  `common_band` compares scores on one shared band.
- `note458` uses both original bands and `DensityLimit`. The latter follows
  from a uniform reciprocal-log norm estimate by `density_of_bound`.

Additional analytic estimates for the growing bands

- [MellinProgressions](Analysis/MellinProgressions.lean) proves
  `progression` under `GRHProgressions.Goldbach.GRH`. For every real twist
  $u$ and reduced class modulo $q$, the Mangoldt discrepancy up to $x$
  is bounded by $C\sqrt{x}\log^2(2q(2+|u|)x)$. The main term is
  $x^{1+iu}/((1+iu)\varphi(q))$. `block` and `primeBlock` give
  $O(\sqrt X\log^2 X)$ on the entire block, including the prime-only
  version with weight $\log p$.
- [CompositeMellinWidths](Analysis/CompositeMellinWidths.lean) proves
  `discarded_rapid` for the squarefree divisor tail indexed by subsets
  of the wheel primes. The proof uses Mertens' first theorem and a
  finite Rankin bound. `original_fits`, `alternate_fits`, `nested` and
  `strict_gain` compare both original bands to the enlarged bands and to
  $X/(YBK)^2$ with $K=\exp((\log\log X)^2)$. The gain over Note 493
  is at least $K^2$ eventually. `band_comparisons` applies to every
  admissible band given `Progressions` with a rapid remainder.
- [MellinDensity](Analysis/MellinDensity.lean) proves `density_bound`
  with constant $6|S|/\log X$ and `density_limit` for arbitrary moving
  bands, unconditionally by Plancherel. `note458_of_comparisons`
  removes the density hypotheses from the original reduction.
- [MellinWeights](Analysis/MellinWeights.lean) proves `weightedPrimeBlock`
  with the continuous integral and the two endpoint norms plus the
  integrated norm of the derivative as multiplier cost.
- [MellinCRT](Analysis/MellinCRT.lean) proves `crt_band` with constant 9
  on subintervals for compatible classes and `crt_expansion` with the
  corresponding coefficient norm. `crt_model` gives 29 with both
  logarithmic weights for positive $V$ with $V \log X \ge 1$.
  These use $K \ge 2$ and $T(MK)^2 \le X$, unconditionally.
- [MellinMeanSquare](Analysis/MellinMeanSquare.lean) proves
  `mellin_mean_square` on the actual normalized band for arbitrary
  complex coefficients, with constant $(2T+8X(1+\log X))/(2\pi)$.
- [MellinTruncation](Analysis/MellinTruncation.lean) proves `mask_exact`
  off the omitted multiples, `eitherEnd_bound` at both endpoints,
  and `replacement_rapid` given a fourth moment. `six_bands` establishes
  all six admissibility conclusions. `parameters` checks the modulus
  and frequency constraints. `transfer_on_band` retains only the
  aggregate estimates and their rapid remainder.
- [MellinWheel](Analysis/MellinWheel.lean) proves `wheel_lower` for the
  wheel of the actual score. Positivity of $V$ and $V\log X\ge1$
  hold eventually, supplying the weight hypotheses of `crt_model`.
- [MellinCompanion](Analysis/MellinCompanion.lean) proves `residual_cost`
  and `rightPrimeBlock` for the phase $(p-2)^{iu}$ on the right prime.
  The derivative cost plus the two endpoint norms is at most 3.
- [MellinDivisorMoments](Analysis/MellinDivisorMoments.lean) proves
  `fixed_moments`, `fourth_majorant` and `rapid_tau_loss`. For functions
  supported on the exceptional set with the pointwise product majorant
  $D\tau(n)^2\tau(n+2)^2$, the normalized second moment is rapid.
- [MellinBandCost](Analysis/MellinBandCost.lean) proves `cost_sq`
  and `cost_rapid`. The squared normalized band cost is at most
  $18(\log X)^5/(2\pi)$ times the coefficient mean square when
  $0\le T\le X$ and $\log X\ge1$.
- [MellinSubstitution](Analysis/MellinSubstitution.lean) proves
  `full_mask`, `truncError_rapid` and `truncation_in_band` for the actual
  cutoffs and both endpoint masks. The normalized band error of replacing
  the wheel inclusion-exclusion is rapid in all three products on every
  nonnegative band of width at most $X$, without GRH.
- [MellinLocalFactors](Analysis/MellinLocalFactors.lean) proves
  `ratios` and `cutoff` from Note 484. For integer $z\ge3$ the finite
  ratios equal $S_z$ and $1\le S_z\le3/2$.

### The retained densities in Notes 484 and 487

All results in this subsection are unconditional apart from the explicit
arithmetic discrepancy hypothesis of the last transfer implication.
Here rapid means that multiplication by any fixed nonnegative integer
power of $\log X$ still gives a limit of zero.

- [MellinMobiusMean](Analysis/MellinMobiusMean.lean),
  [MellinSmooth](Analysis/MellinSmooth.lean) and
  [MellinRoughMean](Analysis/MellinRoughMean.lean) prove
  `rough_convolution` by finite Möbius inversion and `rough_rapid`
  for $Y\ge X^{1/4}$ at the actual wheel $z=X^{1/(\log\log X)^2}$.
  The smooth majorant is at most $e^{96}\log X$.
- [MellinTotientLoss](Analysis/MellinTotientLoss.lean) controls the
  absolute cost of the totient substitution by $8\log^2(X)/z$ eventually.
  [MellinRoughPairs](Analysis/MellinRoughPairs.lean) proves `pair_split`
  and bounds the overlap by $(1+\log X)^2/\lfloor z\rfloor$.
  [MellinRoughCoefficients](Analysis/MellinRoughCoefficients.lean)
  proves `note487_weights` and `both_cutoffs` for the two single means
  and the coprime double sum. This is the logarithmic saving used here.
  The sharper exponential rate for the full range of variable wheel
  parameters in Note 487 is outside this result.
- [MellinSingularLimit](Analysis/MellinSingularLimit.lean) proves
  $0\le S_n-S\le 3/(2n)$ for $n\ge3$ and `normalized_rapid` at the
  actual cutoff. [MellinMixedWheel](Analysis/MellinMixedWheel.lean),
  [MellinPairWheel](Analysis/MellinPairWheel.lean) and
  [MellinPairTail](Analysis/MellinPairTail.lean) evaluate the two subset
  expansions and bound both truncation errors. The local coefficient of
  a shared 2 is $1/2$. A shared odd prime gives zero.
  [MellinRetainedCoefficients](Analysis/MellinRetainedCoefficients.lean)
  combines the two normalized limits and three rough coefficients in
  `retained_coefficients`.
- [MellinDensityPerturbation](Analysis/MellinDensityPerturbation.lean)
  and [MellinLogProfiles](Analysis/MellinLogProfiles.lean) control
  continuous perturbations with polynomial logarithmic growth.
  [MellinTruncatedPairs](Analysis/MellinTruncatedPairs.lean) proves
  `comparisons_iff_short` whenever $0\le T\le X$ eventually.
  [MellinRetainedDensities](Analysis/MellinRetainedDensities.lean)
  proves `crtProfile_rapid` and `primeProfile_rapid` on arbitrary bands.
  `transfer_of_discrepancies` gives the transfer for every admissible
  band with the stated lower cutoff given the three arithmetic errors.
- **Open** — bound `Discrepancies` for the actual truncated sums.
  Sum the weighted CRT and the two directed prime progression estimates
  with their signed coefficients and identify the three integrals.
  The earlier `Progressions` route also remains sufficient.

No decay of the composite score or positivity of the twin count is concluded.

## 1. One ensemble and two prime families

Take integer $X\ge2$, real $T>0$ and the uniform law on the $N=N(T)>0$
positive zeta zero **occurrences** through height $T$. Labelling counts each
zero with its analytic order. Every sum uses this same list. In the first
case take $P_X=\mathbb P\cap(X,2X]$ and
$Q_X=\mathbb P\cap(X+2,2X+2]$. They can overlap. There is no selection on
whether a partner exists. For tuples use a fixed finite set $D$ of positive
integers containing $1$, and shifts $h=d-1$ for $d\in D$. Write $r=|D|$,
$\nu_p=|D\bmod p|$ and
$$
 S_D=\prod_p\frac{1-\nu_p/p}{(1-1/p)^r},\qquad
 A_X=\frac{\log^r X}{X}
 \#\{X<n\le 2X:\ n+d-1\in\mathbb P\ \forall d\in D\}.
$$
These are `PrimeTupleCountLaws.tupleSingularSeries` and `rate`. Thus
$D=\{1,3\}$ tests the ordered gap two even at the right endpoint.
For $D=\{1,3\}$ the series attains the sharp cardinality-two constant.
The two offsets coincide modulo $p$ precisely when $p\mid 2$.
Thus `twin_series_eq_floor` and `floor_two` give
$S_D=c_2=2C_2=2\prod_{p>2}(1-(p-1)^{-2})$.

### 1.1. The sharp constant at fixed cardinality

Source: user-provided local minimum and CRT strategy, 23 December 2026.
[Finite admissibility](Analysis/GallagherEulerTail.lean),
[lower bound and exact correction](Analysis/GallagherSeriesFloor.lean),
[CRT and sharpness](Analysis/GallagherSharpness.lean). The results here
are unconditional.

`Gallagher.admissible_iff_small` identifies the all-prime predicate
`Gallagher.Admissible` with the finite test. Both are defined in
[GallagherEulerTail](Analysis/GallagherEulerTail.lean) for use by the
arithmetic and tilted arguments. By `Gallagher.fixed_series_pos_iff`,
for positive offsets the series is
positive precisely when $\nu_p<p$ for all primes $p\le r$. These are
the only possible obstructions since $\nu_p\le r$. For an admissible
pattern define $m_p=\min(r,p-1)$ and put
$$
 f_r(p)=\frac{1-m_p/p}{(1-1/p)^r},\qquad c_r=\prod_p f_r(p).
$$
For $p>2r$, Bernoulli's inequality and the bounds
$-x-x^2\le\log(1-x)\le-x$ on $[0,1/2]$ give
$-r^2/p^2\le\log f_r(p)\le0$. The lower scalar bound follows by
differentiating $\log(1-x)+x+x^2$. Since
$\sum_{p>y}p^{-2}\le\sum_{n>y}1/(n(n-1))=1/y$, `floor_explicit` yields
the following computable lower bound for $r\ge1$.
$$
 0 < e^{-r/2}\prod_{p\le 2r} f_r(p) \le c_r \le S_D.
$$
The last inequality is `series_lower`. More precisely, a strict gain
requires a collision, so its prime divides
$\Delta_D=\prod_{a<b,\ a,b\in D}(b-a)$. This yields the exact finite
correction in `series_exact`,
$$
 S_D=c_r\exp L_D,\qquad
 L_D=\sum_{\nu_p<m_p}\log\left(1+\frac{m_p-\nu_p}{p-m_p}\right).
$$
All terms in the sum are strictly positive. Thus `series_eq_iff`
characterizes equality by $\nu_p=m_p$ at every prime. These bounds
also apply to admissible sets of nonnegative integers containing zero.

For $y\ge r$ let $P=\prod_{p\le y}p$. For $0\le i<r$, choose the
unique $a_i\in[1,P]$ with $a_i\equiv 1+(i\bmod (p-1))\pmod p$
at each $p\le y$. Set $D_y=\{iP+a_i:0\le i<r\}$.
The periods separate the labels and $a_0=1$, so $D_y\subseteq[1,rP]$
has cardinality $r$ and contains 1. The realized classes are exactly
$1,\ldots,m_p$ by `crt_residues`. For a smaller requested cutoff one
can use $\max(y,r)$ in this construction, including in the primorial.
For $y\ge2r$ the exact correction gives
$$
 0\le L_{D_y}
 \le 2r\sum_{p>y,\ p\mid\Delta_{D_y}}\frac1p
 \le \frac{2r\log\Delta_{D_y}}{y\log y}
 \le \frac{2r^3(\log r+\log 4)}{\log y}.
$$
Here `large_divisor_sum` counts distinct prime divisors,
$\Delta_{D_y}\le(rP)^{r^2}$ and $P\le4^y$.
This uses only the collision part of the Euler tail since the common
factors have canceled. By `crt_sandwich` and `sharp_infima` the
infimum is exactly $c_r$, both without an anchor and with positive
offsets containing 1. No general attainment claim is needed.

### 1.2. Scope of the asymptotic

`TiltedPrimeOrdinate.no_uniform_rate` shows why the order of
quantifiers matters. For any $r\ge2$ and $X\ge1$, set $M=(2X+r)!$
and $D=\{1+iM:0\le i<r\}$. Every prime $p\le r$ sees just one class.
For each $X<n\le2X$, the proper divisor $n$ of $n+M$ rules out the
second prime. Consequently $A_X=0$ and $|A_X-S_D|\ge c_r$.
Uniform convergence over unrestricted diameters is false even at fixed
cardinality. This example varies $D$ with $X$ and leaves each
fixed-pattern conjecture open. The offsets also exceed the logarithmic
window in [Gallagher.UniformHardyLittlewood](Analysis/GallagherArithmeticInput.lean),
so that restricted uniform hypothesis remains open.

### 1.3. Signed phase weights in refined cells

[BlockWheelCentering.phase_weighted_defect](Analysis/BlockWheelCentering.lean)
(PO-05, paper-1458) keeps the exact parent-centering error over any
commutative ring. If $AN_a=HS_a+e_{0,a}$ and
$W_a=\lambda_a S_a HL+e_{1,a}$, then for arbitrary weights $z_a$,
$
 A\sum_a z_a(W_a-N_a M)=H\sum_a z_a S_a(A\lambda_a L-M)
   +\sum_a z_a(Ae_{1,a}-M e_{0,a}).
$
This identity allows zero cell counts. Bounds for the signed sums and
the two tilted energy estimates remain open.

### 1.4. Signed root rows

For root $i$, take the signed row
$$
 c_i(m)=\frac{-2\pi\sqrt m}{T\log m}\sum_{j\ne i}
                    \cos(\gamma_j\log m).
$$
Set it to zero at $m\le1$ and at every proper prime power $p^a$, $a\ge2$.
The deletion removes just one label, even at a tied ordinate. The integer
mode before this mask recovers $\Lambda(m)/\log m$, including the weight
$1/a$ at $p^a$. Nothing suppresses the signed finite-height error at other
composites. Use the same root in both columns and define
$$
 M_i=\frac{\log^r X}{X}\sum_{X<n\le2X}\prod_{d\in D}c_i(n+d-1).
$$
`column_limit`, `signal_limit` and `uniform_signal` give
$\sup_i|M_i-A_X|=o_{D,X}(1)$ for fixed $D,X$ as $T\to\infty$.
They use [UnifiedPrimeOrdinate.row_limit](Analysis/UnifiedPrimeOrdinate.lean),
whose fixed rational synthesis applies to an arbitrary real deletion
height. Uniformity follows by choosing a violating height when one exists.
The earlier [existence test](THEOREM_CATALOG_UNIFIED_PRIME_ORDINATE_20261222.md)
clips the count at one. This construction preserves its size.

## 2. One estimate

For each $k\ge0$ and nonnegative $f\in C_c(\mathbb R^k)$ put
$\lambda_T=\log T/(2\pi)$ and
$$
 F_i=1+\sum_{j_1,\ldots,j_k}^{*}
 f\big((\lambda_T(\gamma_{j_l}-\gamma_i))_{l=1}^k\big),\quad
 I_f=\int f(x)\det[K(x_a-x_b)]_{0\le a,b\le k}\,dx,
$$
where $x_0=0$, $K(t)=\sin(\pi t)/(\pi t)$ with $K(0)=1$, and the star
requires all labels including $i$ to be distinct. There is no Fourier
support restriction. Write $B_T=N^{-1}\sum_i(F_i-1)$ and
$L_{X,T}=N^{-1}\sum_i M_i F_i$. For fixed $b>0$ set
$$
 u_i=\frac bN(M_iF_i-S_D(1+I_f)),\qquad
 E_R(u)=\sum_{i,j}\operatorname{sinc}^2(R(\gamma_i-\gamma_j)/2)
                    \exp((u_i+u_j)/2),
$$
where $\operatorname{sinc}(v)=\sin(v)/v$ with value one at zero.

**Open input `Bound D`.** For each $f,b$ as above, for all sufficiently
large integers $X$, then all sufficiently large real $T$ depending on $X$,
there is a finite $R>0$ with
$$
 \max\{E_R(u),E_R(-u)\}<N+2. \tag{1}
$$
Both signs use the same $R$. This is an absolute excess of two ordered
pairs. A bound of $N+o(N)$ could miss a fixed multiple zero.

## 3. What follows in Lean

* `energy_exact` splits $E_R(u)$ into $N+\sum_i u_i$ and the
  nonnegative remainder of `remainder_nonneg`. This remainder contains
  every off-diagonal pair and $\sum_i(e^{u_i}-1-u_i)$.
  By `two_sinc_le` the mean of the two energies dominates $E_R(0)$.
  A repeated ordinate contributes at least two ordered off-diagonal ones.
  Thus `extract` forces injectivity **and** $|\sum_i u_i|<2$.
* `response_sum` counts every ordered tuple exactly once.
  `tilt_sum` gives $|L_{X,T}-S_D(1+I_f)|<2/b$ under (1).
  `simple_of_bound` takes arbitrarily high cutoffs and uses
  `ActualZeroOrdinate.copyOrdinate_injective_iff` and
  `MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global`,
  including reflection to negative ordinates. The conclusion concerns
  every nontrivial zero, with no assumed simplicity.
* `transfer_error` bounds
  $|L_{X,T}-A_X(1+B_T)|\le\eta(1+B_T)$ whenever all the mark errors
  $|M_i-A_X|$ are below $\eta$ (the Lean hypothesis covers all deletion
  heights). Set $f=0$ first. Taking arbitrary $b$ gives
  $A_X\to S_D$ by `hl_of_bound`. For $S_D>0$ this also controls
  $B_T$ without assuming its boundedness. Indeed
  $S_D|B_T-I_f|<2\eta(1+B_T)+\eta$ when the three errors are below
  $\eta$. Use $B_T\le |B_T-I_f|+|I_f|$ to obtain
  $(c-2\eta)|B_T-I_f|<\eta(3+2|I_f|)$ for any $0<c\le S_D$.
  Thus `absorb` and `gue_of_lower` can take
  $$
    \eta=\frac{c\varepsilon}{3+2|I_f|+2\varepsilon},\qquad b=2/\eta.
  $$
  Indeed $c-2\eta>0$ and $\eta(3+2|I_f|)=(c-2\eta)\varepsilon$.
  `mixed_admissible` uses $c=c_r$ for all admissible patterns of
  cardinality $r$. The finite lower bound from Section 1.1 is also
  sufficient. For each fixed such $D$, `Bound D` implies simplicity,
  rooted GUE, Hardy–Littlewood and eventually $A_X>c_r/2$.
  The tolerance is uniform. The first sufficiently large $X$ can
  depend on $D$, and the subsequent height threshold can depend on
  both $D$ and $X$. Neither the Euler product nor the CRT construction
  proves (1).
* `mixed_two` proves from `Bound twin` the conjunction of global
  simplicity, all rooted sine correlations (`UnifiedPrimeOrdinate.GUE`),
  the gap-two asymptotic and unbounded twin primes. `mixed_all` uses (1)
  for every fixed $D$ to add the full fixed-pattern asymptotics. The
  gap-two instance alone supplies no higher prime tuples. There is no
  uniformity in a growing pattern.

### 3.1. One silent probe and a fixed tilt

[Analysis/TiltedSilent.lean](Analysis/TiltedSilent.lean) takes the zero test
function, $D=\{1,3\}$ and $b=4/S$ with $S=2C_2$. The response at each
root is one. Write $A_X=(\log^2 X/X)\#\{X<p\le 2X:p,p+2\text{ prime}\}$.
In the namespace `TiltedPrimeOrdinate.Silent`, `Reduced` asks for
arbitrarily large natural $X$, then arbitrarily large real $T$ for that
$X$, then one $R>0$ giving both strict bounds in (1).

* `pass_iff` separates injectivity at height $T$ from a diagonal excess
  strictly below two. `diagonal_limit` proves unconditionally that the
  diagonal excess tends to $4|A_X-S|/S$ for each fixed $X\ge1$.
* `critical_simple` needs just one block with arbitrarily large passing
  heights. `closed_band` forces $S/2\le A_X\le 3S/2$ on such a block
  for $X\ge1$. Thus `cofinal_band` and `joint` derive the closed band on
  arbitrarily large blocks, RH, simplicity and infinitely many twin
  primes from `Reduced`.
* `optimum_eq_inf` identifies the infimum over bandwidths after subtracting
  $N$. Under RH and simplicity, `cost_limit` gives the same limit for this
  infimum as for the diagonal. For $X\ge1$, `interior_iff` equates a
  saving independent of $T$ on arbitrarily high tests at that $X$ with
  RH, simplicity and $S/2<A_X<3S/2$. The saving can depend on $X$.
  With RH and simplicity, the open band on arbitrarily large blocks
  suffices for `Reduced` by `of_open_band`.
* `scaled_error` and `scaled_limit` keep the full bandwidth infimum, even
  when ordinates collide. Let $D_T=\sum_\gamma m_\gamma(m_\gamma-1)$
  count ordered extra pairs, with $m_\gamma$ the number of occurrences.
  At fixed $X\ge1$, unconditionally,
  $$
    \frac{\inf_{R>0}\max_{\pm} E_R(\pm u)-N-D_T}{1+D_T/N}
       \longrightarrow \frac{4}{S}|A_X-S|.
  $$
  The normalization controls the Taylor error without a bound on the
  multiplicities. This identity retains the full cost $D_T$ of the test.

**Conditional research reduction.** Open input for `joint` is `Reduced`.
For the converse under RH, both simplicity and the cofinal open band are
open inputs. The strict finite inequality only implies a weak inequality in the limit.
The Lean converse above requires the open band. Deriving `Reduced` from
RH and Dirichlet GRH remains open. This argument uses no Hardy–Littlewood
or GUE hypothesis and gives no full asymptotic or correlation law.

## 4. What the bound still costs

With fixed $X,T$, the infimum over $R>0$ of the maximum in (1) equals
$$
 \max_{\sigma=\pm1}
 \sum_{\gamma}\left(\sum_{i:\gamma_i=\gamma}e^{\sigma u_i/2}\right)^2 .
$$
Group the equal ordinates. All remaining terms are nonnegative and
tend to zero simultaneously as $R\to\infty$ in this **finite** sum.
Strict inequality for the infimum is equivalent to a finite witness.
This argument gives no monotonicity in $R$.

Assume RH for this comparison. If every zero is simple then all
groups are singletons. For fixed $X,f,b,D$, $M_i=O_{D,X}(1)$ and
$F_i\ll_f(1+\log T)^k$ by the unit-interval zero count with
multiplicities. The exponential Taylor remainders are bounded by
$\frac12\sum_i u_i^2 e^{|u_i|}=O_{X,D,f,b}((1+\log T)^{2k}/N)=o(1)$.
Hence the infimum is
$$
 N+b\,|L_{X,T}-S_D(1+I_f)|+o(1).
$$
Conversely, simplicity, the rooted correlations and the specified
prime asymptotic imply (1) by first choosing $X$ large, then $T$ large.
Thus for $S_D>0$ the estimate is as hard as their conjunction under RH.
In particular a limit theorem for the unmarked sine process would leave
the absolute collision cost and the signed arithmetic correlation open.

**A simultaneous scale.** Use the repository's
[`ActualZeroOrdinate.exists_uniform_rational_landau_rpow_bound`](Analysis/ActualUniformRationalLandau.lean)
with denominator one, $T\ge9$ and numerator $m\le3X$. Under RH the
Landau sum equals the occurrence sum by `landauSum_eq_cosh`.
`rationalLandauMain_eq_vonMangoldt_div_sqrt` gives the integer main term.
For fixed $D$, eventually every tested $m$ is in $(X,3X]$.
Multiplying the error by $2\pi\sqrt m/(T\log m)$, allowing one deleted
cosine and keeping the proper-power mask, gives
$$
 \delta:=\sup_{i,m}|c_i(m)-1_{\mathbb P}(m)|
 \ll\frac{X^3+X^2\log^2(T+3)}{T\log X}.
$$
The supremum here is restricted to those tested columns.
A telescoping product gives $\sup_i |M_i-A_X|\le
(\log X)^r r\delta(1+\delta)^{r-1}$. This tends to zero uniformly
for $T\ge X^4$, even multiplied by $(1+\log T)^k$, since
$\log^a(T+3)/T$ eventually decreases for each fixed $a$.
As $A_X\le\log^r X$, the same Taylor remainder is then
$O_{D,f,b}((1+\log T)^{2r+2k}/N)$. Consequently the full conclusions
imply (1) uniformly for all $T\ge X^4$ for sufficiently large $X$.
Even testing just $X=\lfloor T^{1/4}\rfloor$ for all large real $T$
would suffice. Use $T=X^4$ for each integer $X$ with $f=0$, then
the preceding absorption for the other probes along this same path.
The Lean equivalence uses the ordered limits of `Bound`.

## 5. What Dirichlet GRH gives at shift two

For any two real sequences set $[a,b]_X=X^{-1}\sum_{X<n\le2X}a(n)b(n+2)$.
Write $w(n)=(\log X)1_{\mathbb P}(n)$. The finite Lean theorems
`prime_corr` and `residual_exact` give, for any comparison sequence $g$,
$$
 A_X=[w-g,w-g]_X+[w,g]_X+[g,w]_X-[g,g]_X . \tag{2}
$$
The second factor is shifted even in the two diagonal-looking brackets.
`hl_iff_residual` makes the limiting reduction precise given three
comparison limits. Here is a paper proof of those three inputs for a
specific $g$ under Dirichlet GRH. It also gives quantitative precision
before replacing the varying logarithm in the main term.

Put $L=\log X,\ M=\sqrt{L\log L},\ y=e^{M/2}$ and
$$
 W=\prod_{p\le y}p,\quad V=W/\varphi(W),\quad
 a(t)=L/\log t,\quad g(m)=a(m)V1_{(m,W)=1}\quad(m>1)
$$
and $g(0)=g(1)=0$. This uses the coprimality weight of [TwinPrimorialResidual](Analysis/TwinPrimorialResidual.md)
with a varying log factor and a much larger sieve cutoff. No estimate for
primes modulo the full $W$ or approximation by an empirical projection is needed.
Define
$$
 J_X=X^{-1}\int_X^{2X} a(t)a(t+2)\,dt,\qquad
 \sigma_y=\prod_{p\le y}\frac{1-\nu_p/p}{(1-1/p)^2}.
$$
For every fixed $0<c<1/2$, each of $[w,g]_X,[g,w]_X,[g,g]_X$ equals
$$
 J_X S_{\{1,3\}}+O_c(e^{-cM}). \tag{3}
$$

**Proof.** Write $\theta(m)=(\log m)1_{\mathbb P}(m)$, so $w=a\theta$.
On any subinterval of $(X,2X]$ apply the two Bonferroni truncations
through orders $K-1,K$ with
$K=\lfloor(L/2-M)/\log y\rfloor$. The bad events are indexed by primes.
For $[g,g]$ there are $\nu_p$ forbidden classes at $p$. For $[w,g]$,
the prime $n$ exceeds $y$, so work among the nonzero classes of $n$
and exclude the $\nu_p-1$ remaining forbidden classes. For $[g,w]$ use
$n+2$ as the prime and shift the interval too. At $p=2$ no nonzero
class is removed in either mixed sum.

By the Chinese remainder theorem each intersection through order $K$
uses $q\le y^K\le\sqrt X\,e^{-M}$. In the integer case count each class
with main term interval length divided by $q$ and error $O(1)$.
For a prime position use interval length divided by $\varphi(q)$ and
error $O(\sqrt X\log^2 X)$ per reduced class by the GRH progression
estimate. Subtract the two endpoints and remove proper prime powers,
whose entire contribution is $O(\sqrt X\log^2 X)$ by counting their
bases. The distinction between strict and inclusive endpoints costs
$O(\log X)$. Thus the local excluded proportions are respectively
$\nu_p/p$ and $(\nu_p-1)/(p-1)$. Multiplication of the surviving
proportions by $V^2$ and $V$ gives the **same** $\sigma_y$, prime by prime.

For clarity, the number of progression errors summed is at most
$(K+1)(2y)^K\le\exp(L/2-M+o(M))$. The scalar gap between the
two truncated products is at most $B^K/K!$, where $B$ is the sum of
the local excluded proportions. Since $B\ll\log\log y$ and
$K\sim\sqrt{L/\log L}$, this is at most $\exp((-1/2+o(1))M)$
by $K!\ge (K/e)^K$. The elementary bounds $V\ll\log y$ and
$\sum_{p\le y}1/p\ll\log\log y$ suffice. All these estimates hold with
absolute error normalized by **$X$**, uniformly in the subinterval.
Partial summation against the bounded decreasing $a(t)a(t+2)$ now
gives the factor $J_X$. The tail of the twin product costs
$O(\sum_{m>y}m^{-2})=O(1/y)$, proving (3).

Since $J_X=1+O(1/L)$, (2) gives
$$
 A_X=J_X S_{\{1,3\}}+[w-g,w-g]_X+O_c(e^{-cM}). \tag{4}
$$
**Open.** No $o(1)$ bound for the signed correlation at the fixed
shift two has been obtained. Nonnegativity alone gives no strict saving
over the possibility of a block with no pairs.

**Averaged check.** On the same scale, for integer
$\sqrt X e^{M/2}\le H\le X$ one does have
$$
 \frac1H\sum_{j=1}^H\frac1X\sum_{X<n\le2X}
 (w-g)(n)(w-g)(n+2j)=O_c(e^{-cM}).
$$
Only odd $n$ contribute. For fixed odd $n$, on $(n,n+2H]$ the odd integers
weighted by $\theta$ have main term $2H$ by RH and error
$O(\sqrt X\log^2 X)$. For the comparison weight $V1_{(m,W)=1}$
on this odd progression, sieve the odd primes using one forbidden
class each. The main term is $HV\prod_{2<p\le y}(1-1/p)=2H$.
The previous truncation costs $O_c(He^{-cM})$, including the boundary
error $O(V(K+1)y^K)$, uniformly also for prefix intervals with error
normalized by $H$. Partial summation inserts $a(m)$, and
$X^{-1}\sum_{X<n\le2X}|w(n)-g(n)|=O(1)$ by the prime number theorem
and the same one-class sieve. This proves the signed average. Its
cancellation has no implication for the particular summand $j=1$.

**Fixed tuples.** Use the same $w,g$ at all offsets $h_d=d-1$.
The product with all $g$ and each product with a single $w$ in place
of $g$ have block mean
$$
 S_D\,X^{-1}\int_X^{2X}\prod_{d\in D}a(t+h_d)\,dt+O_{D,c}(e^{-cM}).
$$
Indeed the same forbidden classes occur, translated by the offset
of the chosen prime. At most $r$ classes are removed at a prime,
so replacing $2y$ by $ry$ in the truncation does not affect the exponent.
The primes above both $y$ and all differences of offsets have $\nu_p=r$,
giving local factors $1+O_D(p^{-2})$ and the same tail estimate.
This includes inadmissible patterns by a zero finite factor.
Expanding each $w=g+(w-g)$ leaves precisely the sum of the signed terms
with at least two $w-g$ factors beyond this main term and error.
No bound for that sum follows from the single-prime comparisons.

## 6. Mixed expansion under RH and Dirichlet GRH

For $X^4\le T<(X+1)^4$ and $D=\{1,3\}$ set $S=S_D$,
$C_X=[w-g,w-g]_X$, and let $m_i$ count the occurrences with ordinate
$\gamma_i$, including $i$. Put
$$
 D_T=\sum_i(m_i-1),\qquad
 U_T=\frac1N\sum_i m_iF_i,\qquad V_T=1+D_T/N .
$$
No equality of $m_i$ with one is assumed. Uniformly in this range, for
fixed $f,b$ and every $0<c<1/2$, we obtain the following paper estimate.
$$
 \inf_{R>0}\max_{\sigma=\pm1} E_R(\sigma u)-N
 =D_T+b\left|(S J_X+C_X)U_T-S(1+I_f)V_T\right|
     +O_{f,b,c}(e^{-cM}). \tag{5}
$$
Indeed equal ordinates have identical $M_i$ and $F_i$ by the permutation
of their labels. Section 4 gives the exact infimum over bandwidths for each
sign as $\sum_i m_i e^{\sigma u_i}$. Its constant term is $N+D_T$,
its linear term is $\sigma\sum_i m_i u_i$, and the remaining error is
bounded by $\frac12\sum_i m_i u_i^2e^{|u_i|}$. Here $m_i\ll\log T$,
$M_i\ll L^2$ and $F_i\ll_f L^k$, so this is $O_{f,b}(L^{2k+5}/N)$.
Replace $M_i$ in the linear term by $A_X$ with error
$O_{f,b}(L^{k+2}/X)$ by Section 4. Apply (4) with any $c'$ strictly
between $c$ and $1/2$, absorbing $U_T\ll_f L^{k+1}$ in the difference
of exponents. Taking the maximum proves (5).

Equation (5) shows precisely what survives this approach. The threshold
requires the **unnormalized** $D_T$ to vanish. Even if $D_T$ vanishes,
the residual $C_X$ at two and the all-order rooted statistic remain.
The ordered height limit washes out the dependence on the deletion label.
It does not establish independent marks or convergence of a coupled
KPZ field. Bulk sine statistics here have no soft-edge interpretation.

**A mixed average that does follow.** Let $M_i^{(h)}$ use the same root
and the two shifts $0,h$. For $H$ in the range of Section 5 put
$$
 J_{X,H}=\frac1{2HX}\int_X^{2X}a(t)\int_t^{t+2H}a(s)\,ds\,dt.
$$
Under RH alone,
$$
 \frac1{HN}\sum_{j=1}^H\sum_i M_i^{(2j)} F_i
       =2J_{X,H}(1+B_T)+O_{f,c}(e^{-cM}).
$$
The column bound of Section 4 applies up to $4X$ by changing the
constant, uniformly in $j$. After its use, each prime $n$ is odd, so
the inner count of prime partners is exactly $\pi(n+2H)-\pi(n)$.
By RH and partial summation it equals
$\int_n^{n+2H}ds/\log s+O(\sqrt X\log X)$ uniformly.
The outer prime sum of this decreasing integral can likewise be
replaced by integration against $dt/\log t$, with error
$O(\sqrt X\log X\cdot H/\log X)$ before normalization.
Multiplying by $L^2/(XH)$ and by $1+B_T=O_f(L^k)$ proves the estimate.
The factor two comes from the length $2H$ for $H$ even shifts.
This retains the measured $B_T$ and gives no estimate at $H=1$.

## 7. Scope and sources

**Ordinate convention (paper).** The rooted statement implies the
random-height translation version in [Arias de Reyna and Rodgers,
Conjecture 1, formula (2)](https://arxiv.org/abs/2311.13441).
For $l\ge1$ and $q\in C_c(\mathbb R^l)$ take
$f(x)=\int q(v,v+x_1,\ldots,v+x_{l-1})\,dv$, also continuous with
compact support. Signed probes follow by their positive and negative
parts. Integrating the first offset at a uniform height in $[T,2T]$
gives the rooted sum with root in $(T,2T]$ divided by $T\lambda_T$.
Restricting all labels to that block costs $O_q(\log^l T/(T\lambda_T))$,
since every affected tuple lies within $O_q(1/\log T)$ of an endpoint
and each such interval contains $O(\log T)$ labels by Riemann–von Mangoldt.
The same boundary estimate permits differencing the two prefix sums.
Changing $\lambda_{2T}$ to $\lambda_T$ costs $o(1)$ after normalization
by uniform continuity and a compact continuous majorant for both
supports, whose normalized sum stays bounded by the rooted statement.
Now $(N(2T)-N(T))/(T\lambda_T)\to1$. Translation invariance of the
determinant and the change of variables $(v,x)\mapsto(v,v+x)$ give
formula (2). This addresses all fixed correlation orders. No quantitative
shrinking-set estimate or joint law of shifted zeta values is asserted.

**Prime convention (paper).** A fixed set of integer shifts translates
to one containing zero. Translating the block endpoints changes a count
by $O_D(1)$. Summing the dyadic formula gives the cumulative leading
term $S_D x/\log^r x$ with error $o_D(x/\log^r x)$. Indeed discard
starts below $\sqrt x$, use integer endpoints at a total cost
$O_D(\log x)$, and use the summable majorant $O_D(2^{-j})$ for the
remaining normalized blocks, with fixed-block limits $S_D2^{-j}$
for $j\ge1$. Weighting primes by their logs gives the corresponding
von Mangoldt main term $S_D x$ since on a dyadic block the relative
logarithm error is $O_D(1/\log X)$ and proper powers contribute at most
$O_D(\sqrt X\log^{r+1}X)$. If the pattern is inadmissible a fixed local
obstruction leaves at most finitely many starts.

**Inputs and comparison.**

* For the progression estimate see [H. Iwaniec, ICM 2006, vol. I,
  Section 4, pp. 285–286](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.1/ICM2006.1.ocr.pdf#page=296),
  in the range $q\ll\sqrt x/\log^3 x$ with $(a,q)=1$. See also
  [E. S. Lee, Theorem 4.3 and Section 5](https://arxiv.org/abs/2301.13457)
  for the character estimate and the passage to progressions. Modulus
  one uses RH, and modulus two removes only powers of two from the
  von Mangoldt sum.
* The standing zero-location hypotheses correspond to
  [`riemannHypothesis` and `LFunction_eq_zero_re`](https://github.com/leanprover-community/riemann-hypothesis/blob/main/src/Main.lean).
  These external declarations are not imported as proofs of (1).
* [Gou, Wang and Xu, Theorem 1.2](https://arxiv.org/abs/2611.18825v1)
  assumes RH **and** a power-saving zeta ratios hypothesis
  $\mathrm{RC}_Z(\omega_Z)$ for its fixed-pair asymptotic.
  That extra hypothesis is not used here.

## 8. Lean results and remaining inputs

### The strict silent test with two prime phases and high ordinates

[TwoPrimeTailEnergy](Analysis/TwoPrimeTailEnergy.lean) uses the sum $W(d)$
of squared distances to zero of $d\log p/(2\pi)$ modulo one for $p=2,3$.
This sum vanishes precisely at $d=0$. For a finite real combination $F$ of
sines and cosines at actual zeta ordinates above any prescribed height,
weight each ordered pair with gap $d$ by $(1-W(d)F(d))^2$ and the original
exponential tilt. The identity `Fit.cost_eq` retains the full residual away
from ties. By `attained`, interpolating $1/W$ on the nonzero gaps realizes
the exact tie mass for every tilt with the same coefficients. The resulting
strict test is equivalent to `Silent.Reduced` by `TwoPrimeTail.reduced_iff`.

For $m\ge1$ and $N>m^2+3$, any fit passing both signs below $N+2$ has
$\sum_z |c_z|>m^2/8$ by `mass_needed`. At most three rows have
off-diagonal loss at least $1/2$ after removing the tilt. A coefficient
budget of at most $m^2/8$ would put each remaining label in a different
cell of an $m\times m$ partition of the torus. Thus `bounded_mass_eventually_fails` rules out every
fixed budget, even with a height-dependent choice of frequencies.

[TiltedSilentSeparation](Analysis/TiltedSilentSeparation.lean) proves
`Silent.reduced_iff_separate`. The following three statements, with witnesses
chosen separately, are jointly necessary and sufficient.

* At arbitrarily large heights the untilted two-prime cost is below $N+2$.
  By `neutral_iff` this excludes all tied labels through those heights.
* For arbitrarily large $X$, at arbitrarily large $T$ depending on $X$,
  $\sum_i\exp(u_i)<N+2$ for the silent shift $u$.
* The same holds with $-u$, allowing entirely different $X$ and $T$.
  This sign alone implies a cofinal lower rate of $S/2$ and infinitely many
  twin primes by `rate_of_lower` and `twins_of_lower`.

The sign separation uses the fact that the normalized dyadic twin count
eventually cannot jump from at most $S/2$ to at least $3S/2$ in one step.
The endpoint tests retain strict inequalities at finite height.
**Open** — the three recurrence estimates, their conjunction
`Silent.Reduced`, and the stronger full tilted bound.

### Recovering the limiting negative excess from one sampling height

[SilentPrimeTrace](Analysis/SilentPrimeTrace.lean) restricts the potential
starts to $A_X=\{X<n\le 2X:n\equiv5\pmod6\}$ for $X\ge6$. Write $a_n$
for the prime indicator of $n$, $b_n=a_{n+2}$, and $K_X$ for the number of
twin starts in $(X,2X]$. Define
$$
 F_X(t)=\sum_{n\in A_X}(a_n-b_n)\exp(it\log((n+2)/n)),\qquad
 D_X(T)=\sum_{n\in A_X}(a_n+b_n)
       -\frac{1}{N(T)}\sum_{0<\gamma\le T}|F_X(\gamma)|^2.
$$
All zero occurrences are counted. The quotients of distinct modes lie
strictly between $1/2$ and $2$ and differ from one. Hence their rational
Landau main terms vanish. `power_identity` retains the complete finite sum,
`height_error` gives an $o(T)$ residual for fixed $X$, and `deficit_exact`
identifies $D_X(T)$ with $2K_X$ minus that residual divided by $N(T)>0$.
The diagonal uses $(a_n-b_n)^2=a_n+b_n-2a_nb_n$.

[SilentPrimeTraceHeight](Analysis/SilentPrimeTraceHeight.lean) proves
`eventually_recover`, the unconditional bound $|D_X(X^5)-2K_X|\le3/16$
for all sufficiently large $X$, using the uniform rational Landau error
and the horizontal displacement bound. In
[SilentLowerPassage](Analysis/SilentLowerPassage.lean), `traceCount_exact`
recovers $K_X$ by rounding $D_X(X^5)/2$. This is a recovery identity with
no lower bound on the recovered integer.

For each fixed $X\ge1$, `Silent.lower_limit` gives
$\sum_i\exp(-u_i)-N\to 4-4r_X/S$, where $r_X=K_X\log^2 X/X$.
`relaxed_lower` proves eventual passage with any fixed allowance $b>4$.
`lower_iff_trace` characterizes cofinal passage with allowance $2$.
Cofinally in $X$, the recovered rate must exceed $S/2$, or it must equal
$S/2$ with the moment excess strictly exceeding
$(S/4)\sum_i(\exp(-u_i)-1+u_i)$ at arbitrarily large heights.
`trace_bracket` gives sufficient and necessary comparisons before rounding.
**Open** — establishing this cofinal alternative, hence `Silent.LowerTest`
cofinally, without an estimate for prime pairs.

### Silent criterion for infinitude alone

[SilentOnePair](Analysis/SilentOnePair.lean) puts
$d_X=4\log^2 X/(SX)$ and $E_X(T)=\sum_i\exp(-u_i)-N(T)$.
The limit is $4-d_X K_X$. For any $0<\delta_X<d_X$ chosen before
taking the height limit, `one_pair` shows that for all sufficiently large
$T$ the strict test $E_X(T)<4-\delta_X$ holds exactly when $K_X>0$.
In particular `Silent.twins_iff_reciprocal` gives
$$
 \mathrm{Twins}\quad\Longleftrightarrow\quad
 \exists^\infty X\in\mathbb N,\quad
 E_X(T)<4-1/X\text{ at arbitrarily large heights }T.
$$
Here $X$ is fixed before $T$ varies. The margin $1/X$ eventually lies
inside the gap. Allowances above four also pass on empty blocks.

[SilentDyadicTrace](Analysis/SilentDyadicTrace.lean) uses the unequal
endpoint indicators to bound the signed error. The two endpoint classes
are disjoint modulo six, and the only possible extra endpoint is $2X+1$.
The ordinary prime number theorem and the ordinate bound give `error_log`,
$$
 |D_X(X^5)-2K_X|\le \frac{3}{X^2}
 \left(\sum_{n\in A_X}|a_n-b_n|\right)^2
 \le \frac{27}{\log^2 X}
$$
for all sufficiently large $X$. Write $D_j^*=D_{2^j}(2^{5j})$.
The error series is absolutely summable. By `sum_exact` and
`cumulative_error`, the difference
$\sum_{j<J}D_j^*-2\sum_{j<J}K_{2^j}$ tends to a finite constant.
`twins_iff_divergence` proves that infinitude is equivalent to the
unrounded signed partial sums tending to $+\infty$.

**Open** — forcing the drop $1/X$ cofinally or, equivalently, proving
divergence of the signed sums. These are conditional research reductions.
The error estimate uses no prime-pair conjecture.

### Actual consecutive prime gaps in the Pareto space

[ParetoRHPrimeGap](Analysis/ParetoRHPrimeGap.lean) uses the
[normalized residue Hilbert vectors](RH/ParetoNormalizedResidueHilbert.lean)
and the [actual prime enumeration](NumberTheory/PrimeGapProviders.lean).
Let $p=p_i>2$ and write $\Delta_j n$ for the first difference at $n$
of the physical sequence of the $j$th vector. Then
$$
 p_{i+1}=\min\{q\in(p,2p]\cap\mathbb N:
  \Delta_j q=\Delta_j p\text{ for every }2\le j\le\sqrt{2p}\}.
$$
Indeed $\Delta_j n=1/j-1_{j\mid n}$, and every composite in the
window has a divisor in this range. Bertrand gives nonemptiness.
See `next_prime_from_atoms` and `gap_two_atoms`.

Let $G_X$ count gaps $p_{i+1}-p_i=2$ with $X<p_i\le2X$.
There is no cutoff on the right endpoint. Let $S(X)$ denote
[Pareto arrival energy](Analysis/ParetoTwinArrival.md), defined by
the four-row rank test in `ParetoTwin.Full`. Each sufficiently large
twin contributes exactly one. Applying `subset_cap` only to the remaining
starts gives, for $K\ge1$ and $X\ge\max(8192,K(4^K+8192K)^2)$,
$$
0\le S(X)-G_X\le20/K.
$$
In particular $S(X)-G_X\to0$ in **absolute** units even on blocks
containing twins, and $K=21$ gives $\lfloor S(X)\rfloor=G_X$.

Under RH, for all sufficiently large integers $X$, every $T\ge X^4$,
and every real deleted height $z$, `count_from_ordinates_RH` gives
$$
\left\lfloor \frac{X M_{\{1,3\}}(X,T,z)}{(\log X)^2}+\frac12\right\rfloor
  =G_X=\lfloor S(X)\rfloor .
$$
The proof keeps the denominator $\log X$ in the column error and uses
$X^3\log^2(T+3)\le T$ eventually in this range. Thus the error is
strictly below half a pair. `cofinal_gap_iff` identifies positive cofinal
energy with unbounded indices of actual gaps of length two. In particular, `positive_iff_quartic` only needs one sequence $z_X$.
Positive cofinal Pareto energy is equivalent, under RH, to the strict
test $M_{\{1,3\}}(X,X^4,z_X)>(\log X)^2/(2X)$ for unbounded integers $X$.
The theorem `bound_iff_pareto` replaces Hardy–Littlewood in the ordered
equivalence with $(\log X)^2 S(X)/X\to S_{\{1,3\}}$. The
fixed-modulus Riesz input in `pareto_riesz_iff` gives another equivalent
test. None of these equalities gives the required positive lower bound.

### Pareto arrival and inverse Fourier coefficients

Write $T_n$ for the first full rank in the four-row test and set $a_n=T_n/n$
on odd $n\ge7$, with $a_n=0$ elsewhere. For finite $I\subset[7,\infty)$
let $A_I(t)=\sum_{n\in I}a_ne^{2\pi int}$. Let $F_I$ be the unit-weight
[screened Pareto cross integral](Analysis/ParetoFourierTwins.lean)
for any admissible screen and coefficients. Integrals use Haar probability
measure on the unit circle.

* [ParetoSummableNoise](Analysis/ParetoSummableNoise.lean) proves
  `arrival_eq_iff` and `summable_offTwin`. The first gives $T_n=n$ exactly
  at twin starts for odd $n\ge7$. On other odd starts the part with
  $T_n^3\le8192n$ costs at most $8192n^{-4/3}$. Otherwise an endpoint
  is $pq$, where $p=T_n\le q$ are primes. A composite cofactor would
  force $p^3\le n+2$. Each pair $p,q$ costs at most $8/q^2$ for both
  possible endpoints together. Chebyshev bounds the resulting sum by
  a constant times $\sum_{q\ {\rm prime}}1/(q\log q)<\infty$.
* [ParetoFourierArrival](Analysis/ParetoFourierArrival.lean) proves
  `inverse_arrival_iff`, `inverse_error`, `exact_error` and `energy_identity`.
  Put $b_n=1_{\mathbb P}(n)1_{\mathbb P}(n+2)$. On $I$ the Fourier
  coefficient of $F_I$ is $b_n$, while the coefficient of $A_I$ equals
  one exactly when $b_n=1$. In particular,

  $$
    \int |A_I|^2=\#\{n\in I:b_n=1\}+\int|A_I-F_I|^2,\qquad
    \int|A_I-F_I|^2=\sum_{n\in I:b_n=0}a_n^2.
  $$

  The last term tends to zero uniformly for **every finite subset of
  the tail** and all admissible screens (`uniform_tail`). These results
  are unconditional. `fourier_gap_RH` identifies the dyadic screened
  integral and the floor of the arrival integral with the rounded
  RH ordinate count above.
* `infinite_iff_unbounded` reduces infinitely many consecutive gaps of
  length two to unboundedness of $\int|A_{[7,N)}|^2$. The arrival
  coefficients use only the original ordered Pareto rows. A proof of
  unboundedness from RH and Dirichlet GRH remains open.
* [ParetoFiberSieve](Analysis/ParetoFiberSieve.lean) proves
  `fiber_sieve` for both orientations of the least endpoint divisor.
  `fiber_log_bound` gives $(\log R)^2p|F_p|\le49536 X$ when
  $X\ge7$, $2\le R<p\le\sqrt{3X}$, $p$ prime, $R^8\le X$ and $\log R\ge1$.
* [ParetoCubicNoise](Analysis/ParetoCubicNoise.lean) proves
  `sieve_level`, `sieve_threshold`, `uniform_fiber` and `cubic_gap`.
  For $A=64000000$, $C=200 A\log 4$, eventually
  $0\le S(X)-G_X\le C/(\log X)^3$. The
  [parameter choices](Analysis/ParetoTwinArrival.md#2-a-sharper-estimate-for-the-entire-non-twin-contribution)
  apply to integer blocks including all genuine twins.
* [ParetoFourierTail](Analysis/ParetoFourierTail.lean) proves
  `dyadic_fourier_rate`, `finite_tail_rate`, `tsum_tail_rate` and
  `uniform_tail_rate`. For all finite $I\subset(X,\infty)$ the squared
  error is at most $4C/((\log 2)(\log X)^2)$ eventually, uniformly in
  admissible screens. These upper bounds are unconditional.
* `cubic_detector` detects a gap-two start exactly by
  $(\log X)^3\int |A_{(X,2X]}|^2>C$ for large $X$.
  `infinite_iff_cubic` identifies infinitely many twins with cofinal
  unboundedness of this scaled integral. `cubic_iff_quartic` uses RH
  and `cubic_iff_riesz` uses progression GRH for the two comparisons.
  **Open** — derive the strict lower bound independently under RH and GRH.

### Section 4

* `TiltedPrimeOrdinate.diagonal_thresholds` in
  [TiltedScale](Analysis/TiltedScale.lean) gives strictly increasing integer
  cutoffs for every fixed-block constraint on its full integer tail
  (PO-01 paper-258). It requires only divergence of the height budget.

* [TiltedBandwidth](Analysis/TiltedBandwidth.lean) proves
  `tieMass_grouped`, `common_band_inf`, `common_band_iff` and
  `common_band_exact`. It also proves `common_band_iff_separate` and
  `bound_iff_separate_bands`: strict witnesses for the two signs at possibly
  different positive bandwidths synchronize inside the same ordered
  eventually-`X`, eventually-`T` quantifiers. Both signs share a single bandwidth. All occurrence
  labels remain, including ties. Strict inequality is essential.
* [TiltedRateCentered](Analysis/TiltedRateCentered.lean) proves
  `rate_centered_l2`, the finite collision-weighted Minkowski bound from
  PO-01 paper-204. It uses nonnegative weights and a positive normalizer.
  The actual dyadic rate discrepancy and rooted response variance remain open.
  The same module proves `rate_fluctuation_le` (PO-01 paper-228), the
  weighted second-moment bound for a uniform error in the marks, without
  assumptions on the actual prime or zero laws.
* [TiltedColumn](Analysis/TiltedColumn.lean) proves `column_budget_RH`,
  `signal_budget_RH` and `budget_polynomial` for arbitrary deleted heights.
  [TiltedScale](Analysis/TiltedScale.lean) proves `simultaneous_signal_RH`
  for every fixed tuple and nonnegative integer $k$, uniformly over
  $T\ge X^4$ with weight $(1+\log T)^k$.
* [TiltedConverse](Analysis/TiltedConverse.lean) bounds each rooted response
  by a constant times $(\log T)^k$ using the local zero count. It proves
  the converse for the ordered test. Under RH and for positive $S_D$,
  **Bound D is equivalent to global simplicity, all rooted GUE probes and
  Hardy–Littlewood for D jointly**. See `bound_iff_conclusions` and
  `twin_bound_iff`. The equivalence supplies no independent proof of
  any of its three targets.

### Section 5

* [TiltedPrimorial](Analysis/TiltedPrimorial.lean) defines $W,V,a,g,J_X$
  and the signed residual. `J_bounds` and `J_limit` treat the varying
  logarithm. `Comparison c` is the three-error version of (3).
  `expansion` gives (4) with three times the input constant.
  `hl_iff` and `twins_of_margin` separate full cancellation from the
  one-sided margin sufficient for infinitely many pairs.
* [TiltedSieve](Analysis/TiltedSieve.lean) proves a weighted finite sieve
  for arbitrary events with values in $[0,1]$. If every intersection of
  size $m\le K$ has absolute error at most $eR^m$, the error for the
  surviving rows is at most
  $e(1+R|P|)^K+N(\sum_{p\in P}d_p)^K/K!$, including the empty intersection.
  Here $N$ denotes the comparison mass.
* [TiltedBrackets](Analysis/TiltedBrackets.lean) specializes this estimate
  to the two orientations of the mixed term and the all-sieved term.
  `main_common` identifies their finite main term $J_X\sigma_y$.
  `comparison_of_intersections` makes the two outstanding estimates explicit
  in its arguments. The first bounds the individual weighted
  intersections. The second controls the progression error budget, the
  factorial remainder and the tail of the Euler product. The proof from
  Dirichlet GRH of the requisite progression bounds and the analytic choice
  of truncation parameters remain to be formalized.
* [ParetoTiltedPrime](Analysis/ParetoTiltedPrime.lean) proves
  `gain_rate`. For any trial coefficients and screen $R\le X$,
  the difference of the Pareto Fourier powers at a half turn and zero,
  times $(\log X)^2/(4X)$, is exactly $A_X$. `gain_detector`
  identifies this with the properly masked detector in the
  [proper-power catalog](THEOREM_CATALOG_TWIN_POWER_TRANSFER_20261222.md).
  Positivity on unbounded blocks is equivalent to twins. The linked
  first Riesz progression comparison is separate from the unsmoothed
  estimates for the moving sieve.

### Sections 6 and 7

* [TiltedMixedExpansion](Analysis/TiltedMixedExpansion.lean) proves the
  finite two-sign enclosure. Put $Q=\frac12\sum_i m_i u_i^2e^{|u_i|}$.
  With $\eta$ the uniform mark error and $\epsilon$ the error in (4), the
  absolute error in the displayed main expression of (5) is at most
  $Q+b(\eta+\epsilon)U_T$. This works even before using equality of marks
  on tied labels. `mixed_error_RH` inserts the actual RH column bound
  and the error from `Comparison c`. The final uniform exponential
  rate and the two averaged-shift estimates still require analytic work.
* [TiltedTuplePowers](Analysis/TiltedTuplePowers.lean) proves a raw
  proper-power error $O_D(\sqrt X\log^{r-1}X)$ for nonempty fixed tuples.
  `weighted_of_hl` transfers the assumed dyadic asymptotic to the
  von Mangoldt product. [TiltedCumulative](Analysis/TiltedCumulative.lean)
  proves the cumulative von Mangoldt limit at every integer endpoint,
  including the odd-endpoint correction.

* [BlockWheelCentering](Analysis/BlockWheelCentering.lean) proves the exact
  finite identities `weighted_centered_sum` and `weighted_cells_centered_sum`
  for PO-05 paper-295. If each cell has normalization
  $\sum_i w_i g_i=m\sum_i w_i$, its weighted centered sum against an
  arbitrary cell-constant coefficient is zero. In the block-wheel expansion,
  take the coefficient to be the product of the other cell means; all
  singleton terms vanish exactly, also with cardinality weights. No RH or
  GRH, positivity, or nonzero total weight is needed for these identities.
  Higher centered products remain signed and their cancellation is open.

The random-height translation argument, general shift translations,
the unweighted cumulative convention, and the higher-pattern comparison
are still paper arguments. The fixed-shift signed cancellation is open
even granting (3). No result above establishes a positive Pareto gain
on unbounded blocks or proves (1) from RH and Dirichlet GRH.

* `BlockWheelCentering.block_calibration_identity` and
  `block_calibration_bound` specialize the existing finite Abel identity
  to PO-05 paper-398 with signed block errors, including the last boundary.
  The sharp $B u(0)$ bound requires bounded signed prefixes, nonnegative
  terminal weight and decreasing weights; no RH or GRH for this algebra.
  Mixed higher centered interactions and analytic prefix estimates remain open.

* `BlockWheelCentering.weighted_refinement_defect` is the exact signed
  finite nested-refinement identity (PO-05 paper-483). It cancels all
  singleton terms using their weighted tower normalization, retaining
  every subset of size at least two. No positivity, RH or GRH is used.
  The arithmetic mixed interactions and Bound D are still open.

* [MovingWheelCharacterBudget](Analysis/MovingWheelCharacterBudget.lean)
  gives the finite signed nonprincipal complement numerator and its
  local norm budget (PO-05 paper-261). Given excluded units E, a finite
  group of units s, and a character set t with |t|=|s|, the statement
  `normalized_budget` assumes a distinguished principal label, unit
  norm bound and zero total for nonprincipal columns. The normalized
  good-set numerator norms sum to at most 1+|E|. This finite bound
  does not establish the actual GRH prime-character estimate, CRT
  instantiation or cancellation of higher-order prime interactions.

* `BlockWheelCentering.rank_prefix_defect` (PO-05 paper-1224) gives the
  exact signed scalar rank-prefix discrepancy from two scaled count and
  two scaled weighted-sum equations. The total count is nonzero. The
  CRT and GRH calibration, rank Fourier bounds, signed high interactions,
  and Bound D remain separate obligations.

* `BlockWheelCentering.rank_alignment_defect` (PO-05 paper-1307) gives
  the exact signed rank-to-physical alignment discrepancy from two
  scaled count equations, with nonzero scale and total count. The
  arithmetic count inputs, physical Fourier transfer, signed high
  interactions, and Bound D remain separate obligations.

* `BlockWheelCentering.refined_mean_defect` (PO-05 paper-1389)
  gives the cross-multiplied signed discrepancy between parent and
  refined cell means from four scalar calibration equalities.
  No nonzero denominator, analytic prime law or Bound D is assumed.

### Fixed calibration for the two-prime test (31 December 2026)

[FixedCalibration](Analysis/TiltedFixedCalibration.lean) addresses (B) and (P)
on page 9 of *Tilted Energy and the Five Goals* (revised edition).

* **Unconditional.** For fixed $D$ and $X\ge1$, `quotient_uniform` makes
  the ratio of the marked moment to one plus the observed rooted mass
  converge to the actual rate uniformly over all probes, even when
  the probe varies with height.
* **Unconditional.** In the block $(2,4]$ only 3 is prime.
  `calibration` and `calibrated_iff` recover the rooted limit for any one
  probe exactly from convergence of its marked moment in this fixed block
  to $(\log 2)(1+I_p)/2$. No uniform tuple bound is assumed.
* **Unconditional.** At any height and above any prescribed tail cutoff,
  `fit_minimum` gives one minimizer simultaneously for all patterns, blocks
  and probes. The minimum score is the number of ordered off-diagonal ties
  plus the absolute silent moment error and the absolute fixed-block probe
  error. By `score_lt_iff`, strict passage at tolerance at most two requires
  injectivity and combined moment error below the tolerance.
* **Conditional research reduction.** `covers_iff` identifies the pair
  of coverage conditions with `OneSign.Criterion`. `bound_of_covers`
  recovers full Tilt. Conversely `uniform_fits` chooses a single fit
  per height before all tests and gives eventual passage in both variables.

**Open.** For every fixed anchored pattern, probe and positive tolerance,
show that each sufficiently large block has arbitrarily late passing
heights, and each sufficiently late height admits some passing block.
Finite interpolation alone supplies neither estimate.

### One block per height (31 December 2026)

[FixedCalibration](Analysis/TiltedFixedCalibration.lean) now also treats a
common sequence of height intervals for all anchored patterns and probes.

* **Unconditional.** `clock_exists` constructs strictly increasing endpoints
  $t_X\ge X$ from finite recovery alone. For each fixed $D$, the normalized
  marked moment approaches the actual block rate uniformly over all probes
  and all heights $T\ge t_X$ as $X$ grows. The construction enforces error
  below $1/(X+1)$ for every $D\subseteq\{0,\ldots,X-1\}$ when $X\ge1$.
  `Clock.window` covers each late height with a half-open interval.
* **Equivalence.** For any such clock and any tail cutoff, `window_iff`
  identifies `Covers` with `WindowTest`. Only block $X$ is tested throughout
  $[t_X,t_{X+1})$. The left endpoint controls the block error. The block
  assigned to each later height controls ties and the fixed probe error.
* **Open.** Prove eventual passage throughout the intervals for every fixed
  pattern, probe and positive tolerance. Clock existence does not give this
  estimate. With it, `bound_of_covers` applies.

### Optimal scores throughout the height intervals (31 December 2026)

[FixedCalibration](Analysis/TiltedFixedCalibration.lean) estimates the
minimum for the actual ordinate copies, retaining multiplicities.

* **Exact.** `signed_minimum` displays both signed recovery remainders
  inside their respective absolute values. The fit uses the actual
  ordinate tail and the phases at 2 and 3. It minimizes simultaneously
  for all blocks, patterns and probes.
* **Unconditional estimate.** Write $c=(\log 2)/2$, let $C$ count ordered
  off-diagonal ties and set $A=|r_D(X)-\mathfrak S_D|+c|B_p(T)-I_p|$.
  For each clock, fixed pattern and $\eta>0$, `minimum_profile` proves
  $|\min_f \mathrm{score}-(C+A)|\le\eta(1+c(1+|I_p|)+A)$
  for every sufficiently large block, every height above its lower
  endpoint, every tail cutoff and every probe. No bound on $B_p$ is assumed.
* **Unconditional silent case.** For the singleton and locally obstructed
  positive patterns, `silent_profile` puts the minimum in $[C,C+\varepsilon)$
  uniformly above the lower endpoint of each sufficiently large block.
* **Open.** Removing the tie term requires global injectivity. General
  patterns and probes also require control of both terms in $A$.

### Closed tests and the singleton threshold (30 December 2026)

[The Lean module](Analysis/TiltedWeakSingleton.lean) formalizes joint notebook
note 12 in `TiltedPrimeOrdinate.Weak`. This is a **conditional research reduction**.

* `collision_lower` keeps the two ordered terms of a tied pair. The sharp
  singleton test with $b=1$ and $c<1/2$ forces RH and simplicity by
  `sharp_critical_simple`. The proof uses uniform recovery at fixed $X$ and
  the integer obstruction `no_rounding`.
* `hl_of_test` uses just the silent test for one fixed pattern.
  `gue_of_tests` uses all singleton probes to recover rooted correlations.
* `criterion_iff_full` gives equivalence to full Tilt for every fixed
  $C\ge 2$ and $0\le c<1/2$. `five_goals_iff` adds the separate cyclotomic
  condition. With RH, Dirichlet GRH and rooted GUE assumed, `under_background`
  identifies the remaining conclusions as simplicity and the fixed-pattern laws.
* `exists_criterion_iff_five_goals` formalizes the choice of constants on
  page 4 of *Tilt and Cyclotomic Lines*. One pair of constants works for
  the whole family. The collision test allows $N(T)+2+c\log X/X$ at
  arbitrarily large heights for each sufficiently large integer $X$.
  The forward proof uses the three tests separately. The reverse proof
  takes $C=2$ and $c=0$.

**Open** — the sharp singleton estimate, the general silent estimates, the
singleton probe estimates and the cyclotomic lines. None is assumed proved.

### Individual one-sign tests (31 December 2026)

[The arithmetic lemmas](Analysis/TiltedOneSignArithmetic.lean) and
[the signed tests](Analysis/TiltedOneSign.lean) use the namespace
`TiltedPrimeOrdinate.OneSign`. The equivalences below are unconditional.
Their use to prove the full tilted bound is a **conditional research reduction**.

* `singleton_rate` proves that the normalized count on $(X,2X]$ tends to one.
  `singleton_ne` proves that it never equals one for any positive integer $X$.
  Equality with count $m$ would give $e^X=X^m$, excluded by the one-root
  Lindemann approximation. Thus even an arbitrarily sparse choice of blocks
  retains a nonzero discrepancy at every fixed block.
* `tie_budget` shows that a repeated pair permits a signed moment error at
  most the sum of the two absolute marks. Both marks vanish at fixed block.
  `silent_probe_tail_iff` identifies the silent singleton passage condition
  on the ordered tails with injectivity of the labelled ordinates.
* `probe_iff` characterizes each individual probe by RH, simplicity and the
  rooted limit for that probe alone. In particular, `silent_probe_iff` and
  `singleton_blocks_iff` each characterize RH and simplicity.
  `probes_iff_singleton` identifies the whole probe family with `Bound {1}`.
* `discrepancy_often` compares a block with a large prime power of that
  block. For a nonempty pattern with positive singular series, `blocks_iff`
  characterizes its block test by RH, simplicity and its own count asymptotic.
  No rooted correlation limit enters this equivalence.
* `hl_obstructed` gives the prime-count limit for locally obstructed positive
  patterns. By `reduced_iff_full`, it suffices to test all singleton probes
  and the blocks of admissible anchored patterns of size at least two.
  `twin_bound_iff_split` specializes the separation to offsets $1,3$.

**Open** — passage for every probe and for every admissible block pattern, the resulting
`Bound`, and the separate cyclotomic condition. The equivalences do not establish their
open sides.

## Positive quadrature and the two-prime silent test

[ActualZeroCosineQuadrature](Analysis/ActualZeroCosineQuadrature.lean)
proves `flat_quadrature` unconditionally. Fix a cutoff $H$, a finite set of
nonnegative frequencies containing zero and a tolerance $ε>0$. At every
sufficiently large $U$ the actual zeros in $(H,U]$ have positive relative
multipliers within $ε$ of one. The resulting weights, based on multiplicity
divided by $N(U)$, sum to one and annihilate every selected nonconstant
cosine. The proof uses fixed-frequency cancellation and a finite Gram inverse.

[TwoPrimeMellinReadout](Analysis/TwoPrimeMellinReadout.lean) works in
`TwoPrimeTail`. Let $w$ be the sum of the squared phase distances at 2 and 3.
At fixed target height $T$ let $m_t$ count labels with ordinate $t$.

* `readout_split` gives the exact energy $E=\sum_t m_t^2+R$ for every
  normalized test. The remainder $R$ is the sum of the squares over unequal
  ordinates. By `flat_attained` the positive quadrature makes $R=0$.
* For ordinary multiplicity weights the two Mellin arguments are
  $2+w/(1+w)$ and $3-w/(1+w)$. An unequal pair gives two numbers strictly
  between consecutive integers. At equality the scaled Landau readings
  sum in the limit to $\log 2+\log 3$. Normalizing by the value at $w=0$,
  `readout_limit` and `readout_floor` show that $E(T,U)$ tends to
  $\sum_t m_t^2$ and eventually has precisely that integer part.
* `pass_iff_readout` identifies the original silent passage test on the
  ordered tails, with sampling height $U$ chosen last. `silent_iff_readout`
  gives the equivalent cofinal condition even if a lower cutoff for $U$
  is prescribed as a function of $T$.

**Open** — establishing $E(T,U)<N(T)+2$ at arbitrarily large $T$ with
positive normalizer. A double ordinate adds two ordered pairs to
$\sum_t m_t^2-N(T)$. The implication `rh_simple_of_readout` is a
**conditional research reduction** requiring the strict estimate. Neither
this estimate nor `OneSign.Probes silent` is proved here.

## Finite sampling for the strict two-prime readout

[TwoPrimeMesh](Analysis/TwoPrimeMesh.lean) uses the principal character
modulo six. The Mellin series on $\Re s>1$ is over integers coprime to
six. Its continuation $F(s)=(1-2^{-s})(1-3^{-s})\zeta(s)$ has the same
orders as zeta in the open strip by `euler23` and `orders`.

Take $K=\{z:|z|\le T,\ 1/2\le\Re z\le b\}$ with $b<1$.
For each fixed $A>0$, `Escapes k K` asks for arbitrarily small $h>0$
and a finite $h$-net in $K$ on which every center $z$ satisfies

$$|F(z+h)|>A h(\Re z-1/2+h)^k.$$

* **Unconditional.** `escapes_iff` characterizes precisely the boxes in
  which all zeta zeros are on the line with order at most $k$.
  `blocks_all_nets` gives failure for every sufficiently fine net when
  there is an exception. `uniform_pass` proves the converse uniformly
  over the centers. `finite_exponent` gives some finite $k$ on each
  bounded critical segment.
* **Unconditional equivalence.** At $k=1$, `strip_iff_silent` and
  `strip_iff_readout` identify `StripTest` with the silent probe and with
  cofinal strict passage for the two-prime energy.
* **Conditional research reduction.** With `ArithmeticKPZ.FieldLines`
  as an explicit ERH input, `finite_strip_exponent` gives some finite $k$
  on each box. By `line_iff_readout` it suffices to test $b=1/2$ at
  $k=1$, so the required threshold becomes $A h^2$.

**Open** — passage at exponent one on all boxes. The line-only route
also needs the field hypothesis and the estimate on all bounded critical
segments. Neither cofinal strict passage nor simplicity is established.

## Signed contour criterion on the critical line

[TwoPrimeContour](Analysis/TwoPrimeContour.lean) uses the same level-six
$F$ as [TwoPrimeMesh](Analysis/TwoPrimeMesh.lean). For $0<h<1/12$ the
two Cauchy samples on $|w-z|=1/4$ give the contrast

$$\Delta(z,h)=3|F(z+2h)|^2-|F(z+3h)|^2.$$

* **Unconditional.** On $J_R=\{z: \Re z=1/2, |z|\le R\}$, for all
  sufficiently small $h>0$, `locate` places every failure $\Delta\le0$
  within $|z-\rho|^2<(10m-9)h^2$ of a zeta zero on $J_R$ of order
  $m\ge2$. At any such zero, `detect` gives $\Delta<0$ at every line
  center within $h$ for all sufficiently small $h$.
* **Unconditional equivalence.** `signed_iff` identifies positivity on
  arbitrarily fine finite covering nets with the Note 1003 estimate
  $|F(z+h)|>Ah^2$ for every $A>0$ on such nets, segment by segment.
* **Conditional research reduction.** Requiring `Signed R` for every $R$
  is equivalent to simplicity under RH (`signed_iff_simple`), to
  `OneSign.Probes silent` under Dirichlet GRH (`signed_iff_silent_grh`),
  and to cofinal strict passage above any prescribed sampling cutoff
  under `ArithmeticKPZ.FieldLines` (`signed_iff_readout`).

**Open** — the positive sign on covering nets for every segment, and
therefore the requested mesh estimate and global simplicity.

## Signed contour sampling on right half-strip boxes

[TwoPrimeContour](Analysis/TwoPrimeContour.lean) uses $d=\Re z-1/2$.
The radius $(1-\Re z)/2$ keeps the contour away from the pole.
By `strip_cauchy`, for sufficiently small $h>0$ on a fixed box,
the signed expression is

$$4(d+3h)^2 |F(z+2h)|^2-3(d+2h)^2 |F(z+3h)|^2.$$

* **Unconditional.** `stripContrast_line` gives exactly $12h^2\Delta(z,h)$
  when $d=0$. If a box contains a zero to the right of the line or a
  multiple zero on the line, `strip_detect` gives strict negativity
  at every center of the box within $h/4$ of that zero for all sufficiently
  small $h$. Conversely `strip_locate` places every nonpositive center
  within $(24m+2)h$ of such a zero of multiplicity $m$ for all sufficiently
  small $h$. In the absence of such zeros, `strip_uniform` gives strict
  positivity on the whole box for all sufficiently small $h$.
* **Unconditional equivalence.** `signedBox_iff` identifies nonnegativity
  on arbitrarily fine finite $h/4$-nets with the exponent-one escape
  condition. `signedStrip_iff_readout` identifies the test on every box
  with cofinal strict passage at the two-prime energy threshold. This
  strip version needs no prior zero-location hypothesis.

## Simultaneous fits for all prefixes of a clock window

[TiltedWindowRigidity](Analysis/TiltedWindowRigidity.lean) works with the
actual ordinate copies and the two phases at $2$ and $3$.

* **Unconditional.** `TwoPrimeTail.prefix_minimum` attains tie mass with a
  single fit for all heights $T\le B$ and all tilts. `window_minimum`
  gives the exact minimum for every pattern and probe throughout a block.
  By `window_iff_common`, one fit per block above any prescribed sequence
  of cutoffs suffices for the window criterion, even for arbitrary endpoints.
* **Unconditional.** `score_difference` cancels the entire cost against
  the silent singleton with the same fit. For a recovery clock the resulting
  difference is eventually greater than $-\varepsilon$, uniformly in every
  pattern, probe and $T\ge t_X$ (`relative_lower`). A failure of the
  signed strip condition forces every sufficiently late score to be at least
  $2$ (`failure_floor`).
* **Unconditional equivalences.** For a recovery clock, `window_iff_signed`
  splits the window test into `SignedStrip` and `RelativeUpper`.
  By `relative_iff_limits` the second condition alone is equivalent to
  rooted GUE and the fixed anchored Hardy–Littlewood limits.

**Open.** Establish the finite-net sign on every box and the upper
relative estimate on every sufficiently late window for each fixed test.
Interpolation supplies the minimizers. The two analytic estimates and
full Tilt remain unproved.

## Negative area and exact recovery from a clock

[TwoPrimeContourArea](Analysis/TwoPrimeContourArea.lean) uses the signed
contrast for the zeta function with Euler factors at $2$ and $3$ removed.
Write $E_h$ for the part of the box $\|z\|\le R$, $1/2\le\Re z\le b$
where the contrast is strictly negative.

* **Unconditional.** For $b<1$ and $R\le 22.472$, `signedBox_initial` and
  `strip_initial` give the sign on every sufficiently fine scale. Since
  the squared real coordinate is at least $1/4$,
  the certified ordinate bound $22.467$ suffices.
* **Unconditional.** For fixed $R$ and each $b<1$, `negative_area_upper`
  gives $|E_h|\le C_R h^2$ for all sufficiently small $h>0$. The proof
  sums $\pi(24m_s+2)^2$ over actual zero centers in a bounded height
  interval. By `negative_area_lower`, a multiple critical zero or a zero
  to the right with strict radial and right margins forces a whole disk
  of radius $h/8$ into $E_h$ at all sufficiently small scales.
* **Unconditional equivalence.** By `signedStrip_iff_area`, the missing
  sign is equivalent to $|E_h|<\pi h^2/64$ at arbitrarily small positive
  scales for every $R$ and $1/2<b<1$.

[TiltedClockRecovery](Analysis/TiltedClockRecovery.lean) starts from any
recovery clock and the actual multiplicity-labelled ordinate moments.

* **Unconditional.** `Clock.refine_finite` allows any prescribed finite
  family of patterns and positive precisions in each block. On a suitable
  refinement, `count_threshold` and `Clock.counts_and_obstructions` recover
  exact counts from one normalized reading at any later height with any
  probe. For $X\ge 2$, $0\notin D$ and $|D|\le X$, local obstruction yields
  zero rate by [`OneSign.obstructed_rate_zero`](Analysis/TiltedOneSignArithmetic.lean)
  and strictly smaller error than the singleton for the same probe.
  `Clock.twin_threshold` tests for a twin start by strict passage above
  $\log^2(X)/(2X)$. It gives no assertion of passage.
* **Unconditional.** `Clock.moving_pair` exhibits, after refinement, an
  admissible pair depending on each sufficiently large $X$ whose excess
  over the silent singleton is greater than half the twin singular series
  at every later height for every probe. The fixed-pattern quantifier in
  `RelativeUpper` is essential.
* **Unconditional equivalences.** By `amplify` and `gue_iff_unit_cap`, rooted
  GUE is equivalent to eventual absolute value below one for each centered
  probe at the fixed block $(2,4]$. By `relative_iff_endpoint`, this cap
  together with convergence of the silent moments at $T=t_X$ to the singular
  series for each fixed admissible nonsingleton pattern containing $1$ and
  excluding $0$ is equivalent to `RelativeUpper t` for a recovery clock.

**Open.** The strict area threshold on general boxes, the centered probe
bound, and the admissible nonsingleton limits remain to be proved. Neither
full Tilt nor any of these three assertions is assumed in the estimates.
