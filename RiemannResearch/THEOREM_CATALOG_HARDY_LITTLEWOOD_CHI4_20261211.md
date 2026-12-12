# Hardy–Littlewood and conductor-four signed arithmetic

## Scope

This supplement records exact finite arithmetic and analytic implications for the
Hardy–Littlewood / chi-four notes. The character is Mathlib's canonical
`ZMod.χ₄`, embedded in the reals. The application module proves that its complex
embedding is exactly the defining expression of the existing
`ModFourTrial.chiFour`, so the arithmetic sums use the
same character as the existing Dirichlet L-function.

The conditional theorem now reaches GRH for Dirichlet beta. A one-sided
signed prime-pair bound remains open. No unconditional GRH, GUE limit or
Hardy–Littlewood correlation asymptotic is claimed.

See [Signed prime pairs and the zeros of Dirichlet beta](CHI4_VARIANCE_TO_BETA_GRH_20261211.md)
for the proof, quantitative thresholds and a separate paper argument for
arbitrarily sparse cutoffs.

## Exact character correlations

[NumberTheory/ChiFourCorrelation.lean](NumberTheory/ChiFourCorrelation.lean),
namespace `RiemannResearch.NumberTheory.ChiFourCorrelation`.

- `integer_square`, `integer_product_shift`: exact identities for the integer
  character in Mathlib.
- `value_eq`, `value_square`, `value_product_shift`: the real character table,
  parity support, and shift-product identity.
- `weighted_correlation`: for every finite set s and arbitrary real weights w,
  the twisted correlation is chi4(h+1) times the sum over odd indices.
- `weighted_correlation_odd`: every odd shift gives zero.
- `twistedCorrelation_exact`: the actual von Mangoldt twist is
  chi4(h+1) times the ordinary correlation minus the even-index correction.

## The exceptional prime two

[NumberTheory/ChiFourPrimeTwo.lean](NumberTheory/ChiFourPrimeTwo.lean).

- `Nat.two_pow_sub_inj_left`: a positive difference of two powers of two fixes
  its smaller exponent.
- `even_mangoldt_support`, `even_mangoldt_eq_log_two`: a nonzero von Mangoldt
  value at an even integer comes from a positive power of two and equals log 2.
- `even_pair_nonzero_unique`: at a positive even shift, at most one even
  starting index has nonzero prime-power correlation.
- `evenCorrection_eq_zero_or_log_sq`, `evenCorrection_bounds`: for any finite
  set of indices, the correction is either zero or (log 2)^2, hence lies between
  those values. Both positivity and evenness of the shift are explicit hypotheses.

## Signed triangular sums

[NumberTheory/ChiFourTriangular.lean](NumberTheory/ChiFourTriangular.lean).

`Finset.sum_range_double_interleave` pairs consecutive terms of any finite sum
in an additive commutative monoid. `paired_scale_factor` and
`signedTriangularSum_double` prove

```math
F_4(2M)=4F(M)-F(2M)
```

under exactly the hypotheses S(k)=0 for odd k and S(4k)=S(2k). The finite
identity permits any finite S(0); set S(0)=0 when representing positive-shift
prime-pair singular series. A published asymptotic for F is a separate
input, not an assumption hidden inside this finite theorem.

## All zero-extended windows

[Analysis/FiniteWindowEnergy.lean](Analysis/FiniteWindowEnergy.lean) and
[Analysis/FiniteWindowCovariance.lean](Analysis/FiniteWindowCovariance.lean),
namespace `RiemannResearch.Analysis.FiniteWindowEnergy`.

Input a has type Fin N to real. `pairIndex` groups each pair (i,j) by i+j;
`windowSum` is its finite convolution with a length-H sequence of ones;
`windowEnergy` is the sum of squares over the N+H-1 output positions.

- `sum_windowSum`: every input occurs in H windows.
- `mass_sq_le_windowEnergy`: H^2 (sum a)^2 <= (N+H-1) V.
- `mass_sq_le_of_windowEnergy_le`: if 0<H<=N and V<=N H B, then
  H (sum a)^2 <= 2 N^2 B.
- `zeroExtend_at_fin`, `zeroExtend_outside`: exact values and support.
- `windowSum_eq_zeroExtend`, `windowSum_eq_range`,
  `windowEnergy_eq_range`: the fiber definition is the ordinary discrete
  zero-extended convolution, with every endpoint window retained.
- `sum_zeroExtend_mul`, `windowEnergy_triangle`: exact overlap and triangular
  covariance decomposition:
  V = H sum_i a_i^2 + 2 sum_{d=1}^H (H-d) sum_i a_tilde(i+d) a_i.
  The zero extension retains the N-d endpoint. This identity is valid for
  all N,H, including H>N and empty cases.

For the notes' positive input indices n=i+1, output k corresponds to window
start m=k-H+1. Thus this is precisely the energy over 1-H<=m<=N-1.

## The actual character-weighted prime sum

[Analysis/ModFourPrimeVariance.lean](Analysis/ModFourPrimeVariance.lean).

`value_eq_actual_character` proves equality with the canonical complex Dirichlet character. This is
literally the defining expression of `ModFourTrial.chiFour` in
`Analysis/ModFourMellinTrial.lean`; the finite arithmetic does not need to
import that module's analytic dependencies. `coefficients`, `psi`, and `variance` use the actual
von Mangoldt coefficients at 1,...,N. `psi_cauchy` and
`psi_sq_le_of_variance_le` specialize the generic finite theorems.

## Holomorphic linear differential equations exclude zeros

[Analysis/AnalyticLinearODE.lean](Analysis/AnalyticLinearODE.lean).

- `AnalyticAt.ne_zero_of_deriv_eq_mul`: if f and g are analytic at z,
  f has finite analytic order there, and f'=gf holds locally, then f(z) is nonzero.
- `AnalyticOnNhd.ne_zero_of_deriv_eq_mul`: on an open connected domain, one
  nonzero normalization and the analytic differential identity imply
  nonvanishing everywhere.

At a hypothetical zero of order m+1 the derivative has order m, while gf has
order at least m+1. This proof uses vanishing orders directly and never divides
by f at a hypothetical zero.

## The finite signed main term and the actual endpoint

The following declarations are in
`RiemannResearch.Analysis.ModFourPrimeVariance` unless indicated otherwise.

- [PrimePairSingularSeriesMean](RH/PrimePairSingularSeriesMean.lean) adds
  `RiemannResearch.RH.AnnularPrimePair.twice_sum_singularSeries_le`.
  Floor counts in a shared Euler cutoff give twice the prefix at M at most
  the prefix at H whenever 2M ≤ H.
- [ModFourSignedMain](Analysis/ModFourSignedMain.lean) proves
  `signed_triangle_actual` for the actual pair series with the diagonal
  deleted, `signed_prefix_nonpos` and `signedModel_nonpos`. The last
  sign includes the factor N−d. It needs no asymptotic estimate.
- [ModFourSignedVariance](Analysis/ModFourSignedVariance.lean) proves
  `variance_exact`, `primeTwo_bound`, `diagonal_bound`,
  `exact_remainder_iff` and `variance_upper`. In the notation of the
  linked note the exact equation is V = H D + 2(M + R − T).
- [ModFourPrefixEnergy](Analysis/ModFourPrefixEnergy.lean) proves
  `window_prefix`, `prefixEnergy_le_variance` and
  `prefixEnergy_le_remainder`. For 0 < H and N ≤ J H, the sum of the
  squared prefixes through N is at most J² V(N,H).

## Conditional research reduction for Dirichlet beta

[ModFourVarianceGRH](Analysis/ModFourVarianceGRH.lean) uses
`ModFourTrial.chiFour.LFunction` itself. The theorem `partialSum_twist`
matches the real signed prefix with the complex character. The finite
identity `ordered_abel` retains the boundary. Assuming `PsiGrowth`,
`ordered_locallyUniform` and `transform_analytic` give the holomorphic
limit on Re s > 1/2. Only the first-difference series needs absolute
summability there. The original coefficients are summed in increasing
order. `ordered_tendsto_right` uses absolute convergence on Re s > 1.

The identity theorem gives `beta_ode` throughout the larger half-plane,
then `beta_ne_zero` uses the analytic ODE and normalization at two.
Reflection gives `beta_grh_of_psiGrowth`. Theorems
`psiGrowth_of_varianceBudget`, `psiGrowth_of_longWindows`,
`beta_grh_of_variance` and `beta_grh_of_longWindows` cover the exact
Cauchy budget and the comparable-length energy estimate.

[ModFourSignedVariance](Analysis/ModFourSignedVariance.lean) proves
`psiGrowth_of_signed` and `beta_grh_of_signed` from the signed pair
bound alone. Each is an implication. The remaining hypotheses below
are alternatives, not cumulative requirements.

| Status | Arithmetic input |
| --- | --- |
| Open | `SignedRemainderBound` requires, for each δ > 0 and all sufficiently large N, some 1 ≤ H ≤ N with N ≤ H N^δ and R(N,H) ≤ Cδ N H N^δ. |
| Open | `LongWindows` requires V ≤ Cε N H N^ε at a length cε N ≤ H ≤ N for every ε > 0 and every sufficiently large N. |
| Open | `VarianceBudget` requires the exact full-window Cauchy budget at one positive length per cutoff and exponent. |
| Open | `PsiGrowth` is the resulting square-root estimate with an arbitrary positive exponent loss. |

The [paper proof](CHI4_VARIANCE_TO_BETA_GRH_20261211.md) gives the sharper
aggregate prime-two estimate and signed endpoint asymptotic. It also derives
a lower bound at every large cutoff from one putative off-line zero, so
arbitrarily sparse good cutoffs suffice. The analytic proof of that sparse
variant and the reverse implication from GRH are outside these Lean results.
The finite Parseval representation remains separate.

## Mean-square and absolute-prefix continuation

[ModFourMeanSquareGRH](Analysis/ModFourMeanSquareGRH.lean) gives a second
formalized route to the actual beta L-function. Write
E(N) = sum_{n=1}^N psi(n)^2 and A(N) = sum_{n=1}^N |psi(n)|.

- `PrefixEnergyGrowth` requires E(N) <= C_a N^(2a+1), eventually, for
  every a > 1/2; equivalently the exponent is 2+epsilon for every epsilon > 0.
- `AbsolutePrefixGrowth` requires A(N) <= C_a N^(a+1), eventually, for
  every a > 1/2.
- `absolutePrefixGrowth_of_prefixEnergyGrowth` is finite Cauchy--Schwarz.
  `prefixEnergyGrowth_of_psiGrowth` shows that the previous pointwise input
  supplies this mean-square input.
- `summable_psi_weight_of_absolutePrefixGrowth` proves absolute summability
  of |psi(n)| n^(-b-1) for every b > 1/2. This is a series of prefixes, not
  an assertion of absolute summability of the original signed prime series.
- `transformed_locallyUniform_of_absolutePrefixGrowth` and
  `transform_analytic_of_absolutePrefixGrowth` give normal convergence and
  analyticity of the existing Abel transform on Re s > 1/2.
- `transform_eq_neg_logDeriv_of_absolutePrefixGrowth` proves agreement on
  Re s > 2. `beta_ode_of_absolutePrefixGrowth` continues the product identity
  throughout the half-plane; `beta_grh_of_absolutePrefixGrowth` and
  `beta_grh_of_prefixEnergyGrowth` then prove conditional beta GRH.
- `MeanSquareWindowBudget` allows one H > 0 and integer J with N <= JH
  per cutoff, requiring J^2 V(N,H) <= C_a N^(2a+1).
  `beta_grh_of_meanSquareWindowBudget` applies the existing exact finite
  prefix-energy comparison to this budget.

All three new arithmetic predicates remain **Open**. Their implications are
formalized, with no claim that the required growth estimates have been supplied.
Ordered convergence of the original prime series in the entire enlarged
half-plane is not needed or asserted under these weaker inputs.

## Converse between pointwise growth and comparable windows

[ModFourPrefixEnergy](Analysis/ModFourPrefixEnergy.lean) adds:

- `window_prefix_clipped`: every zero-extended window is exactly
  psi(min(N,k+1)) - psi(min(N,k+1-H)), with both endpoints retained.
- `uniform_psi_bound`: absorbs the finite initial segment of a pointwise
  growth estimate into its constant.
- `variance_le_uniform_prefix`: a uniform |psi(n)| <= C n^a with a >= 0
  gives V(N,H) <= (N+H-1) (2 C N^a)^2 for all N,H.
- `longWindows_of_psiGrowth` and `psiGrowth_iff_longWindows`: choosing
  H=N proves the converse to the existing long-window implication, with
  V(N,N) <= 8 C^2 N^(1+2a).

This is an equivalence of the two arithmetic hypotheses. It does not yet
formalize the reverse implication from beta GRH or the arbitrarily sparse
good-cutoff theorem.
