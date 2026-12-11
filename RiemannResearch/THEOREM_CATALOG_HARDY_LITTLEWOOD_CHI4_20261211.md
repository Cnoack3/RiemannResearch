# Hardy–Littlewood and conductor-four signed arithmetic

## Scope

This supplement records exact finite arithmetic and analytic implications for the
Hardy–Littlewood / chi-four notes. The character is Mathlib's canonical
`ZMod.χ₄`, embedded in the reals. The application module proves that its complex
embedding is exactly the defining expression of the existing
`ModFourTrial.chiFour`, so the arithmetic sums use the
same character as the existing Dirichlet L-function.

No Hardy–Littlewood correlation asymptotic, GUE limit, or GRH conclusion is
asserted by these modules.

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

For the conductor-four continuation take f=L(s,chi4) and g=-F. This supplies
the last analytic implication once the actual holomorphic signed Mellin
transform F and the identity L'+F L=0 have been established.

## Remaining proof and formalization obligations

The signed mesoscopic correlation remainder and a sufficiently strong
near-macroscopic window-energy bound remain unproved arithmetic inputs.
The published singular-series asymptotic and mean-value estimates have not
been newly formalized in these files.

The actual signed partial-sum growth-to-holomorphic-Mellin construction,
its agreement with the twisted logarithmic derivative, and the complete
conditional GRH bridge remain separate formalization work. Below Re s=1,
complex `Summable` (and hence `LSeriesSummable`) requires absolute
summability and must not be substituted for cancellation of ordered partial sums.
The finite Fourier/Parseval representation is also not claimed as a new Lean
declaration in this package.

These results do not prove GRH for chi4, RH for zeta, or a zero GUE/DPP limit.
