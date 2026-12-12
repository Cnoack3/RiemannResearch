/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualRationalFMZDomination
import RiemannResearch.Analysis.RationalLandauMovingBand
import RiemannResearch.Analysis.ActualConreyBaluyotConsequences
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ArithmeticWeightedFourierRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative rational FMZ and moving Fourier tests

The proved rational Landau estimate gives an O(1/log T) normalized error in
its logarithmic band. A positive-slope Selberg comparison and total zero-count
bound extend this to every rational frequency at the cost of the square of
its logarithmic height. Uniformity permits moving Fourier coefficients and
frequencies whenever their squared-height Wiener mass is o(log T).

Source for the comparison target and strategy: Ford--Meng--Zaharescu,
Theorem 1 and Corollary 1.1, https://arxiv.org/abs/1511.06814, and the
user-provided FMZ comparison. The rates here are derived from the project's
existing bounds, rather than assumed from that reference. No novelty claim
is made. The concrete RH consumers are prime-phase test synthesis and signed
Gram analysis; these results do not prove RH.

The Landau rate and arithmetic coefficient bound are unconditional. Every
actual-ordinate rate carries the density slope and its analytic premise.
The contour and density bands are independent. Exact diagonal centering and negative-frequency
conjugation are preserved before estimating the complete remainder.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The historical eighth-width Landau estimate follows from the full
power-band result. It has no density premise. -/
theorem eventually_rational_landau_error_le_inv_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ m → m < n → Real.log (n : ℝ) ≤ Real.log T / 8 →
      ‖(landauSum T (Real.log ((n : ℝ) / (m : ℝ))) +
        ((T * rationalLandauMain n m : ℝ) : ℂ)) / (T : ℂ)‖ ≤ C / Real.log T := by
  obtain ⟨C, hC, h⟩ :=
    eventually_rational_landau_error_power_band (1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, h.mono ?_⟩
  intro T hT n m hm hmn hn
  exact hT n m hm hmn (by linarith)

/-- Keep the density, contour and total-count constants separate. On
the complement only the numerator cutoff and the total count are used.
The constants L and N precede every density witness and every mode. -/
theorem eventually_rational_ordinate_remainder_rate_of_width {b : ℝ}
    (hb : 0 < b) (hb' : b < 2 / 5) :
    ∃ L N : ℝ, 0 < L ∧ 0 < N ∧ ∀ᶠ T : ℝ in atTop,
      ∀ C a : ℝ, 0 ≤ C → b < a → SelbergDensityBound T C a →
        ∀ n m : ℕ, 1 ≤ m → m < n →
        ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ) +
          (rationalLandauMain n m : ℂ)‖ ≤
            max (2 * C / (a ^ 2 - b ^ 2) + L) (N * (b⁻¹) ^ 2 + b⁻¹) *
              (1 + Real.log (n : ℝ)) ^ 2 / Real.log T := by
  obtain ⟨L, hL, hl⟩ := eventually_rational_ordinate_band_width
    (θ := 5 * b / 2) (by linarith) 1
  obtain ⟨N, hN, hcount⟩ := exists_normalized_ordinate_bound
  refine ⟨L, N, hL, hN, ?_⟩
  filter_upwards [hl, eventually_ge_atTop (9 : ℝ)] with T hland hT
  intro C a hC hba hD n m hm hmn
  let H := Real.log (n : ℝ)
  let u := Real.log ((n : ℝ) / (m : ℝ))
  have hp : 0 < Real.log T := Real.log_pos (by linarith)
  have hH : 0 ≤ H := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ H ∧ _ at hu
  by_cases hsmall : H ≤ b * Real.log T
  · have hband : H + 3 * u / 2 ≤ 5 * b / 2 * Real.log T := by
      linarith only [hsmall, hu.2.1]
    have hs := hland n m hm hmn hband C a b hC hD hb.le hba
      (by rw [abs_of_pos hu.1]; exact hu.2.1.trans hsmall)
    rw [pow_one, ← add_div] at hs
    have hd : 0 < a ^ 2 - b ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hba) (add_pos (hb.trans hba) hb)]
    apply hs.trans
    apply div_le_div_of_nonneg_right _ hp.le
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [add_mul]
    have hw : u ^ 2 ≤ (1 + H) ^ 2 := by nlinarith [hu.1, hu.2.1]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
      (le_mul_of_one_le_right hL.le (by change 1 ≤ (1 + H) ^ 2; nlinarith))
  · have hmain : ‖(rationalLandauMain n m : ℂ)‖ ≤ H := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rationalLandauMain_nonneg n m)]
      exact rationalLandauMain_le_log hm hmn
    have hLH := rational_band_complement hb hsmall
    have hs := pow_le_pow_left₀ hp.le hLH 2
    have hw : H ^ 2 ≤ (1 + H) ^ 2 := by nlinarith
    apply (norm_add_le _ _).trans
    apply (add_le_add (hcount T u hT) hmain).trans
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ N * (b⁻¹) ^ 2 + b⁻¹))
    linarith only [mul_le_mul_of_nonneg_left hs hN.le, mul_le_mul_of_nonneg_left hLH hH]

/-- All positive rational modes for every positive uniform density slope.
A fixed interior width serves even for a slope smaller than one eighth. -/
theorem eventually_rational_ordinate_remainder_rate
    {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ m → m < n →
      ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ) +
        (rationalLandauMain n m : ℂ)‖ ≤
          K * (1 + Real.log (n : ℝ)) ^ 2 / Real.log T := by
  obtain ⟨C, H, hC, _, hd⟩ := hD
  let b := min (a / 2) (1 / 3)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hba : b < a := (min_le_left _ _).trans_lt (by linarith)
  have hb' : b < 2 / 5 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨L, N, _, hN, h⟩ := eventually_rational_ordinate_remainder_rate_of_width hb hb'
  refine ⟨max (2 * C / (a ^ 2 - b ^ 2) + L) (N * (b⁻¹) ^ 2 + b⁻¹),
    lt_of_lt_of_le (by positivity : 0 < N * (b⁻¹) ^ 2 + b⁻¹) (le_max_right _ _), ?_⟩
  filter_upwards [h, eventually_ge_atTop H] with T ht hT
  exact ht C a hC hba (hd T hT)

/-- Positive rational modes determine the bound for every centered mode by
the exact zero diagonal and negative-frequency conjugation. -/
theorem centeredRationalOrdinate_remainder_le_of_positive {T B : ℝ}
    (hB : 0 ≤ B)
    (hpositive : ∀ n m : ℕ, 1 ≤ m → m < n →
      ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ) +
        (rationalLandauMain n m : ℂ)‖ ≤ B * (1 + Real.log (n : ℝ)) ^ 2) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤
        B * rationalModeWeight n m ^ 2 := by
  intro n m hn hm
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hw : rationalModeWeight n m = 1 + Real.log (n : ℝ) + Real.log (m : ℝ) := by
    simp only [rationalModeWeight, abs_of_nonneg (add_nonneg hln hlm)]
    ring
  have hbound (a : ℝ) (ha : 0 ≤ a) (haw : a ≤ Real.log n + Real.log m) :
      B * (1 + a) ^ 2 ≤ B * rationalModeWeight n m ^ 2 := by
    rw [hw]
    apply mul_le_mul_of_nonneg_left _ hB
    nlinarith
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hne : n ≠ m := by omega
    simp only [centeredRationalOrdinate, rationalFMZMain, if_pos hmn,
      if_neg hne, sub_zero, sub_neg_eq_add]
    exact (hpositive n m hm hmn).trans (hbound _ hln (by linarith))
  · subst n
    have hz : centeredRationalOrdinate T m m / (T : ℂ) - rationalFMZMain m m = 0 := by
      simp [centeredRationalOrdinate, rationalFMZMain, hm0]
    rw [hz, norm_zero]
    exact mul_nonneg hB (sq_nonneg _)
  · have hne : n ≠ m := by omega
    have hnot : ¬ m < n := by omega
    have hlog : Real.log ((n : ℝ) / (m : ℝ)) =
        -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hn0 hm0, Real.log_div hm0 hn0]
      ring
    have heq : centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m =
        star (ordinateSum T (Real.log ((m : ℝ) / (n : ℝ))) / (T : ℂ) +
          (rationalLandauMain m n : ℂ)) := by
      simp [centeredRationalOrdinate, rationalFMZMain, hnot, hnm, hne, hlog,
        ordinateSum_neg]
    rw [heq, norm_star]
    exact (hpositive m n hn hnm).trans (hbound _ hlm (by linarith))

/-- All rational modes, with exact diagonal centering and conjugate modes. -/
theorem eventually_centeredRationalOrdinate_remainder_rate
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤
        (K / Real.log T) * rationalModeWeight n m ^ 2 := by
  obtain ⟨K, hK, hb⟩ := eventually_rational_ordinate_remainder_rate hslope hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hT hT₁
  apply centeredRationalOrdinate_remainder_le_of_positive (div_nonneg hK.le (Real.log_pos hT₁).le)
  intro n m hn hm
  simpa only [div_mul_eq_mul_div] using hT n m hn hm

/-- The arithmetic correction has a uniform first-height bound. -/
theorem rationalFMZMain_norm_le_weight (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ‖rationalFMZMain n m‖ ≤ rationalModeWeight n m := by
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hw : rationalModeWeight n m = 1 + Real.log (n : ℝ) + Real.log (m : ℝ) := by
    simp only [rationalModeWeight, abs_of_nonneg (add_nonneg hln hlm)]
    ring
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · simp only [rationalFMZMain, if_pos hmn, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (rationalLandauMain_nonneg n m)]
    rw [hw]
    exact (rationalLandauMain_le_log hm hmn).trans (by linarith)
  · subst n
    have hz : rationalFMZMain m m = 0 := by simp [rationalFMZMain]
    rw [hz, norm_zero, hw]
    positivity
  · have hnot : ¬ m < n := by omega
    simp only [rationalFMZMain, if_neg hnot, if_pos hnm, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (rationalLandauMain_nonneg m n)]
    rw [hw]
    exact (rationalLandauMain_le_log hn hnm).trans (by linarith)

/-- A common mode bound controls the full signed Fourier pairing. -/
theorem rational_fourier_remainder_le_of_mode_bound {ι : Type*} {T B : ℝ}
    (a : ι → ℂ) (n m : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (hm : ∀ i, 1 ≤ m i)
    (ha : Summable (fun i => ‖a i‖ * rationalModeWeight (n i) (m i) ^ 2))
    (hmode : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤
        B * rationalModeWeight n m ^ 2) :
    ‖Fourier.weightedFourierPairing a
        (fun i => centeredRationalOrdinate T (n i) (m i) / (T : ℂ)) -
      Fourier.weightedFourierPairing a (fun i => rationalFMZMain (n i) (m i))‖ ≤
      B * Fourier.weightedFourierMass a (fun i => rationalModeWeight (n i) (m i) ^ 2) := by
  have hmain : Summable (fun i => a i * rationalFMZMain (n i) (m i)) := by
    apply ha.of_norm_bounded
    intro i
    have hw : 1 ≤ rationalModeWeight (n i) (m i) := by
      unfold rationalModeWeight
      linarith [abs_nonneg (Real.log (n i : ℝ) + Real.log (m i : ℝ))]
    have hsq : rationalModeWeight (n i) (m i) ≤ rationalModeWeight (n i) (m i) ^ 2 := by
      nlinarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((rationalFMZMain_norm_le_weight (n i) (m i) (hn i) (hm i)).trans hsq) (norm_nonneg _)
  simpa only [div_one] using (Fourier.weightedFourierPairing_remainder_bound_of_limit_summable a
    (fun i => centeredRationalOrdinate T (n i) (m i) / (T : ℂ))
    (fun i => rationalFMZMain (n i) (m i))
    (fun i => rationalModeWeight (n i) (m i) ^ 2) B 1
    hmain ha (fun i => by simpa using hmode (n i) (m i) (hn i) (hm i))).2

/-- Quantitative infinite rational Fourier synthesis. The constants and
height threshold precede every choice of coefficients and rational modes. -/
theorem eventually_rational_fourier_remainder_bound {ι : Type*}
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (a : ι → ℂ) (n m : ι → ℕ),
      (∀ i, 1 ≤ n i) → (∀ i, 1 ≤ m i) →
      Summable (fun i => ‖a i‖ * rationalModeWeight (n i) (m i) ^ 2) →
      ‖Fourier.weightedFourierPairing a
          (fun i => centeredRationalOrdinate T (n i) (m i) / (T : ℂ)) -
        Fourier.weightedFourierPairing a (fun i => rationalFMZMain (n i) (m i))‖ ≤
        (K / Real.log T) *
          Fourier.weightedFourierMass a (fun i => rationalModeWeight (n i) (m i) ^ 2) := by
  obtain ⟨K, hK, hb⟩ := eventually_centeredRationalOrdinate_remainder_rate hslope hD
  refine ⟨K, hK, hb.mono ?_⟩
  intro T hT a n m hn hm ha
  exact rational_fourier_remainder_le_of_mode_bound a n m hn hm ha hT

/-- Moving coefficients, changing rational frequencies, and infinitely many
prime coordinates are allowed when their squared-height Wiener mass is
o(log T). This is an actual-zero conclusion, conditional only on Selberg. -/
theorem tendsto_moving_rational_fourier_remainder {ι : Type*}
    (a : ℝ → ι → ℂ) (n m : ℝ → ι → ℕ)
    (hn : ∀ T i, 1 ≤ n T i) (hm : ∀ T i, 1 ≤ m T i)
    (ha : ∀ T, Summable (fun i => ‖a T i‖ * rationalModeWeight (n T i) (m T i) ^ 2))
    (hsmall : Tendsto (fun T : ℝ =>
      Fourier.weightedFourierMass (a T)
        (fun i => rationalModeWeight (n T i) (m T i) ^ 2) / Real.log T) atTop (𝓝 0))
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ =>
      Fourier.weightedFourierPairing (a T)
        (fun i => centeredRationalOrdinate T (n T i) (m T i) / (T : ℂ)) -
      Fourier.weightedFourierPairing (a T)
        (fun i => rationalFMZMain (n T i) (m T i))) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := eventually_rational_fourier_remainder_bound (ι := ι) hslope hD
  have hlim := hsmall.const_mul K
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hb] with T hT
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using
    hT (a T) (n T) (m T) (hn T) (hm T) (ha T)

end RiemannResearch.Analysis.ActualZeroOrdinate

#print axioms RiemannResearch.Analysis.ActualZeroOrdinate.eventually_centeredRationalOrdinate_remainder_rate
#print axioms RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_moving_rational_fourier_remainder
