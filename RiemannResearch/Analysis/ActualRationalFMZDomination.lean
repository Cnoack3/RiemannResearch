/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualConreyBaluyotConsequences
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.RationalLandauMovingBand
import RiemannResearch.Analysis.ActualZeroCountUpper

/-!
# Uniform rational FMZ domination and infinite Fourier synthesis

The joint numerator and ratio band is proved unconditionally for Landau. Combined with
the explicit Selberg density input and the unconditional total-count upper
bound, it gives one linear log-height majorant for every rational mode.
Dominated convergence then proves weighted absolutely summable Fourier
synthesis with one frequency moment. Selberg remains an explicit, unproved
analytic input.

Source: Ford--Meng--Zaharescu, Theorem 1 and Corollary 1.1,
https://arxiv.org/abs/1511.06814, support the classical target and comparison
strategy. The linear envelope is a refinement of this project's rational
Landau and reflection estimates; no novelty claim is made. Its concrete RH
consumer is signed prime Gram analysis and the full Weil positivity problem,
as explained in RH/FMZStrengtheningWeil20261011.md. This does not prove RH.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem rationalLandauMain_le_log {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    rationalLandauMain n m ≤ Real.log (n : ℝ) := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt hm hmn]
  split_ifs with hd
  · have hq : ((n / m : ℕ) : ℝ) = (n : ℝ) / (m : ℝ) := by
      exact Nat.cast_div hd hm0.ne'
    have hratio : 1 ≤ (n : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hm0).2
      simpa using (show (m : ℝ) ≤ n by exact_mod_cast hmn.le)
    have hsqrt : 1 ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) :=
      Real.one_le_sqrt.mpr hratio
    have hden : 1 ≤ (2 * Real.pi) * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
      nlinarith [Real.pi_gt_three]
    have hqle : ((n / m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
    have hqpos : (0 : ℝ) < (n / m : ℕ) := by rw [hq]; positivity
    calc
      _ ≤ (ArithmeticFunction.vonMangoldt (n / m) : ℝ) :=
        div_le_self (ArithmeticFunction.vonMangoldt_nonneg) hden
      _ ≤ Real.log ((n / m : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := Real.log_le_log hqpos hqle
  · exact hlog

/-- Exact signed split into the horizontal difference and the arithmetic
contour remainder. Neither contribution is discarded. -/
theorem rational_ordinate_remainder_eq {T : ℝ} (hT : 0 < T) (n m : ℕ) (u : ℝ) :
    ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ) =
      (ordinateSum T u - landauSum T u) / (T : ℂ) +
      (landauSum T u + ((T * rationalLandauMain n m : ℝ) : ℂ)) / (T : ℂ) := by
  have hc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  push_cast
  field_simp [hc]
  ring

/-- Full slope dependence on the joint numerator and ratio band. The
contour constant and threshold are independent of the density witnesses.
The frequency can approach the open edge provided the denominator is kept. -/
theorem eventually_rational_ordinate_joint_band {θ : ℝ} (hθ : θ < 1) (q : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ m → m < n →
      let u := Real.log ((n : ℝ) / (m : ℝ))
      Real.log n + 3 * u / 2 ≤ θ * Real.log T →
      ∀ C a : ℝ, 0 ≤ C → SelbergDensityBound T C a → |u| < a * Real.log T →
        ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
          2 * C * Real.log T * u ^ 2 / ((a * Real.log T) ^ 2 - u ^ 2) +
            L / (Real.log T) ^ q := by
  obtain ⟨L, hL, hl⟩ := eventually_rational_landau_error_height_ratio_band θ hθ q
  refine ⟨L, hL, ?_⟩
  filter_upwards [hl, eventually_gt_atTop (1 : ℝ)] with T hland hT
  intro n m hm hmn u hband C a hC hD hu
  rw [rational_ordinate_remainder_eq (zero_lt_one.trans hT)]
  exact (norm_add_le _ _).trans (add_le_add
    (normalized_ordinate_landau_error_of_selbergDensity T u C a hT hC hu hD)
    (hland n m hm hmn hband))

/-- Width b is independent of the contour parameter θ. In particular
b = 2/5 works for every θ < 1 if the density slope exceeds 2/5. -/
theorem eventually_rational_ordinate_band_width {θ : ℝ} (hθ : θ < 1) (q : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ m → m < n →
      let u := Real.log ((n : ℝ) / (m : ℝ))
      Real.log n + 3 * u / 2 ≤ θ * Real.log T →
      ∀ C a b : ℝ, 0 ≤ C → SelbergDensityBound T C a → 0 ≤ b → b < a →
        |u| ≤ b * Real.log T →
        ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
          (2 * C / (a ^ 2 - b ^ 2)) * u ^ 2 / Real.log T +
            L / (Real.log T) ^ q := by
  obtain ⟨L, hL, hl⟩ := eventually_rational_landau_error_height_ratio_band θ hθ q
  refine ⟨L, hL, ?_⟩
  filter_upwards [hl, eventually_gt_atTop (1 : ℝ)] with T hland hT
  intro n m hm hmn u hband C a b hC hD hb hba hu
  rw [rational_ordinate_remainder_eq (zero_lt_one.trans hT)]
  exact (norm_add_le _ _).trans (add_le_add
    (normalized_ordinate_landau_error_of_density_width T u C a b hT hC hb hba hu hD)
    (hland n m hm hmn hband))

/-- The complement of the small band costs at most one inverse width
in the linear estimate and two inverse widths in the quadratic estimate. -/
theorem rational_band_complement {H T b : ℝ} (hb : 0 < b)
    (h : ¬ H ≤ b * Real.log T) : Real.log T ≤ b⁻¹ * H := by
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hb).mpr (by linarith)

/-- A single polynomial envelope controls all rational modes simultaneously.
The small-band factor `H ^ 2 / log T` is bounded by `H`, retaining the
logarithmic denominator. Any positive uniform density slope suffices. -/
theorem eventually_rational_ordinate_log_envelope
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ m → m < n →
      ‖ordinateSum T (Real.log ((n : ℝ) / (m : ℝ))) / (T : ℂ)‖ ≤
        K * (1 + Real.log (n : ℝ)) := by
  obtain ⟨CD, TD, hCD, hTD, hden⟩ := hD
  obtain ⟨CN, hCN, hcount⟩ := exists_normalized_ordinate_bound
  let b := min (slope / 2) (1 / 3)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hb3 : b ≤ 1 / 3 := min_le_right _ _
  obtain ⟨CL, hCL, hland⟩ := eventually_rational_ordinate_band_width
    (θ := 5 * b / 2) (by linarith) 0
  have hbs : b < slope := (min_le_left _ _).trans_lt (by linarith)
  have hdenom : 0 < slope ^ 2 - b ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hbs) (add_pos hslope hb)]
  let D : ℝ := 2 * CD / (slope ^ 2 - b ^ 2)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + CL + 1 + b⁻¹ * CN, by positivity, ?_⟩
  filter_upwards [hland, eventually_ge_atTop TD, eventually_ge_atTop (9 : ℝ),
    (tendsto_atTop.1 Real.tendsto_log_atTop) 1] with T hland hT hT9 hL1
  intro n m hm hmn
  let H := Real.log (n : ℝ)
  let u := Real.log ((n : ℝ) / (m : ℝ))
  have hT1 : 1 < T := by linarith
  have hn : 1 ≤ n := by omega
  have hH : 0 ≤ H := Real.log_nonneg (by exact_mod_cast hn)
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ H ∧ _ at hu
  by_cases hsmall : H ≤ b * Real.log T
  · have hband : H + 3 * u / 2 ≤ 5 * b / 2 * Real.log T := by
      linarith only [hsmall, hu.2.1]
    have herr := hland n m hm hmn hband CD slope b hCD (hden T hT) hb.le hbs
      (by rw [abs_of_pos hu.1]; exact hu.2.1.trans hsmall)
    rw [pow_zero, div_one] at herr
    have hcost : D * u ^ 2 / Real.log T ≤ D * H := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log T)).2
      have hs : u ^ 2 ≤ H ^ 2 := by nlinarith [hu.1, hu.2.1]
      have hHL : H ≤ Real.log T := by
        linarith only [hsmall, mul_le_mul_of_nonneg_right hb3 (Real.log_pos hT1).le, hL1]
      have hprod : H ^ 2 ≤ H * Real.log T := by
        nlinarith [mul_nonneg hH (sub_nonneg.mpr hHL)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hs.trans hprod) hD0
    have hmain : ‖(rationalLandauMain n m : ℂ)‖ ≤ H := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rationalLandauMain_nonneg n m)]
      exact rationalLandauMain_le_log hm hmn
    calc
      _ = ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ) -
          (rationalLandauMain n m : ℂ)‖ := by rw [add_sub_cancel_right]
      _ ≤ D * H + CL + H := (norm_sub_le _ _).trans
        (add_le_add (herr.trans (add_le_add hcost le_rfl)) hmain)
      _ ≤ _ := by
        linarith only [hD0, hH, mul_nonneg hCL.le hH,
          show 0 ≤ b⁻¹ * CN * (1 + H) by positivity]
  · have hcountT := hcount T u hT9
    have hLH := mul_le_mul_of_nonneg_left (rational_band_complement hb hsmall) hCN.le
    calc
      _ ≤ CN * Real.log T := hcountT
      _ ≤ b⁻¹ * CN * H := by linarith only [hLH]
      _ ≤ _ := by
        nlinarith only [show 0 ≤ (D + CL + 1) * (1 + H) by positivity,
          show 0 ≤ b⁻¹ * CN by positivity]

/-- Symmetric log-height weight for a rational Fourier frequency. -/
def rationalModeWeight (n m : ℕ) : ℝ :=
  1 + |Real.log (n : ℝ) + Real.log (m : ℝ)|

theorem eventually_centeredRationalOrdinate_envelope
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ)‖ ≤ K * rationalModeWeight n m := by
  obtain ⟨K, hK, hb⟩ := eventually_rational_ordinate_log_envelope hslope hD
  refine ⟨K, hK, hb.mono ?_⟩
  intro T hT n m hn hm
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hnW : 1 + Real.log (n : ℝ) ≤ rationalModeWeight n m := by
    unfold rationalModeWeight
    rw [abs_of_nonneg (add_nonneg hln hlm)]
    linarith
  have hmW : 1 + Real.log (m : ℝ) ≤ rationalModeWeight n m := by
    unfold rationalModeWeight
    rw [abs_of_nonneg (add_nonneg hln hlm)]
    linarith
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hne : n ≠ m := by omega
    simp only [centeredRationalOrdinate, if_neg hne, sub_zero]
    exact (hT n m hm hmn).trans (mul_le_mul_of_nonneg_left hnW hK.le)
  · subst n
    simp [centeredRationalOrdinate, hm0, rationalModeWeight, hK.le]
    positivity
  · have hne : n ≠ m := by omega
    have hlog : Real.log ((n : ℝ) / (m : ℝ)) =
        -Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hn0 hm0, Real.log_div hm0 hn0]
      ring
    simp only [centeredRationalOrdinate, if_neg hne, sub_zero, hlog, ordinateSum_neg]
    rw [norm_div, norm_star, ← norm_div]
    exact (hT m n hn hnm).trans (mul_le_mul_of_nonneg_left hmW hK.le)

/-- Infinite Fourier synthesis under the natural weighted absolute-summability
condition. The arithmetic limits and uniform majorant are proved above. -/
theorem tendsto_rational_fourier_series_of_uniformSelberg
    {ι : Type*} (a : ι → ℂ) (n m : ι → ℕ)
    (hn : ∀ i, 1 ≤ n i) (hm : ∀ i, 1 ≤ m i)
    (ha : Summable (fun i => ‖a i‖ * rationalModeWeight (n i) (m i)))
    {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ => ∑' i, a i *
      (centeredRationalOrdinate T (n i) (m i) / (T : ℂ)))
      atTop (𝓝 (∑' i, a i * rationalFMZMain (n i) (m i))) := by
  obtain ⟨K, hK, hbound⟩ := eventually_centeredRationalOrdinate_envelope hslope hD
  apply tendsto_tsum_of_dominated_convergence (ha.mul_left K)
  · intro i
    exact (tendsto_centeredRationalOrdinate_div_of_uniformSelberg (hn i) (hm i) hslope hD).const_mul (a i)
  · filter_upwards [hbound] with T hT
    intro i
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_left (hT (n i) (m i) (hn i) (hm i)) (norm_nonneg (a i))
    nlinarith

end RiemannResearch.Analysis.ActualZeroOrdinate
