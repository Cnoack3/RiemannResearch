/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergDetectorFMZ
import RiemannResearch.Analysis.ActualZeroFMZComparison
import RiemannResearch.Analysis.ActualZeroTailDensityTransfer
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import RiemannResearch.Analysis.RationalLandauMovingBand
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slope-two FMZ coefficient from a compact detector

Source: user-provided slope-two detector proposal. Cosh layer cake
allows addition of tail majorants before integration. A fixed compact
strip of any positive width suffices for the leading horizontal constant.
The far term is power-saving by the already proved Ingham bound. This
argument is for the FMZ observable only and does not assert density two.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem cosh_component_bound {u K p : ℝ} (hK : 0 ≤ K) (hp : |u| < p) :
    (∫ t in (0 : ℝ)..(1 / 2), K * Real.exp (-p * t) *
      (|u| * Real.sinh (|u| * t))) ≤ K * u ^ 2 / (p ^ 2 - u ^ 2) := by
  simp_rw [mul_assoc K]
  rw [intervalIntegral.integral_const_mul, Real.coshTail_integral_eq _ _ _ _ (abs_nonneg u) hp]
  simp only [mul_zero, Real.exp_zero, mul_one_div]
  have h := mul_le_mul_of_nonneg_left
    (coshTail_closed_le_rational |u| p (abs_nonneg u) hp) hK
  apply h.trans_eq
  simp only [sq_abs]
  ring

/-- Two simultaneous exponential terms, with their own poles. -/
theorem ordinate_landau_error_of_two_tails {T u K F p q : ℝ}
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hp : |u| < p) (hq : |u| < q)
    (htail : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤
      K * Real.exp (-p * t) + F * Real.exp (-q * t)) :
    ‖ordinateSum T u - landauSum T u‖ ≤
      K * u ^ 2 / (p ^ 2 - u ^ 2) + F * u ^ 2 / (q ^ 2 - u ^ 2) := by
  let f := fun t : ℝ => |u| * Real.sinh (|u| * t)
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hi (A s : ℝ) : IntervalIntegrable (fun t => A * Real.exp (-s * t) * f t)
      volume 0 (1 / 2) := by
    apply Continuous.intervalIntegrable
    fun_prop
  apply (ordinate_landau_error_le_coshSum T u).trans
  rw [badCosh_layerCake T 0 |u| h0]
  simp only [mul_zero, Real.cosh_zero, sub_self, zero_mul, zero_add]
  apply le_trans _ (add_le_add (cosh_component_bound hK hp) (cosh_component_bound hF hq))
  rw [← intervalIntegral.integral_add (hi K p) (hi F q)]
  apply intervalIntegral.integral_mono_on h0
    (FiniteStrictTail.intervalIntegrable_tail_mul _ _ f hf 0 (1 / 2)) ((hi K p).add (hi F q))
  intro t ht
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (htail t ht)
    (mul_nonneg (abs_nonneg _) (Real.sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg _) ht.1)))

private theorem band_component_bound {u L C T a : ℝ} (hC : 0 ≤ C)
    (hT : 0 < T) (hL : 0 < L) (ha : 2 / 5 < a) (hu : |u| ≤ (2 / 5) * L) :
    2 * C * T * L * u ^ 2 / ((a * L) ^ 2 - u ^ 2) ≤
      (2 * C / (a ^ 2 - (2 / 5) ^ 2)) * u ^ 2 / L * T := by
  have hd : 0 < a ^ 2 - (2 / 5) ^ 2 := by nlinarith [sq_nonneg (a - 2 / 5)]
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  have hg : (a ^ 2 - (2 / 5) ^ 2) * L ^ 2 ≤ (a * L) ^ 2 - u ^ 2 := by
    linarith only [hs]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hg).trans
  exact le_of_eq (by field_simp <;> ring)

/-- A near-strip detector and the resulting power-saving correction.
Both constants precede all choices of coordinates and frequencies. -/
theorem SlopeTwoDetectorExcess.compact_horizontal {b : ℝ}
    (hd : SlopeTwoDetectorExcess b) (hb : 1 / 2 < b) (hb1 : b < 1) :
    ∃ C F : ℝ, 0 ≤ C ∧ 0 ≤ F ∧ ∀ᶠ T : ℝ in atTop,
      (∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ u : ℝ, |u| ≤ (2 / 5) * Real.log T →
        ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
          (25 * C / 48 + 50 * F / 21 * Real.exp (-(b - 1 / 2) / 3 * Real.log T)) *
            u ^ 2 / Real.log T := by
  have hw := hd.windows hb1
  obtain ⟨C, hC, hc⟩ := compact_oneLog_of_compact_dyadic hb1 hw
  let a := (2 * b + 3) / 3
  have ha : 4 / 3 < a := by unfold a; linarith
  have hd' : UniformSelbergDensity a :=
    hw.of_strict_overlap ha (by unfold a; linarith) (by unfold a; linarith)
  obtain ⟨F, H, hF, _, hf⟩ := hd'
  refine ⟨C, F, hC, hF, ?_⟩
  filter_upwards [hc, eventually_ge_atTop H, eventually_gt_atTop (1 : ℝ)] with T hnear hH hT
  refine ⟨hnear, ?_⟩
  intro u hu
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  let E := F * Real.exp (-(b - 1 / 2) / 3 * Real.log T)
  have he : 0 ≤ E := by unfold E; positivity
  have htail : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤
      2 * C * T * Real.log T * Real.exp (-(2 * Real.log T) * t) +
      2 * E * T * Real.log T * Real.exp (-(1 * Real.log T) * t) := by
    intro t ht'
    rcases le_total (1 / 2 + t) b with h | h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [strictTail_eq_twice_right T t ht'.1]
      have hi := hnear (1 / 2 + t) ⟨by linarith only [ht'.1], h⟩
      have hs := mul_le_mul_of_nonneg_left ((rightStrictTail_le_inclusive T t).trans hi)
        (by norm_num : (0 : ℝ) ≤ 2)
      apply hs.trans_eq
      rw [show 2 * (1 - (1 / 2 + t)) = 1 - 2 * (1 / 2 + t - 1 / 2) by ring,
        mul_assoc C, selberg_power_kernel_eq_exp T 2 _ ht, show 1 / 2 + t - 1 / 2 = t by ring]
      ring
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (strictTail_of_selbergDensity T F a t ht ht' (hf T hH)).trans
      have hexp : -(a * Real.log T) * t ≤
          -(b - 1 / 2) / 3 * Real.log T + -(1 * Real.log T) * t := by
        have hδ : (b - 1 / 2) / 3 ≤ (a - 1) * t := by
          linarith only [h, mul_le_mul_of_nonneg_right ha.le ht'.1]
        linarith only [mul_le_mul_of_nonneg_right hδ hl.le]
      apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (show 0 ≤ 2 * F * T * Real.log T by positivity)).trans_eq
      rw [Real.exp_add]
      unfold E
      ring
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  apply (ordinate_landau_error_of_two_tails (u := u) (T := T)
    (K := 2 * C * T * Real.log T) (F := 2 * E * T * Real.log T)
    (p := 2 * Real.log T) (q := 1 * Real.log T) (by positivity) (by positivity)
    (by linarith only [hu, hl]) (by linarith only [hu, hl]) htail).trans
  apply (add_le_add (band_component_bound hC ht hl (by norm_num : (2 : ℝ) / 5 < 2) hu)
    (band_component_bound he ht hl (by norm_num : (2 : ℝ) / 5 < 1) hu)).trans_eq
  unfold E
  ring

/-- All of the far-strip contribution fits inside an arbitrary fixed
inverse-logarithmic error. The leading constant uses precisely the same
compact witness C displayed in the conclusion. -/
theorem rational_FMZ_compact_leading {b : ℝ}
    (hb : 1 / 2 < b) (hb1 : b < 1) (hd : SlopeTwoDetectorExcess b) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, θ < 1 → ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (25 * C / 48) * u ^ 2 / Real.log T + L / (Real.log T) ^ q := by
  obtain ⟨C, F, hC, hF, hc⟩ := hd.compact_horizontal hb hb1
  refine ⟨C, hC, hc.mono fun _ ht => ht.1, ?_⟩
  intro θ hθ q
  obtain ⟨L, hL, hl⟩ := eventually_rational_landau_error_height_ratio_band θ hθ q
  let δ := (b - 1 / 2) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have hlim : Tendsto (fun T : ℝ => (Real.log T) ^ (q + 1) / T ^ δ) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((q + 1 : ℕ) : ℝ) hδ).tendsto_div_nhds_zero
  refine ⟨L + 50 * F / 21, by positivity, ?_⟩
  filter_upwards [hc, hl, eventually_gt_atTop (1 : ℝ),
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with T ht hland hT hpay
  intro n m hm hmn u hband
  have hT0 := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ Real.log n ∧ _ at hu
  have hw : |u| ≤ (2 / 5) * Real.log T := by
    rw [abs_of_pos hu.1]
    linarith only [hu.2.1, hband, mul_le_mul_of_nonneg_right hθ.le hlog.le]
  have hs : u ≤ Real.log T := by linarith only [le_abs_self u, hw, hlog]
  have hexp : Real.exp (-(b - 1 / 2) / 3 * Real.log T) = (T ^ δ)⁻¹ := by
    rw [Real.rpow_def_of_pos hT0, ← Real.exp_neg]
    unfold δ
    congr 1
    ring
  have htail : 50 * F / 21 * Real.exp (-(b - 1 / 2) / 3 * Real.log T) *
      u ^ 2 / Real.log T ≤ (50 * F / 21) / (Real.log T) ^ q := by
    rw [hexp]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hs 2) (by positivity)) hlog.le).trans
    apply (le_div_iff₀ (pow_pos hlog q)).mpr
    calc
      _ = 50 * F / 21 * ((Real.log T) ^ (q + 1) / T ^ δ) := by
        rw [pow_succ _ q]
        field_simp <;> ring
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hpay (show 0 ≤ 50 * F / 21 by positivity)
  rw [rational_ordinate_remainder_eq hT0]
  apply (norm_add_le _ _).trans
  apply (add_le_add (ht.2 u hw) (hland n m hm hmn hband)).trans
  rw [add_mul, add_div, add_div L]
  linarith only [htail]

#print axioms rational_FMZ_compact_leading

end RiemannResearch.Analysis.ActualZeroOrdinate
