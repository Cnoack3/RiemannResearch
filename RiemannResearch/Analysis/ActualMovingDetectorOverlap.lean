/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freezing the moving count before the Ingham switch

Source: the request to discharge MovingSlopeTwoExcess (75 / 14).
The detector is an explicit input. The proved Littlewood profile has
log power three. Monotonicity continues the count at the end of the
detected strip to a later switch. Write L = log T and x = (σ-1/2)L.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem MovingSlopeTwoExcess.mono {B b : ℝ} (hd : MovingSlopeTwoExcess B)
    (hb : b ≤ B) : MovingSlopeTwoExcess b := by
  obtain ⟨A,D,E,H,hD,hE,hH,h⟩ := hd
  refine ⟨A,D,E,max H (Real.exp 1),hD,hE,hH.trans_le (le_max_left _ _),?_⟩
  intro T hT v hv hw
  have hl : 1 ≤ Real.log T := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hT)
  exact h T ((le_max_left _ _).trans hT) v hv
    (hw.trans (mul_le_mul_of_nonneg_right hb (Real.log_nonneg hl)))

/-- Unconditional Ingham contribution. The factor T log T is kept outside
the exponential. The remaining cost is two powers of log T. -/
theorem eventually_ingham_moving_outer {a r d : ℝ} (ha : a ≤ 4 / 3)
    (hpay : 2 + r ≤ (4 / 3 - a) * d) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      d * Real.log (Real.log T) ≤ (σ - 1 / 2) * Real.log T →
        rightInclusiveCount T σ ≤ F * T * Real.log T *
          Real.exp (-(a * Real.log T) * (σ - 1 / 2) - r * Real.log (Real.log T)) := by
  obtain ⟨F, H, hF, hH, hf⟩ := ingham_tangent_density_log_loss
  refine ⟨F, hF, ?_⟩
  filter_upwards [eventually_ge_atTop H, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL
  intro σ hs hd
  have ht := zero_lt_one.trans (hH.trans_le hT)
  have hl := zero_lt_one.trans_le hL
  apply (hf T hT σ hs).trans
  have hx : 2 * Real.log (Real.log T) + -(4 / 3 * Real.log T) * (σ - 1 / 2) ≤
      -(a * Real.log T) * (σ - 1 / 2) - r * Real.log (Real.log T) := by
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_right hpay (Real.log_nonneg hL)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (show 0 ≤ F * T * Real.log T by positivity))
  rw [Real.exp_add, Real.rpow_def_of_pos hl,
    show Real.log (Real.log T) * 3 =
      Real.log (Real.log T) + 2 * Real.log (Real.log T) by ring,
    Real.exp_add, Real.exp_log hl]
  exact le_of_eq (by ring)

/-- Hold the count at x = B log L until x = d log L, then use Ingham.
The window of interest can end strictly before the Ingham switch. -/
theorem MovingSlopeTwoExcess.overlap {B a r d : ℝ} (hd : MovingSlopeTwoExcess B)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (ha' : a ≤ 4 / 3)
    (hfreeze : a * d + r ≤ 2 * B) (hpay : 2 + r ≤ (4 / 3 - a) * d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      B * Real.log (Real.log T) ≤ (σ - 1 / 2) * Real.log T →
        rightInclusiveCount T σ ≤ K * T * Real.log T *
          Real.exp (-(a * Real.log T) * (σ - 1 / 2) - r * Real.log (Real.log T)) := by
  obtain ⟨C, hC, hc⟩ := hd.count hB
  obtain ⟨F, hF, hf⟩ := eventually_ingham_moving_outer ha' hpay
  refine ⟨max C F, hC.trans (le_max_left _ _), ?_⟩
  filter_upwards [hc, hf, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with T hi ho hL hT hcap
  intro σ hs hlow
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hll := Real.log_nonneg hL
  have enlarge {D : ℝ} (hD : D ≤ max C F) :
      D * T * Real.log T * Real.exp (-(a * Real.log T) * (σ - 1 / 2) -
        r * Real.log (Real.log T)) ≤ max C F * T * Real.log T *
          Real.exp (-(a * Real.log T) * (σ - 1 / 2) - r * Real.log (Real.log T)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD ht.le) hl.le) (Real.exp_pos _).le
  rcases le_total (d * Real.log (Real.log T)) ((σ - 1 / 2) * Real.log T) with h | h
  · exact (ho σ hs h).trans (enlarge (le_max_right _ _))
  let v := 1 / 2 + B * Real.log (Real.log T) / Real.log T
  rw [← mul_div_assoc] at hcap
  have hv : v ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
    unfold v
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith only [hcap]⟩
  have he : (v - 1 / 2) * Real.log T = B * Real.log (Real.log T) := by
    unfold v
    field_simp
    <;> ring
  have hvs : v ≤ σ := by
    unfold v
    linarith only [(div_le_iff₀ hl).mpr hlow]
  apply ((rightInclusiveCount_antitone T hvs).trans (hi v hv he.le)).trans
  apply le_trans _ (enlarge (le_max_left _ _))
  rw [show 2 * (1 - v) = 1 - 2 * (v - 1 / 2) by ring,
    mul_assoc C, selberg_power_kernel_eq_exp T 2 v ht]
  have hx : -(2 * Real.log T) * (v - 1 / 2) ≤
      -(a * Real.log T) * (σ - 1 / 2) - r * Real.log (Real.log T) := by
    linarith only [he, mul_le_mul_of_nonneg_left h ha,
      mul_le_mul_of_nonneg_right hfreeze hll]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
    (show 0 ≤ C * T * Real.log T by positivity))
  exact le_of_eq (by ring)

/-- Full-strip one-log density from the same moving detector. Both payments
are exact at d = 3(B+1)/2 and a = 4B/(3(B+1)). -/
theorem MovingSlopeTwoExcess.uniform_overlap {B a d : ℝ} (hd : MovingSlopeTwoExcess B)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (ha' : a ≤ 4 / 3)
    (hfreeze : a * d ≤ 2 * B) (hpay : 2 ≤ (4 / 3 - a) * d) :
    UniformSelbergDensity a := by
  obtain ⟨C, hC, hc⟩ := hd.count hB
  obtain ⟨F, _, hf⟩ := hd.overlap (r := 0) (d := d) hB ha ha'
    (by simpa using hfreeze) (by simpa using hpay)
  have h : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T (max C F) a := by
    filter_upwards [hc, hf, eventually_gt_atTop (1 : ℝ),
      (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with T hnear hfar ht hcap
    intro σ hs
    have ht0 := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    have hp := Real.rpow_nonneg ht0.le (1 - a * (σ - 1 / 2))
    rcases le_total ((σ - 1 / 2) * Real.log T) (B * Real.log (Real.log T)) with hcut | hcut
    · rw [← mul_div_assoc] at hcap
      have htq := ((le_div_iff₀ hl).mpr hcut).trans hcap
      apply (hnear σ ⟨hs.1, by linarith only [htq]⟩ hcut).trans
      have hb : 2 * (1 - σ) ≤ 1 - a * (σ - 1 / 2) := by
        linarith only [mul_nonneg (sub_nonneg.mpr (show a ≤ 2 by linarith only [ha']))
          (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le hb) hC).trans
          (mul_le_mul_of_nonneg_right (le_max_left C F) hp)) hl.le
    · apply (hfar σ hs hcut).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C F) hp) hl.le)
      rw [zero_mul, sub_zero, mul_assoc F (T ^ _), selberg_power_kernel_eq_exp T a σ ht0]
      exact le_of_eq (by ring)
  obtain ⟨H, hH⟩ := eventually_atTop.1 h
  exact ⟨max C F, max 2 H, hC.trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
    fun T hT => hH T ((le_max_right _ _).trans hT)⟩

theorem MovingSlopeTwoExcess.density_100_div_89
    (hd : MovingSlopeTwoExcess (75 / 14)) : UniformSelbergDensity (100 / 89) :=
  hd.uniform_overlap (d := 267 / 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem MovingSlopeTwoExcess.thirteen_fifteenths
    (hd : MovingSlopeTwoExcess (13 / 7)) : UniformSelbergDensity (13 / 15) :=
  hd.uniform_overlap (d := 30 / 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The short detector length for the joint FMZ band. -/
def fmzOverlapWidth (q : ℕ) : ℝ := (5 * (q : ℝ) + 8) / 7

theorem fmzOverlapWidth_one : fmzOverlapWidth 1 = 13 / 7 := by
  norm_num [fmzOverlapWidth]

/-- Ingham takes over at 15(q+3)/14. The frozen count only needs to reach
(5q+8)/7, without any loss in the inverse-logarithmic error. -/
theorem MovingSlopeTwoExcess.fmz_outer {q : ℕ}
    (hd : MovingSlopeTwoExcess (fmzOverlapWidth q)) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      fmzOverlapWidth q * Real.log (Real.log T) ≤ t * Real.log T →
      strictTail T t ≤ 2 * F * T / (Real.log T) ^ q *
        Real.exp (-(2 / 5 * Real.log T) * t) := by
  obtain ⟨F, hF, hf⟩ := hd.overlap (d := 15 * ((q : ℝ) + 3) / 14) (r := (q : ℝ) + 1)
    (a := 2 / 5) (by unfold fmzOverlapWidth; positivity) (by norm_num) (by norm_num)
    (by unfold fmzOverlapWidth; linarith) (by linarith)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hf, eventually_gt_atTop (1 : ℝ)] with T h hT
  intro t ht hcut
  have hl := Real.log_pos hT
  have hu := h (1 / 2 + t) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    (by rw [show 1 / 2 + t - 1 / 2 = t by ring]; exact hcut)
  rw [strictTail_eq_twice_right T t ht.1]
  apply (mul_le_mul_of_nonneg_left ((rightStrictTail_le_inclusive T t).trans hu)
    (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [show 1 / 2 + t - 1 / 2 = t by ring, Real.exp_sub,
    show ((q : ℝ) + 1) * Real.log (Real.log T) =
      Real.log (Real.log T) * (q : ℝ) + Real.log (Real.log T) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hl, Real.rpow_natCast, Real.exp_log hl]
  exact le_of_eq (by field_simp <;> ring)

#print axioms MovingSlopeTwoExcess.density_100_div_89
#print axioms MovingSlopeTwoExcess.fmz_outer

end RiemannResearch.Analysis.ActualZeroOrdinate
