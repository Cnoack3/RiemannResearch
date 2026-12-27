import RiemannResearch.Analysis.TwinOccurrenceMoment
import RiemannResearch.Analysis.TwinLogSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit comparison of the finite-scale background with its limit -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.TwinLogFilter

def c₀ : ℝ := 25/32 - Real.log (17/7)/4

def background (L : ℝ) (k : ℕ) :=
  ∫ t in (1:ℝ)..3/2, (5*t/4-diagonalMoment k/2) / (1+Real.log t/L)^2

private def baseDensity (t : ℝ) := 5*t/4-Real.log (17/7)/2

private theorem base_int : (∫ t in (1:ℝ)..3/2, baseDensity t) = c₀ := by
  unfold baseDensity c₀
  simp_rw [show ∀ t : ℝ, 5*t/4 = (5/4)*t by intro t; ring]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id]
  ring

private theorem ratio_gap {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1 / 2) :
    r ≤ 1 - 1/(1+r)^2 ∧ 1 - 1/(1+r)^2 ≤ 2*r := by
  have h : 0 < (1+r)^2 := by positivity
  constructor
  · rw [le_sub_comm, div_le_iff₀ h]
    nlinarith [mul_nonneg hr (show 0 ≤ 1-r-r^2 by nlinarith)]
  · rw [sub_le_comm, le_div_iff₀ h]
    nlinarith [pow_nonneg hr 3]

private theorem density_gap {t L : ℝ} {k : ℕ} (ht : t ∈ Icc (1 : ℝ) (3 / 2))
    (hL : 1 ≤ L) (hk : 0 < k) :
    (t-1)/(3*L) ≤ baseDensity t - (5*t/4-diagonalMoment k/2)/(1+Real.log t/L)^2 ∧
    baseDensity t - (5*t/4-diagonalMoment k/2)/(1+Real.log t/L)^2 ≤
      2/L + 1/(192*k) := by
  have hp : 0 < L := by linarith
  have ht₁ := ht.1
  have ht₂ := ht.2
  have htp : 0 < t := by linarith
  have hlog : 2/3*(t-1) ≤ Real.log t := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos htp)
    rw [le_sub_comm, ← one_div, div_le_iff₀ htp]
    nlinarith
  have hlu : Real.log t ≤ 1/2 := by linarith [Real.log_le_sub_one_of_pos htp]
  have hr : 0 ≤ Real.log t/L := div_nonneg (Real.log_nonneg ht₁) hp.le
  have hu : Real.log t/L ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  have hb : 1/2 ≤ baseDensity t := by
    unfold baseDensity
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 17/7)]
  have hb' : baseDensity t ≤ 2 := by
    unfold baseDensity
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 17/7)]
  obtain ⟨hg,hg'⟩ := ratio_gap hr hu
  obtain ⟨hv,hv'⟩ := diagonalMoment_bounds hk
  let d := diagonalMoment k - Real.log (17/7)
  have hd : 0 ≤ d := le_trans (by positivity) hv
  have he : baseDensity t - (5*t/4-diagonalMoment k/2)/(1+Real.log t/L)^2 =
      baseDensity t * (1-1/(1+Real.log t/L)^2) + d/2 * (1/(1+Real.log t/L)^2) := by
    unfold d baseDensity
    ring
  rw [he]
  constructor
  · refine le_add_of_le_of_nonneg (le_trans ?_ (mul_le_mul hb hg hr (by linarith))) (by positivity)
    field_simp
    linarith
  · apply add_le_add
    · refine le_trans (mul_le_mul hb' hg' (by linarith) (by norm_num)) ?_
      field_simp
      linarith
    · calc
        _ ≤ d/2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by
          rw [show (1:ℝ)/(192*k) = (1/(96*k))/2 by field_simp; norm_num]
          exact (mul_one _).le.trans (div_le_div_of_nonneg_right hv' (by norm_num))

theorem background_bounds {L : ℝ} {k : ℕ} (hL : 1 ≤ L) (hk : 0 < k) :
    1/(24*L) ≤ c₀ - background L k ∧
    c₀ - background L k ≤ 1/L + 1/(384*k) := by
  have hp : 0 < L := by linarith
  have hi : IntervalIntegrable (fun t => (5*t/4-diagonalMoment k/2)/(1+Real.log t/L)^2)
      volume 1 (3/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3/2)]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · have hl : ContinuousOn Real.log (Icc (1 : ℝ) (3 / 2)) :=
        Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]
      exact (continuousOn_const.add (hl.div_const _)).pow _
    · intro t ht
      have hl := Real.log_nonneg ht.1
      positivity
  have ib : IntervalIntegrable baseDensity volume 1 (3/2) :=
    (show Continuous baseDensity by unfold baseDensity; fun_prop).intervalIntegrable _ _
  rw [← base_int, background, ← intervalIntegral.integral_sub ib hi]
  constructor
  · have hl : (∫ t in (1:ℝ)..3/2, (t-1)/(3*L)) = 1/(24*L) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
        intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hl]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop) (ib.sub hi)
      (fun _ ht => (density_gap ht hL hk).1)
  · have hu : (∫ _t in (1:ℝ)..3/2, 2/L + 1/(192*k)) = 1/L + 1/(384*k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hu]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (ib.sub hi) intervalIntegrable_const (fun _ ht => (density_gap ht hL hk).2)

theorem degree_ge_log {X : ℝ} (h : 1 ≤ Real.log X) : Real.log X ≤ degree X := by
  refine le_trans ?_ (Nat.le_ceil (3 * Real.logb 2 X))
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end RiemannResearch.Analysis.TwinLogFilter
