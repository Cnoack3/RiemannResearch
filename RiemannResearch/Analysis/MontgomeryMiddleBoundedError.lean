import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryGapIntegratedCriterion
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# Bounded absolute error for each fixed wide middle interval

A logarithmic excess of the triangle gives a constant error for its
sharp slopes by summing the secant recursion. The constant is common
to all fixed widths at least one; the threshold in height can depend
on the width. The external analytic input is named explicitly.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

theorem gapWidth_cover {r : ℝ} (hr : 1 ≤ r) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ 2 ∧ ∃ n : ℕ, gapWidth a n = r := by
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (2:ℝ)^n := by positivity
  refine ⟨r/2^n,(one_le_div hp).mpr hl,(div_le_iff₀ hp).mpr ?_,n,div_mul_cancel₀ r hp.ne'⟩
  rw [pow_succ'] at hu
  exact hu.le

private theorem log_dyadic (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    Real.log (gapWidth a n + 2) ≤ (n:ℝ)+3 := by
  have h0 := gapWidth_pos (one_pos.trans_le ha) n
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have h1 : gapWidth a n + 2 ≤ 4*(2:ℝ)^n := by
    unfold gapWidth
    linarith only [hp,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^n)]
  apply (Real.log_le_log (by positivity) h1).trans
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) n)]

theorem WindowLogBound.slope_envelope (h : WindowLogBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ T : ℝ in atTop,
      |rightGapSlope T r - 2*r| ≤ B := by
  obtain ⟨C,hc,hw⟩ := h
  refine ⟨3+14*C,by positivity,?_⟩
  intro r hr
  obtain ⟨a,ha,hb,n,rfl⟩ := gapWidth_cover hr
  have ha0 := one_pos.trans_le ha
  have hu (j : ℕ) : ∀ᶠ T : ℝ in atTop,
      unfoldedWindowEnergy T (gapWidth a j) ≤ (gapWidth a j)^2 + C*((j:ℝ)+3) := by
    have ht : 1 ≤ gapWidth a j := one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    filter_upwards [hw _ ht] with T hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_dyadic j ha hb) hc.le))
  have hv (j : ℕ) : ∀ᶠ T : ℝ in atTop,
      (gapWidth a j)^2*slopeAllowance T a j + 2*C*((j:ℝ)+4) ≤
      (gapWidth a j)^2 + (2+14*C)*gapWidth a j := by
    induction j with
    | zero =>
      filter_upwards [hu 0] with T h0
      rw [gapWidth_zero,Nat.cast_zero] at h0
      rw [gapWidth_zero,slopeAllowance,windowRatio,
        show a^2*(2*(unfoldedWindowEnergy T a/a^2)) = 2*unfoldedWindowEnergy T a by field_simp,
        Nat.cast_zero]
      nlinarith only [h0,mul_le_mul_of_nonneg_left hb ha0.le,mul_le_mul_of_nonneg_left ha hc.le]
    | succ j ih =>
      filter_upwards [ih,hu j] with T h1 h2
      have hp := gapWidth_pos ha0 j
      rw [gapWidth_succ,slopeAllowance,Nat.cast_succ,
        show (2*gapWidth a j)^2*((slopeAllowance T a j + windowRatio T (gapWidth a j))/2) =
          2*((gapWidth a j)^2*slopeAllowance T a j)+2*unfoldedWindowEnergy T (gapWidth a j) by
            unfold windowRatio
            field_simp]
      linarith only [h1,h2]
  have hp := gapWidth_pos ha0 n
  filter_upwards [hu n,hv n,eventually_gt_atTop (1:ℝ),
    eventually_physicalTriangle_ge_sq_sub (show 0 < 2*gapWidth a n by positivity) hp]
      with T h1 h2 ht h3
  change (2*gapWidth a n)^2-gapWidth a n ≤ unfoldedWindowEnergy T (2*gapWidth a n) at h3
  obtain ⟨hl,hh⟩ := gapSlacks_le ht ha0 n (le_refl (gapWidth a n))
  rw [leftSlack,sub_self,energy_zero_full] at hl
  rw [rightSlack,← two_mul] at hh
  have he : 0 ≤ C*((n:ℝ)+5) := by positivity
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hp).mp <;>
    linarith only [hl,hh,h1,h2,h3,he,hp]

theorem WindowLogBound.middle_bounded_error (h : WindowLogBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ T : ℝ in atTop,
      |middleMass T r - r| ≤ B := by
  obtain ⟨B,hb,hh⟩ := h.slope_envelope
  refine ⟨B,hb,?_⟩
  intro r hr
  filter_upwards [hh r hr,hh (2*r) (by linarith)] with T h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,middleMass_eq_slopes T r]

end RiemannResearch.Analysis.MontgomeryPositiveGap
