import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clipped kernel moments

Source: user-provided argument for the compact moment in the zeta simplicity
test. The reduction preserves the positive tail. Both moments are hypotheses.
-/

open MeasureTheory

namespace RiemannResearch.Analysis.ClippedKernelMoment
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {w v : α → ℝ} {L E : ℝ}

private theorem clip_integrable {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => max (f x) 0) μ := by
  have h : (fun x => max (f x) 0) = (fun x => (|f x| + f x) / 2) := by
    funext x
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      linarith
    · rw [max_eq_right hx, abs_of_nonpos hx]
      linarith
  rw [h]
  exact (hf.abs.add hf).div_const 2

/-- Exact balance for the opposite clips of the signed density. -/
theorem balance (Y : ℝ) (hw : Integrable w μ) (hv : Integrable v μ)
    (hm : (∫ x, w x ∂μ) = 2 * L) (he : (∫ x, v x ∂μ) = L - E) :
    (1 - 2 * Y) * L + (∫ x, max (Y * w x - v x) 0 ∂μ) =
      E + (∫ x, max (v x - Y * w x) 0 ∂μ) := by
  have h : (∫ x, max (Y * w x - v x) 0 ∂μ) -
      (∫ x, max (v x - Y * w x) 0 ∂μ) = Y * (2 * L) - (L - E) := by
    have hY : Integrable (fun x => Y * w x) μ := hw.const_mul Y
    have h₁ : Integrable (fun x => max (Y * w x - v x) 0) μ :=
      clip_integrable (hY.sub hv)
    have h₂ : Integrable (fun x => max (v x - Y * w x) 0) μ :=
      clip_integrable (hv.sub hY)
    rw [← integral_sub h₁ h₂]
    have hs : (fun x => max (Y * w x - v x) 0 - max (v x - Y * w x) 0) =
        (fun x => Y * w x - v x) := by
      funext x
      rcases le_total (v x) (Y * w x) with hx | hx
      · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
        linarith
    rw [hs, integral_sub hY hv, integral_const_mul, hm, he]
  linarith only [h]

/-- A positive upper tail makes the resulting defect bound strict. -/
theorem defect_lt (Y B : ℝ) (hw : Integrable w μ) (hv : Integrable v μ)
    (hm : (∫ x, w x ∂μ) = 2 * L) (he : (∫ x, v x ∂μ) = L - E)
    (ht : 0 < ∫ x, max (v x - Y * w x) 0 ∂μ)
    (hb : (1 - 2 * Y) * L + (∫ x, max (Y * w x - v x) 0 ∂μ) ≤ B) :
    E < B := by
  rw [balance Y hw hv hm he] at hb
  exact lt_of_lt_of_le (lt_add_of_pos_right E ht) hb

/-- Source: user-provided argument, ZS-02 paper-637. Keep both the weighted
Cauchy slack and the loss from discarding at most half the increment. -/
theorem credit_balance (x a W J : ℝ) :
    4 * (W * J) - x ^ 2 =
      4 * (W * J - (x - a) ^ 2) + (x - 2 * a) * (3 * x - 2 * a) := by
  ring

/-- Credit from the remaining increment after the split at the clip. -/
theorem tail_credit {x a W J : ℝ} (hx : 0 < x) (ha : a ≤ x / 2)
    (hJ : 0 < J) (hc : (x - a) ^ 2 ≤ W * J) : x ^ 2 / (4 * J) ≤ W := by
  have h₁ : 0 ≤ x - 2 * a := by linarith
  have h₂ : 0 ≤ 3 * x - 2 * a := by linarith
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hJ)).mpr
  linarith only [credit_balance x a W J, hc, mul_nonneg h₁ h₂]

/-- The strict tail beyond the credited piece allows equality in the budget. -/
theorem defect_lt_of_credit (Y B : ℝ) (hw : Integrable w μ) (hv : Integrable v μ)
    (hm : (∫ t, w t ∂μ) = 2 * L) (he : (∫ t, v t ∂μ) = L - E)
    {x a W J : ℝ} (hx : 0 < x) (ha : a ≤ x / 2)
    (hJ : 0 < J) (hc : (x - a) ^ 2 ≤ W * J)
    (ht : W < ∫ t, max (v t - Y * w t) 0 ∂μ)
    (hb : (1 - 2 * Y) * L + (∫ t, max (Y * w t - v t) 0 ∂μ) ≤ B + x ^ 2 / (4 * J)) :
    E < B := by
  rw [balance Y hw hv hm he] at hb
  linarith only [hb, ht, tail_credit hx ha hJ hc]

end RiemannResearch.Analysis.ClippedKernelMoment

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.balance

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.defect_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.defect_lt

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.credit_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.credit_balance

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.tail_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.tail_credit

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.defect_lt_of_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.defect_lt_of_credit
