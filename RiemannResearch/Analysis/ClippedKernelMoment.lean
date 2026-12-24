import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith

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

end RiemannResearch.Analysis.ClippedKernelMoment

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.balance

/-- info: 'RiemannResearch.Analysis.ClippedKernelMoment.defect_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelMoment.defect_lt
