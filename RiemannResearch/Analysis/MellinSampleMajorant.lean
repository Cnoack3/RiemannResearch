import RiemannResearch.Analysis.XiOverlapKernel
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous majorant for counts in symmetric intervals

Source: *Mellin sampling at zeta ordinates*, page 7, local count
control. The compactified Cauchy coordinate permits uniform approximation.
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.MellinSampleCauchy

def compactCoord (x : ℝ) : unitInterval :=
  ⟨XiOverlap.K 1 x, (XiOverlap.K_pos one_pos x).le, by
    unfold XiOverlap.K
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]⟩

theorem majorant {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ f : C(unitInterval, ℝ),
      (∀ x, 0 ≤ XiOverlap.K 1 x * f (compactCoord x)) ∧
      (∀ x, |x| ≤ δ → 1 ≤ XiOverlap.K 1 x * f (compactCoord x)) ∧
      (∫ x : ℝ, XiOverlap.K 1 x * f (compactCoord x)) ≤ 2*δ+ε := by
  let D := δ + ε/2
  have hD : δ < D := by unfold D; linarith
  let a := XiOverlap.K 1 D
  let b := XiOverlap.K 1 δ
  have ha : 0 < a := XiOverlap.K_pos one_pos _
  have hab : a < b := by
    unfold a b XiOverlap.K
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  let f : C(unitInterval, ℝ) :=
    ⟨fun x => min 1 (max 0 (((x:ℝ) - a)/(b-a))) / max a (x:ℝ), by
      have h1 : Continuous (fun x : unitInterval => (x:ℝ)) := continuous_subtype_val
      exact (continuous_const.min (continuous_const.max
        ((h1.sub continuous_const).div_const _))).div (continuous_const.max h1)
          (fun x => (lt_of_lt_of_le ha (le_max_left _ _)).ne')⟩
  have hl (x : ℝ) : 0 ≤ XiOverlap.K 1 x * f (compactCoord x) := by
    have hp := XiOverlap.K_pos one_pos x
    change 0 ≤ XiOverlap.K 1 x *
      (min 1 (max 0 ((XiOverlap.K 1 x - a)/(b-a))) / max a (XiOverlap.K 1 x))
    exact mul_nonneg hp.le (div_nonneg (le_min zero_le_one (le_max_left _ _))
      (ha.le.trans (le_max_left _ _)))
  refine ⟨f,hl,?_,?_⟩
  · intro x hx
    have hk : b ≤ XiOverlap.K 1 x := by
      unfold b XiOverlap.K
      apply one_div_le_one_div_of_le (by positivity)
      have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hh
      linarith
    have h1 : 1 ≤ (XiOverlap.K 1 x - a)/(b-a) :=
      (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
    change 1 ≤ XiOverlap.K 1 x *
      (min 1 (max 0 ((XiOverlap.K 1 x - a)/(b-a))) / max a (XiOverlap.K 1 x))
    rw [min_eq_left (h1.trans (le_max_right _ _)), max_eq_right (hab.le.trans hk),
      mul_one_div, div_self (XiOverlap.K_pos one_pos x).ne']
  · let E := Icc (-D) D
    have hi : Integrable (E.indicator (fun _ : ℝ => (1:ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have hc : Continuous compactCoord := (XiOverlap.K_cont one_pos).subtype_mk _
    have hu (x : ℝ) :
        XiOverlap.K 1 x * f (compactCoord x) ≤ E.indicator (fun _ : ℝ => (1:ℝ)) x := by
      change XiOverlap.K 1 x *
        (min 1 (max 0 ((XiOverlap.K 1 x - a)/(b-a))) / max a (XiOverlap.K 1 x)) ≤ _
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, ← mul_div_assoc, div_le_iff₀ (ha.trans_le (le_max_left _ _)),
          one_mul]
        exact (mul_le_of_le_one_right (XiOverlap.K_pos one_pos x).le
          (min_le_left _ _)).trans (le_max_right _ _)
      · have hx' : D < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
        have hk : XiOverlap.K 1 x ≤ a := by
          unfold a XiOverlap.K
          apply one_div_le_one_div_of_le (by positivity)
          have hh := pow_le_pow_left₀ (by linarith : 0 ≤ D) hx'.le 2
          rw [sq_abs] at hh
          linarith
        rw [indicator_of_notMem hx, max_eq_left (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hk) (sub_nonneg.mpr hab.le))]
        simp
    have hfi : Integrable (fun x : ℝ => XiOverlap.K 1 x * f (compactCoord x)) :=
      hi.mono' ((XiOverlap.K_cont one_pos).mul (f.continuous.comp hc)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hl x)]; exact hu x)
    apply (integral_mono hfi hi hu).trans
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      smul_eq_mul, mul_one]
    unfold D
    exact max_le (by linarith) (by linarith)

end RiemannResearch.Analysis.MellinSampleCauchy
