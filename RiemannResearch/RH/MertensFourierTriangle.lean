import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped Interval

noncomputable section

namespace RiemannResearch.RH.MertensWeightedEnergy

/-!
# Finite triangular convolution identity

Source: the user's finite Fourier argument in the last section of
`THEOREM_CATALOG_MERTENS_SPARSE_20261226.md`. This identity permits a
locally bounded Mertens factor with no assumption about its transform.
-/

/-- Fubini and translation on the finite triangle `0 ≤ u ≤ t ≤ Y`.
The hypotheses apply to twisted factors as well. -/
theorem finite_triangle_convolution {Y : ℝ} (hY : 0 ≤ Y)
    (f g w : ℝ → ℂ) (hf : Measurable f) (hg : Measurable g) (hw : Continuous w)
    {A B : ℝ} (hf' : ∀ u ∈ Icc 0 Y, ‖f u‖ ≤ A) (hg' : ∀ v ∈ Icc 0 Y, ‖g v‖ ≤ B) :
    (∫ t in (0 : ℝ)..Y, (∫ u in (0 : ℝ)..t, f u * g (t - u)) * w t) =
      ∫ u in (0 : ℝ)..Y, f u * (∫ v in (0 : ℝ)..(Y - u), g v * w (u + v)) := by
  let T (t u : ℝ) : ℂ := if u ≤ t then f u * g (t - u) * w t else 0
  have hm : Measurable (Function.uncurry T) := by
    unfold Function.uncurry T
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (((hf.comp measurable_snd).mul
        (hg.comp (measurable_fst.sub measurable_snd))).mul (hw.measurable.comp measurable_fst))
      measurable_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn : ContinuousOn w (Icc (0 : ℝ) Y))
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf' 0 ⟨le_rfl, hY⟩)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg' 0 ⟨le_rfl, hY⟩)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hY⟩)
  let μ := volume.restrict (Ioc (0 : ℝ) Y)
  have hi : Integrable (Function.uncurry T) (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (A * B * C) ?_
    unfold μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have ht : p.1 ∈ Ioc 0 Y := hp.1
    have hu : p.2 ∈ Ioc 0 Y := hp.2
    change ‖T p.1 p.2‖ ≤ _
    unfold T
    split
    · rename_i hut
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hf' _ ⟨hu.1.le, hu.2⟩)
        (hg' _ ⟨sub_nonneg.mpr hut, (sub_le_self _ hu.1.le).trans ht.2⟩) (norm_nonneg _) hA)
        (hC _ ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (mul_nonneg hA hB)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hA hB) hc
  rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hY]
  calc
    _ = ∫ t in Ioc (0 : ℝ) Y, ∫ u in Ioc (0 : ℝ) Y, T t u := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      dsimp only
      rw [intervalIntegral.integral_of_le ht.1.le, ← integral_mul_const]
      have he : T t = (Iic t).indicator (fun u => f u * g (t - u) * w t) := by
        funext u
        simp only [T, Set.indicator, mem_Iic]
      have hs : Ioc (0 : ℝ) Y ∩ Iic t = Ioc 0 t := by
        ext u
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
      rw [he, setIntegral_indicator measurableSet_Iic, hs]
    _ = ∫ u in Ioc (0 : ℝ) Y, ∫ t in Ioc (0 : ℝ) Y, T t u :=
      integral_integral_swap hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro u hu
      dsimp only
      have he : (fun t => T t u) =
          (Ici u).indicator (fun t => f u * g (t - u) * w t) := by
        funext t
        simp only [T, Set.indicator, mem_Ici]
      have hs : Ioc (0 : ℝ) Y ∩ Ici u = Icc u Y := by
        ext t
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
      rw [he, setIntegral_indicator measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hu.2]
      have hs' := intervalIntegral.integral_comp_add_left
        (fun t => f u * g (t - u) * w t) u (a := 0) (b := Y - u)
      rw [add_zero, show u + (Y - u) = Y by linarith] at hs'
      rw [← hs']
      simp only [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2), add_sub_cancel_left,
        mul_assoc, integral_const_mul]

end RiemannResearch.RH.MertensWeightedEnergy
end
