import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini on clipped moving height windows

This geometric statement retains the complete center of a window even
when its first or last segment is clipped against the outer endpoints.
The joint integrand is continuous on a compact rectangle. Its restriction
to the closed band is therefore integrable for the product measure.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeBoundaryMask

def lower (A h c : ℝ) : ℝ := max A (c - h)
def upper (B h c : ℝ) : ℝ := min B (c + h)

theorem clipped_order {A B h c : ℝ} (hAB : A ≤ B) (hh : 0 ≤ h)
    (hc : c ∈ Icc (A - h) (B + h)) : lower A h c ≤ upper B h c := by
  unfold lower upper
  exact max_le (le_min hAB (by linarith [hc.1])) (le_min (by linarith [hc.2]) (by linarith))

/-- Fubini for every integral over the clipped moving windows, including
integrability of the outer center variable. -/
theorem clipped_integral_fubini {A B h : ℝ} (hAB : A ≤ B) (hh : 0 ≤ h) (F : ℝ → ℝ → ℂ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      ((Icc (A - h) (B + h)).prod (Icc A B))) :
    IntervalIntegrable (fun c => ∫ t in lower A h c..upper B h c, F c t)
        volume (A - h) (B + h) ∧
      (∫ c in A - h..B + h, ∫ t in lower A h c..upper B h c, F c t) =
        (∫ t in A..B, ∫ c in t - h..t + h, F c t) := by
  classical
  let J := Icc (A - h) (B + h)
  let T := Icc A B
  let S : Set (ℝ × ℝ) := (J.prod T) ∩ {p | |p.1 - p.2| ≤ h}
  let G : ℝ × ℝ → ℂ := S.indicator (fun p => F p.1 p.2)
  have hJ : A - h ≤ B + h := by linarith
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
  have hG : Integrable G ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    ((hF.mono inter_subset_left).integrableOn_compact hS).integrable_indicator hS.measurableSet
  have rowMem (c : ℝ) (hc : c ∈ J) (t : ℝ) :
      (c, t) ∈ S ↔ t ∈ Icc (lower A h c) (upper B h c) := by
    change ((c ∈ J ∧ t ∈ Icc A B) ∧ |c - t| ≤ h) ↔ _
    rw [abs_le]
    simp only [hc, true_and, mem_Icc, lower, upper, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlo, hhi⟩
      exact ⟨⟨ha, by linarith⟩, hb, by linarith⟩
    · rintro ⟨⟨ha, hlo⟩, hb, hhi⟩
      exact ⟨⟨ha, hb⟩, by linarith, by linarith⟩
  have colMem (t : ℝ) (ht : t ∈ T) (c : ℝ) :
      (c, t) ∈ S ↔ c ∈ Icc (t - h) (t + h) := by
    change ((c ∈ J ∧ t ∈ T) ∧ |c - t| ≤ h) ↔ _
    rw [abs_le]
    simp only [ht, and_true, mem_Icc, J]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩
  have row (c : ℝ) : (∫ t : ℝ, G (c, t)) =
      J.indicator (fun x => ∫ t in lower A h x..upper B h x, F x t) c := by
    by_cases hc : c ∈ J
    · rw [Set.indicator_of_mem hc]
      have hf : (fun t => G (c, t)) = (Icc (lower A h c) (upper B h c)).indicator (F c) := by
        funext t
        by_cases ht : t ∈ Icc (lower A h c) (upper B h c)
        · simp [G, ht, (rowMem c hc t).mpr ht]
        · have hn : (c,t) ∉ S := fun h => ht ((rowMem c hc t).mp h)
          simp [G, ht, hn]
      rw [hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (clipped_order hAB hh hc)]
    · rw [Set.indicator_of_notMem hc]
      have he (t : ℝ) : (c, t) ∉ S := fun z => hc z.1.1
      simp [G, he]
  have col (t : ℝ) : (∫ c : ℝ, G (c, t)) =
      T.indicator (fun y => ∫ c in y - h..y + h, F c y) t := by
    by_cases ht : t ∈ T
    · rw [Set.indicator_of_mem ht]
      have hf : (fun c => G (c, t)) = (Icc (t - h) (t + h)).indicator (fun c => F c t) := by
        funext c
        by_cases hc : c ∈ Icc (t - h) (t + h)
        · simp [G, hc, (colMem t ht c).mpr hc]
        · have hn : (c,t) ∉ S := fun h => hc ((colMem t ht c).mp h)
          simp [G, hc, hn]
      rw [hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith : t - h ≤ t + h)]
    · rw [Set.indicator_of_notMem ht]
      have he (c : ℝ) : (c, t) ∉ S := fun z => ht z.1.2
      simp [G, he]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mpr
    have hr : Integrable (J.indicator (fun c => ∫ t in lower A h c..upper B h c, F c t)) :=
      hG.integral_prod_left.congr (ae_of_all _ row)
    exact ((integrable_indicator_iff measurableSet_Icc).mp hr).mono_set Ioc_subset_Icc_self
  · have swap := integral_integral_swap (f := fun c t => G (c, t)) hG
    simp_rw [row, col] at swap
    rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc] at swap
    simpa only [intervalIntegral.integral_of_le hJ, intervalIntegral.integral_of_le hAB] using swap

end RiemannResearch.Analysis.PrimeBoundaryMask
