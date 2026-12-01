import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A stationary unit-intensity process with double points

Use a uniform phase u in the unit interval. The two labels (k, 0) and (k, 1)
are at 2(u - k), so the physical shift 2u is uniform over a period.
All interval counts refer to half-open intervals [a, b). Stationarity is
stated jointly for arbitrary tests of the whole family of interval counts.
Source: user-provided doubled-lattice example.
-/

noncomputable section
open MeasureTheory Set

namespace RiemannResearch.Analysis.StationaryDoubledLattice

def site (u : ℝ) (i : ℤ × Fin 2) : ℝ := 2 * (u - i.1)

theorem site_eq_iff (u : ℝ) (i j : ℤ × Fin 2) : site u i = site u j ↔ i.1 = j.1 := by
  unfold site
  constructor
  · intro h
    exact_mod_cast (show (i.1 : ℝ) = j.1 by linarith)
  · intro h
    rw [h]

/-- The entire fibre of an occupied site consists of its two labels. -/
theorem site_fibre (u : ℝ) (i : ℤ × Fin 2) :
    {j | site u j = site u i} = {(i.1, 0), (i.1, 1)} := by
  ext j
  rcases j with ⟨k, l⟩
  simp only [Set.mem_ofPred_eq, site_eq_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  fin_cases l <;> simp

def labelsIn (u a b : ℝ) : Finset (ℤ × Fin 2) :=
  (Finset.Ioc ⌊u - b / 2⌋ ⌊u - a / 2⌋) ×ˢ Finset.univ

theorem mem_labelsIn (u a b : ℝ) (i : ℤ × Fin 2) :
    i ∈ labelsIn u a b ↔ site u i ∈ Ico a b := by
  simp only [labelsIn, Finset.mem_product, Finset.mem_Ioc, Finset.mem_univ, and_true,
    Int.floor_lt, Int.le_floor, Set.mem_Ico, site]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

def windowCount (u a b : ℝ) : ℕ := (labelsIn u a b).card

private theorem windowCount_eq (u a b : ℝ) :
    windowCount u a b = (⌊u - a / 2⌋ - ⌊u - b / 2⌋).toNat * 2 := by
  simp [windowCount, labelsIn]

private theorem count_periodic (a b : ℝ) : Function.Periodic (fun u => windowCount u a b) 1 := by
  intro u
  simp only [windowCount_eq, show u + 1 - a / 2 = u - a / 2 + 1 by ring,
    show u + 1 - b / 2 = u - b / 2 + 1 by ring, Int.floor_add_one, add_sub_add_right_eq_sub]

private theorem mean_translate (g : ℝ → ℝ) (hg : Function.Periodic g 1) (d : ℝ) :
    (∫ u in (0:ℝ)..1, g (u + d)) = ∫ u in (0:ℝ)..1, g u := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hg.intervalIntegral_add_eq d 0

/-- Translation invariance of the joint interval-count law. Taking event
indicators gives equality of all finite-dimensional count probabilities. -/
theorem stationary (s : ℝ) (F : (ℝ → ℝ → ℕ) → ℝ) :
    (∫ u in (0:ℝ)..1, F (fun a b => windowCount u (a + s) (b + s))) =
      ∫ u in (0:ℝ)..1, F (windowCount u) := by
  have he (u : ℝ) : (fun a b => windowCount u (a + s) (b + s)) = windowCount (u + -(s / 2)) := by
    funext a b
    simp only [windowCount_eq]
    rw [show u - (a + s) / 2 = u + -(s / 2) - a / 2 by ring,
      show u - (b + s) / 2 = u + -(s / 2) - b / 2 by ring]
  simp_rw [he]
  apply mean_translate (fun u => F (windowCount u)) _ (-(s / 2))
  intro u
  exact congrArg F (funext fun a => funext fun b => count_periodic a b u)

private theorem measurable_counts (s : ℝ) :
    Measurable (fun u a b : ℝ => windowCount u (a + s) (b + s)) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  simp only [windowCount_eq]
  fun_prop

/-- Equality of the pushforward laws under every real translation, for the
uniform probability measure on a unit interval of phases. -/
theorem stationary_law (s : ℝ) :
    (volume.restrict (Ioc (0:ℝ) 1)).map (fun u a b => windowCount u (a + s) (b + s)) =
      (volume.restrict (Ioc (0:ℝ) 1)).map windowCount := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let Y := fun (u a b : ℝ) => windowCount u (a + s) (b + s)
  have hY : Measurable Y := measurable_counts s
  have hX : Measurable windowCount := by simpa using measurable_counts 0
  ext B hB
  rw [Measure.map_apply hY hB, Measure.map_apply hX hB]
  change μ (Y ⁻¹' B) = μ (windowCount ⁻¹' B)
  have hfin : μ univ < ⊤ := by simp [μ, Real.volume_Ioc]
  apply (measureReal_eq_measureReal_iff ((measure_mono (subset_univ _)).trans_lt hfin).ne
    ((measure_mono (subset_univ _)).trans_lt hfin).ne).mp
  rw [← integral_indicator_one (hY hB), ← integral_indicator_one (hX hB)]
  have he := stationary s (B.indicator (fun _ => (1:ℝ)))
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at he
  simpa only [Y, μ, Set.indicator, Set.mem_preimage, Pi.one_apply] using he

private theorem fract_integrable (d : ℝ) :
    IntervalIntegrable (fun u : ℝ => Int.fract (u + d)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply (integrableOn_const (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    ((measurable_id.add_const d).fract.aestronglyMeasurable)
  filter_upwards with u
  simpa [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg (u + d))] using (Int.fract_lt_one (u + d)).le

/-- The expected number of labels in each interval equals its length. -/
theorem unit_intensity {a b : ℝ} (hab : a ≤ b) :
    (∫ u in (0:ℝ)..1, (windowCount u a b : ℝ)) = b - a := by
  have he (u : ℝ) : (windowCount u a b : ℝ) =
      (b - a) + 2 * Int.fract (u + -(b / 2)) - 2 * Int.fract (u + -(a / 2)) := by
    have h : ⌊u - b / 2⌋ ≤ ⌊u - a / 2⌋ := Int.floor_mono (by linarith)
    rw [windowCount_eq, Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]
    simp only [Int.fract, ← sub_eq_add_neg]
    ring
  have hp : Function.Periodic (fun x : ℝ => Int.fract x) 1 := fun x => Int.fract_add_one x
  simp_rw [he]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mean_translate _ hp, mean_translate _ hp, intervalIntegral.integral_const]
  · simp
  · exact intervalIntegrable_const
  · exact (fract_integrable _).const_mul _
  · exact intervalIntegrable_const.add ((fract_integrable _).const_mul _)
  · exact (fract_integrable _).const_mul _

/-- For width at most two, a half-open interval meets at most one lattice site. -/
theorem small_window_count_zero_or_two (u a b : ℝ) (h : b - a ≤ 2) :
    windowCount u a b = 0 ∨ windowCount u a b = 2 := by
  have hfloor : ⌊u - a / 2⌋ ≤ ⌊u - b / 2⌋ + 1 := calc
    _ ≤ ⌊u - b / 2 + 1⌋ := Int.floor_mono (by linarith)
    _ = _ := Int.floor_add_one _
  simp only [windowCount, labelsIn, Finset.card_product, Int.card_Ioc, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- In this stationary comparison law the first-moment crowding bound is
attained, even with a fourth moment linear in the width. -/
theorem small_window_crowding_and_fourth {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    (∫ u in (0 : ℝ)..1, if 1 < windowCount u 0 s then (1 : ℝ) else 0) = s / 2 ∧
      (∫ u in (0 : ℝ)..1, (windowCount u 0 s : ℝ) ^ 4) = 8 * s := by
  have hm := unit_intensity (a := 0) (b := s) hs
  rw [sub_zero] at hm
  have hc (u : ℝ) := small_window_count_zero_or_two u 0 s (by simpa using hs2)
  constructor
  · have he (u : ℝ) : (if 1 < windowCount u 0 s then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) * (windowCount u 0 s : ℝ) := by
      rcases hc u with h | h <;> norm_num [h]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, hm]
    ring
  · have he (u : ℝ) : (windowCount u 0 s : ℝ) ^ 4 = 8 * (windowCount u 0 s : ℝ) := by
      rcases hc u with h | h <;> norm_num [h]
    simp_rw [he]
    exact (intervalIntegral.integral_const_mul ..).trans (congrArg (8 * ·) hm)

end RiemannResearch.Analysis.StationaryDoubledLattice
