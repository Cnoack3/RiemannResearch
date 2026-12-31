import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A circle avoiding the upper poles quantitatively

Averaging the logarithm of a product over the radius gives a bound
exponential in the number of factors. No separation is imposed on the
distances, and indices with the same location are retained.
-/
noncomputable section
open Set MeasureTheory Filter Real
namespace RiemannResearch.Analysis.MellinSampleOscillation

private theorem log_floor {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x*log x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have ht := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at ht
  have he := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at he
  linarith

private def clampRadius (x : ℝ) := max (1/4) (min (1/2) x)

private theorem shifted_log (x : ℝ) :
    IntervalIntegrable (fun r => log (r - x)) volume (1/4) (1/2) := by
  simpa only [sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := 1/4-x) (b := 1/2-x)).comp_sub_right x

private theorem log_lower (x : ℝ) :
    -3 ≤ ∫ r in (1/4:ℝ)..(1/2), log (r - clampRadius x) := by
  let d := clampRadius x
  have ha : 1/4 ≤ d := le_max_left _ _
  have hb : d ≤ 1/2 := max_le (by norm_num) (min_le_left _ _)
  change -3 ≤ ∫ r in (1/4:ℝ)..(1/2), log (r - d)
  rw [intervalIntegral.integral_comp_sub_right, integral_log,
    show 1/4-d = -(d-1/4) by ring, log_neg_eq_log]
  linarith only [log_floor (sub_nonneg.mpr ha),log_floor (sub_nonneg.mpr hb)]

theorem choose_radius {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    ∃ r ∈ Icc (1/4:ℝ) (1/2), ∃ w : ι → ℝ, (∀ i ∈ s, 0 < w i ∧ w i ≤ |r-d i|) ∧
      -(16 * (s.card:ℝ) + 1) ≤ ∑ i ∈ s, log (w i) := by
  classical
  let g : ι → ℝ → ℝ := fun i r => log (r - clampRadius (d i))
  let B := -(16 * (s.card:ℝ) + 1)
  have hint (i : ι) (_ : i ∈ s) : IntervalIntegrable (g i) volume (1/4) (1/2) :=
    shifted_log _
  by_contra he
  have hle : (∫ r in (1/4:ℝ)..(1/2), ∑ i ∈ s, g i r) ≤
      ∫ _r in (1/4:ℝ)..(1/2), B := by
    have hi : IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume (1/4) (1/2) := by
      have hsum := IntervalIntegrable.sum s hint
      rw [show (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, g i by ext; simp]
      exact hsum
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num) hi intervalIntegrable_const
    have he' : ∀ᵐ r : ℝ, r ∉ s.image (fun i => clampRadius (d i)) :=
      measure_eq_zero_iff_ae_notMem.mp
        ((s.image (fun i => clampRadius (d i))).finite_toSet.countable.measure_zero volume)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae he'] with r hr hf
    change (∑ i ∈ s, g i r) ≤ B
    by_contra! h
    refine he ⟨r,hr,fun i => |r-clampRadius (d i)|,?_,?_⟩
    · intro i hi
      have hn : r ≠ clampRadius (d i) :=
        fun hh => hf (Finset.mem_image.mpr ⟨i,hi,hh.symm⟩)
      refine ⟨abs_pos.mpr (sub_ne_zero.mpr hn),?_⟩
      change |r - clampRadius (d i)| ≤ |r-d i|
      unfold clampRadius
      rcases le_total (d i) (1/4) with h1|h1
      · rw [min_eq_right (show d i ≤ 1/2 by linarith), max_eq_left h1,
          abs_of_nonneg (sub_nonneg.mpr hr.1),abs_of_nonneg (sub_nonneg.mpr (h1.trans hr.1))]
        linarith
      rcases le_total (d i) (1/2) with h2|h2
      · rw [min_eq_right h2,max_eq_right h1]
      · rw [min_eq_left h2,max_eq_right (by norm_num),abs_of_nonpos (sub_nonpos.mpr hr.2),
          abs_of_nonpos (sub_nonpos.mpr (hr.2.trans h2))]
        linarith
    · simp only [log_abs]
      exact h.le
  rw [intervalIntegral.integral_finsetSum hint,intervalIntegral.integral_const,smul_eq_mul] at hle
  have hl := Finset.sum_le_sum (s := s) (fun i _ => log_lower (d i))
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  unfold g B at hle
  linarith [Nat.cast_nonneg (α := ℝ) s.card]

end RiemannResearch.Analysis.MellinSampleOscillation
