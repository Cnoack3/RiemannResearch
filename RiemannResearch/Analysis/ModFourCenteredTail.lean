import RiemannResearch.Analysis.ModFourFiniteMellin

/-!
# A centered Mellin tail for the primitive character modulo four

On the reciprocal interval (1/3,1] the actual summatory character is one.
On the complementary interval, subtracting one half leaves absolute value
one half. Direct Mellin integration applies also on the critical line.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.ImprimitiveEuler.ModFourTrial
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman

/-- The first nonempty finite head at the physical cutoff three. -/
theorem centered_tail_bound {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    ‖chiFour.LFunction s - (1 - ((1 / 3 : ℝ) : ℂ) ^ s / 2)‖ ≤
      ‖s‖ * ((1 / 3 : ℝ) ^ s.re / (2 * s.re)) := by
  have head : centeredHead s 1 = 1 - ((1 / 3 : ℝ) : ℂ)^s / 2 := by
    norm_num [centeredHead, cellBit, oddEdge] <;> ring
  have h := centeredHead_error hs hs' 1
  rw [head, show oddEdge 1 = 1 / 3 by norm_num [oddEdge]] at h
  exact h

/-- Every zero in the open strip satisfies this quantitative inequality. -/
theorem zero_centered_tail_floor {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) :
    1 ≤ (1 / 3 : ℝ) ^ s.re * (1 + ‖s‖ / s.re) / 2 := by
  let z : ℂ := ((1 / 3 : ℝ) : ℂ) ^ s / 2
  have hc := centered_tail_bound hs hs'
  change ‖chiFour.LFunction s - (1 - z)‖ ≤ _ at hc
  rw [hz, zero_sub, norm_neg] at hc
  have hn : ‖z‖ = (1 / 3 : ℝ) ^ s.re / 2 := by
    dsimp only [z]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  have ht := norm_add_le (1 - z) z
  rw [sub_add_cancel, norm_one, hn] at ht
  calc
    1 ≤ ‖1 - z‖ + (1 / 3 : ℝ) ^ s.re / 2 := ht
    _ ≤ ‖s‖ * ((1 / 3 : ℝ) ^ s.re / (2 * s.re)) + (1 / 3 : ℝ) ^ s.re / 2 := by gcongr
    _ = _ := by ring

private theorem nonzero_right_low {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs' : s.re < 1)
    (ht : s.im ^ 2 ≤ 5 / 4) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have hp : 0 < s.re := by linarith only [hs]
  have hσ : 1 / 4 ≤ s.re ^ 2 := by nlinarith only [hs, sq_nonneg (s.re - 1 / 2)]
  have hn : ‖s‖ ≤ 49 / 20 * s.re := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith only [ht, hσ, sq_nonneg s.re]
  have hr : 1 + ‖s‖ / s.re ≤ 69 / 20 := by
    have h := (div_le_iff₀ hp).mpr (by linarith only [hn] : ‖s‖ ≤ 49 / 20 * s.re)
    linarith only [h]
  have hpow : (1 / 3 : ℝ) ^ s.re ≤ 26 / 45 := by
    calc
      _ ≤ (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
      _ = Real.sqrt (1 / 3) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 26 / 45 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [Real.sq_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]
        norm_num
  have hb := zero_centered_tail_floor hp hs' hz
  have hprod := mul_le_mul hpow hr (by positivity : 0 ≤ 1 + ‖s‖ / s.re)
    (by norm_num : (0 : ℝ) ≤ 26 / 45)
  linarith only [hb, hprod]

/-- The whole open critical strip is zero free up to and including this height. -/
theorem nonzero_low_strip {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (ht : s.im ^ 2 ≤ 5 / 4) : chiFour.LFunction s ≠ 0 := by
  by_cases hr : 1 / 2 ≤ s.re
  · exact nonzero_right_low hr hs' ht
  intro hz
  have hf := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) chiFour_isPrimitive s ⟨hz, hs, hs'⟩
  exact nonzero_right_low (s := 1 - star s)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]; linarith)
    (by simpa [Complex.star_def] using ht) hf.1

#print axioms centered_tail_bound
#print axioms nonzero_low_strip
end RiemannResearch.ImprimitiveEuler.ModFourTrial
