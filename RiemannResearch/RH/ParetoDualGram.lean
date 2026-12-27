import Lean.Util.CollectAxioms
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two biorthogonal tests give a lower Gram determinant bound

Source: Pareto Prime Atoms and Fredholm Holes, p. 5, supplied by the user.
The argument projects off one of the two dual vectors. A shear gives a
second estimate measuring the distance between the original two atoms.
-/

namespace RiemannResearch.RH.ParetoTwinQuotient
noncomputable section
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def dualGram (v w : H) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![⟪v, v⟫, ⟪v, w⟫; ⟪w, v⟫, ⟪w, w⟫]

theorem gram_eq (v w : H) :
    (dualGram v w).det = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 := by
  simp [dualGram, Matrix.det_fin_two, real_inner_comm w v, sq]

private theorem test_one {v x : H} (hx : ⟪v, x⟫ = 1) :
    1 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm v x)
  rw [hx] at h
  simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one h 2

theorem biorthogonal_bound {v w x y : H}
    (hx : ⟪v, x⟫ = 1) (hy : ⟪v, y⟫ = 0) (hw : ⟪w, y⟫ = 1) :
    1 ≤ (dualGram v w).det * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hp : 0 < ‖v‖ ^ 2 := by
    have hn : v ≠ 0 := by
      intro h
      simp [h] at hx
    positivity
  let z := (‖v‖ ^ 2) • w - ⟪v, w⟫ • v
  have hzy : ⟪z, y⟫ = ‖v‖ ^ 2 := by
    unfold z
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hy, hw]
    ring
  have hzz : ‖z‖ ^ 2 = ‖v‖ ^ 2 * (dualGram v w).det := by
    rw [← real_inner_self_eq_norm_sq, gram_eq]
    unfold z
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w v]
    ring
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm z y)
  rw [hzy] at hc
  have hsq := pow_le_pow_left₀ hp.le hc 2
  rw [mul_pow, hzz] at hsq
  have hv : ‖v‖ ^ 2 ≤ (dualGram v w).det * ‖y‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hsq]
  linarith only [test_one hx, mul_le_mul_of_nonneg_right hv (sq_nonneg ‖x‖)]

theorem sheared_bound {v w x y : H} (h₀ : ⟪v, x⟫ = 1) (h₁ : ⟪v, y⟫ = 0)
    (h₂ : ⟪w, x⟫ = 0) (h₃ : ⟪w, y⟫ = 1) :
    1 ≤ (dualGram v w).det * ‖x‖ ^ 2 * ‖x - y‖ ^ 2 := by
  have ha : ⟪v + w,x⟫ = 1 := by rw [inner_add_left, h₀, h₂, add_zero]
  have hb : ⟪v + w,y - x⟫ = 0 := by
    rw [inner_sub_right, ha, inner_add_left, h₁, h₃]
    norm_num
  have hc : ⟪w,y - x⟫ = 1 := by rw [inner_sub_right, h₂, h₃, sub_zero]
  have hd : (dualGram (v + w) w).det = (dualGram v w).det := by
    rw [gram_eq, gram_eq, ← real_inner_self_eq_norm_sq (v + w)]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm w v]
    ring
  rw [norm_sub_rev, ← hd]
  exact biorthogonal_bound ha hb hc

end
end RiemannResearch.RH.ParetoTwinQuotient

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.gram_eq,
      ``RiemannResearch.RH.ParetoTwinQuotient.biorthogonal_bound,
      ``RiemannResearch.RH.ParetoTwinQuotient.sheared_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
