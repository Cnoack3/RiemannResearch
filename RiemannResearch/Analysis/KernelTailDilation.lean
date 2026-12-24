import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dilation of the unresolved tail in a kernel moment test

Source: user-provided inverse kernel argument for the simplicity program.
After the last level b, a tail of squared mass η and normalized mean μ
dilated by r supplies first moment η * (b + r * μ).
-/

namespace RiemannResearch.Analysis.KernelTailDilation

/-- Realize the prescribed total first moment by a positive dilation. -/
theorem realize (R R₀ b η μ : ℝ) (hη : 0 < η) (hμ : 0 < μ)
    (h : b * η < R - R₀) :
    let r := ((R - R₀) / η - b) / μ
    0 < r ∧ R₀ + η * (b + r * μ) = R := by
  dsimp only
  refine ⟨div_pos (sub_pos.mpr ((lt_div_iff₀ hη).mpr h)) hμ, ?_⟩
  field_simp
  <;> ring

end RiemannResearch.Analysis.KernelTailDilation

/-- info: 'RiemannResearch.Analysis.KernelTailDilation.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTailDilation.realize
