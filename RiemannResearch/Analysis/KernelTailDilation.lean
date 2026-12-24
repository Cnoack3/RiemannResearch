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

/-- Exact gap over a tail mass floor δ. Here T is the tail first moment,
η its mass, b the last level and s the shift. Source: ZS-02 paper-966. -/
theorem tail_floor_gap (s b η δ T : ℝ) :
    (s * η + T) - (s + b) * δ = (s + b) * (η - δ) + (T - b * η) := by
  ring

/-- Strictness comes from the first moment even if the mass floor is attained. -/
theorem tail_floor_lt {s b η δ T : ℝ} (hs : 0 ≤ s + b) (hδ : δ ≤ η)
    (hT : b * η < T) : (s + b) * δ < s * η + T := by
  apply sub_pos.mp
  rw [tail_floor_gap]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs (sub_nonneg.mpr hδ)) (sub_pos.mpr hT)

end RiemannResearch.Analysis.KernelTailDilation

/-- info: 'RiemannResearch.Analysis.KernelTailDilation.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTailDilation.realize

/-- info: 'RiemannResearch.Analysis.KernelTailDilation.tail_floor_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTailDilation.tail_floor_gap

/-- info: 'RiemannResearch.Analysis.KernelTailDilation.tail_floor_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTailDilation.tail_floor_lt
