import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoints for the reciprocal trial width
Source: user-provided finite kernel argument in the zeta simplicity program.
Varying a squared trial affects two neighboring width penalties and one
linear reward. This gives the scalar step used to maximize the net loss.
-/

namespace RiemannResearch.Analysis.ReciprocalKernelWidth

/-- Exact gap of the chord of the square function. -/
theorem chord_square (a b t : ℝ) :
    (1-t)*a^2+t*b^2-((1-t)*a+t*b)^2 = t*(1-t)*(a-b)^2 := by
  ring

/-- One of the endpoint trials has at least the current penalized loss. -/
theorem endpoint (a b z t p q u v e : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : z^2 = (1-t)*a^2+t*b^2) (hz₀ : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e) :
    u*|z^2-p|+v*|z^2-q|-e*z ≤
      max (u*|a^2-p|+v*|a^2-q|-e*a) (u*|b^2-p|+v*|b^2-q|-e*b) := by
  have hs := sub_nonneg.mpr ht'
  have hm : (1-t)*a+t*b ≤ z := by
    apply le_of_not_gt
    intro h
    have hpos := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hz₀ h) hz₀)
    have hgap := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (a-b))
    linarith only [hpos, hgap, hz, chord_square a b t]
  have edge (r : ℝ) : |z^2-r| ≤ (1-t)*|a^2-r|+t*|b^2-r| := by
    apply abs_le.mpr
    constructor
    · linarith only [hz, mul_le_mul_of_nonneg_left (neg_le_abs (a^2-r)) hs,
        mul_le_mul_of_nonneg_left (neg_le_abs (b^2-r)) ht]
    · linarith only [hz, mul_le_mul_of_nonneg_left (le_abs_self (a^2-r)) hs,
        mul_le_mul_of_nonneg_left (le_abs_self (b^2-r)) ht]
  let A := u*|a^2-p|+v*|a^2-q|-e*a
  let B := u*|b^2-p|+v*|b^2-q|-e*b
  have ha := mul_le_mul_of_nonneg_left (le_max_left A B) hs
  have hb := mul_le_mul_of_nonneg_left (le_max_right A B) ht
  dsimp only [A, B] at ha hb
  linarith only [ha, hb, mul_le_mul_of_nonneg_left (edge p) hu,
    mul_le_mul_of_nonneg_left (edge q) hv, mul_le_mul_of_nonneg_left hm he]

/-- Relative loss residual for a cell with reciprocal score `x`, numerator
`c` and signed increment shift `t`. -/
noncomputable def loss (c t ε x : ℝ) : ℝ := (1 - ε) * x - c * x / (c + t * x)

/-- Signed chord remainder. No sign restriction on the shift or weights. -/
theorem loss_chord (a b c t w ε v : ℝ) (hv : v = (1 - w) * a + w * b)
    (ha : c + t * a ≠ 0) (hb : c + t * b ≠ 0) (hd : c + t * v ≠ 0) :
    (1 - w) * loss c t ε a + w * loss c t ε b - loss c t ε v =
      c ^ 2 * t * w * (1 - w) * (a - b) ^ 2 /
        ((c + t * a) * (c + t * b) * (c + t * v)) := by
  subst v
  unfold loss
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero ha hb) hd)).2
  linear_combination
    - (1 - w) * (c + t * b) * (c + t * ((1 - w) * a + w * b)) *
      (div_mul_cancel₀ (c * a) ha) -
    w * (c + t * a) * (c + t * ((1 - w) * a + w * b)) *
      (div_mul_cancel₀ (c * b) hb) +
    (c + t * a) * (c + t * b) *
      (div_mul_cancel₀ (c * ((1 - w) * a + w * b)) hd)

/-- The exact gain from moving to the lower reciprocal score, including
the case of a negative shift where the upper endpoint may be infeasible. -/
theorem loss_difference (a c t ε v : ℝ) (ha : c + t * a ≠ 0) (hd : c + t * v ≠ 0) :
    loss c t ε a - loss c t ε v =
      (v - a) * (ε + (c ^ 2 - (c + t * a) * (c + t * v)) /
        ((c + t * a) * (c + t * v))) := by
  unfold loss
  apply mul_right_cancel₀ (mul_ne_zero ha hd)
  linear_combination
    - (c + t * v) * (div_mul_cancel₀ (c * a) ha) +
    (c + t * a) * (div_mul_cancel₀ (c * v) hd) -
    (v - a) * (div_mul_cancel₀ (c ^ 2 - (c + t * a) * (c + t * v)) (mul_ne_zero ha hd))

end RiemannResearch.Analysis.ReciprocalKernelWidth

/-- info: 'RiemannResearch.Analysis.ReciprocalKernelWidth.chord_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ReciprocalKernelWidth.chord_square

/-- info: 'RiemannResearch.Analysis.ReciprocalKernelWidth.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ReciprocalKernelWidth.endpoint

/-- info: 'RiemannResearch.Analysis.ReciprocalKernelWidth.loss_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ReciprocalKernelWidth.loss_chord

/-- info: 'RiemannResearch.Analysis.ReciprocalKernelWidth.loss_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ReciprocalKernelWidth.loss_difference
