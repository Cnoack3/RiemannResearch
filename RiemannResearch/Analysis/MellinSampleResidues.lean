import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First contour moment of a differentiated Poisson kernel

Source: *Mellin sampling at zeta ordinates*, p. 3. A circle around a
single upper pole suffices. Other upper poles inside the circle have
the same sign in the first moment, even for coincident labels.
-/

noncomputable section
open Set Filter Metric Complex
open scoped Topology Real
namespace RiemannResearch.Analysis.MellinSampleOscillation

variable {c p : ℂ} {r : ℝ}

private def polePart (p z : ℂ) := z / (z - p)^2

private theorem polePart_cont (hp : p ∉ sphere c r) :
    ContinuousOn (polePart p) (sphere c r) := by
  refine continuousOn_id.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp))

open Classical in
private theorem polePart_integral (hr : 0 < r) (hp : p ∉ sphere c r) :
    (∮ z in C(c,r), polePart p z) =
      if p ∈ ball c r then 2 * π * I else 0 := by
  have hn (z : ℂ) (hz : z ∈ sphere c r) : z - p ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp)
  have hi : CircleIntegrable (fun z => (z - p)⁻¹) c r :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hn).circleIntegrable hr.le
  have hj : CircleIntegrable (fun z => p * (z - p)^(-2:ℤ)) c r := by
    simp only [zpow_neg, zpow_ofNat]
    exact (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow 2).inv₀
      (fun z hz => pow_ne_zero _ (hn z hz)))).circleIntegrable hr.le
  have he : (∮ z in C(c,r), polePart p z) =
      ∮ z in C(c,r), (z - p)⁻¹ + p * (z - p)^(-2:ℤ) := by
    refine circleIntegral.integral_congr hr.le (fun z hz => ?_)
    simp only [polePart, zpow_neg, zpow_ofNat]
    have h := hn z hz
    field_simp
    ring
  rw [he, circleIntegral.integral_add hi hj, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2:ℤ) ≠ -1), mul_zero, add_zero]
  split
  next h => exact circleIntegral.integral_sub_inv_of_mem_ball h
  next h =>
    have hd : DifferentiableOn ℂ (fun z => (z - p)⁻¹) (closedBall c r) := by
      refine (differentiableOn_id.sub (differentiableOn_const _)).inv ?_
      intro z hz
      refine sub_ne_zero.mpr ?_
      intro he
      change z = p at he
      subst z
      exact hp (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (not_lt.mp h)))
    exact DiffContOnCl.circleIntegral_eq_zero hr.le
      ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩

def poleMoment (a : ℝ) (z : ℂ) := z * (-(2*(z-a)) / (π * (1+(z-a)^2)^2))

private theorem factor_poisson (a : ℝ) (z : ℂ) :
    1 + (z - a)^2 = (z - (a + I)) * (z - (a - I)) := by
  rw [show (z - (a + I)) * (z - (a - I)) = (z - a)^2 - I^2 by ring, I_sq]
  ring

private theorem poleMoment_eq (a : ℝ) (z : ℂ) (hu : z ≠ a + I) (hl : z ≠ a - I) :
    poleMoment a z = -(2 * π * I)⁻¹ *
      (polePart (a + I) z - polePart (a - I) z) := by
  rw [poleMoment, factor_poisson, polePart, polePart]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h₁ := sub_ne_zero.mpr hu
  have h₂ := sub_ne_zero.mpr hl
  field_simp [I_ne_zero]
  ring

theorem poleMoment_integrable {a : ℝ} (hr : 0 < r)
    (hu : (a : ℂ) + I ∉ sphere c r) (hl : (a : ℂ) - I ∉ sphere c r) :
    CircleIntegrable (poleMoment a) c r := by
  unfold poleMoment
  apply ContinuousOn.circleIntegrable hr.le
  apply continuousOn_id.mul
  refine ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).neg).div
    (continuousOn_const.mul ((continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).pow 2)).pow 2)) ?_
  intro z hz
  refine mul_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') (pow_ne_zero _ ?_)
  change 1 + (z - a)^2 ≠ 0
  rw [factor_poisson]
  exact mul_ne_zero (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hu))
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hl))

open Classical in
theorem poleMoment_integral {a : ℝ} (hr : 0 < r)
    (hu : (a : ℂ) + I ∉ sphere c r) (hl : (a : ℂ) - I ∉ closedBall c r) :
    (∮ z in C(c,r), poleMoment a z) = if (a : ℂ) + I ∈ ball c r then -1 else 0 := by
  have hl' : (a : ℂ) - I ∉ sphere c r := fun h => hl (sphere_subset_closedBall h)
  have he : (∮ z in C(c,r), poleMoment a z) = ∮ z in C(c,r),
      -(2 * π * I)⁻¹ * (polePart (a + I) z - polePart (a - I) z) :=
    circleIntegral.integral_congr hr.le fun z hz => poleMoment_eq a z
      (ne_of_mem_of_not_mem hz hu) (ne_of_mem_of_not_mem hz hl')
  rw [he, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub ((polePart_cont hu).circleIntegrable hr.le)
      ((polePart_cont hl').circleIntegrable hr.le),
    polePart_integral hr hu, polePart_integral hr hl',
    if_neg (fun h => hl (ball_subset_closedBall h)), sub_zero]
  split
  · rw [neg_mul, inv_mul_cancel₀ (mul_ne_zero
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)]
  · rw [mul_zero]

end RiemannResearch.Analysis.MellinSampleOscillation
