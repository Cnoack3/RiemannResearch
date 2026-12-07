import RiemannResearch.RH.BurnolCubicFloorSieve

/-!
# Exact cubic stop-loss at cutoff two

The five floor coefficients include the terminal atom at row four. Their
rational values give every physical reading on the open cubic interior.
The largest absolute residual is 53/60, attained at site six.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

private theorem cubicFloorCoefficient_two_table :
    cubicFloorCoefficient 2 1 = 1 ∧
    cubicFloorCoefficient 2 2 = -1 ∧
    cubicFloorCoefficient 2 3 = -5/4 ∧
    cubicFloorCoefficient 2 4 = -2/15 ∧
    cubicFloorCoefficient 2 5 = -1/4 := by
  have u2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have u3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have u4 : ArithmeticFunction.moebius 4 = 0 := by
    change ArithmeticFunction.moebius (2 ^ 2) = 0
    rw [ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2)
      (by decide : (2 : ℕ) ≠ 0)] <;> norm_num
  have u5 : ArithmeticFunction.moebius 5 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by decide)
  have m0 : mobiusReciprocalSum 0 = 0 := by simp [mobiusReciprocalSum]
  have m1 : mobiusReciprocalSum 1 = 1 := by simp [mobiusReciprocalSum]
  have m2 : mobiusReciprocalSum 2 = 1/2 := by
    rw [mobiusReciprocalSum_succ 1]
    change mobiusReciprocalSum 1 + (ArithmeticFunction.moebius 2 : ℝ)/2 = 1/2
    norm_num [m1,u2]
  have m3 : mobiusReciprocalSum 3 = 1/6 := by
    rw [mobiusReciprocalSum_succ 2]
    change mobiusReciprocalSum 2 + (ArithmeticFunction.moebius 3 : ℝ)/3 = 1/6
    norm_num [m2,u3]
  have m4 : mobiusReciprocalSum 4 = 1/6 := by
    rw [mobiusReciprocalSum_succ 3]
    change mobiusReciprocalSum 3 + (ArithmeticFunction.moebius 4 : ℝ)/4 = 1/6
    norm_num [m3,u4]
  norm_num [cubicFloorCoefficient, cubicRowSurvival_eq (by decide : 0 < 2),
    cubicRowAtom_eq (by decide : 0 < 2), survival, u2,u3,u4,u5,m0,m1,m2,m3,m4]

private theorem value_two_floor (j : ℕ) :
    value 2 j = (j : ℝ) - ((j/2 : ℕ) : ℝ) - 5/4*((j/3 : ℕ) : ℝ) -
      2/15*((j/4 : ℕ) : ℝ) - 1/4*((j/5 : ℕ) : ℝ) := by
  rcases cubicFloorCoefficient_two_table with ⟨h1,h2,h3,h4,h5⟩
  rw [value_eq_cubicFloorSieve, show Finset.Icc (1 : ℕ) (2^2+1) = {1,2,3,4,5} by decide]
  norm_num [h1,h2,h3,h4,h5] <;> ring

/-- Exact physical readings in increasing site order. -/
theorem value_two_interior_table :
    value 2 3 = 3/4 ∧ value 2 4 = 37/60 ∧ value 2 5 = 41/30 ∧
    value 2 6 = 7/60 ∧ value 2 7 = 67/60 := by
  norm_num [value_two_floor]

/-- The sharp uniform bound, with its attaining site. -/
theorem residual_two_interior :
    (∀ j ∈ Finset.Ioo 2 (2^3), |1-value 2 j| ≤ 53/60) ∧
      |1-value 2 6| = 53/60 := by
  rcases value_two_interior_table with ⟨h3,h4,h5,h6,h7⟩
  constructor
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hj
    have he : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      norm_num at hu
      omega
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num [h3,h4,h5,h6,h7]
  · norm_num [h6]

/-- The positive part vanishes at each site at the square-root strike. -/
theorem cubicStopLoss_two_site (j : ℕ) (hj : j ∈ Finset.Ioo 2 (2^3)) :
    max (|1-value 2 j|-Real.sqrt 3) 0 = 0 := by
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg (3 : ℝ)]
  exact max_eq_right (sub_nonpos.mpr ((residual_two_interior.1 j hj).trans
    ((by norm_num : (53 : ℝ)/60 ≤ 1).trans hs)))

/-- The finite stop-loss of the original cubic trial vanishes exactly. -/
theorem interiorStopLoss_two : interiorStopLoss 2 (Real.sqrt 3) = 0 := by
  unfold interiorStopLoss
  apply Finset.sum_eq_zero
  intro j hj
  rw [cubicStopLoss_two_site j hj] <;> norm_num

#print axioms value_two_interior_table
#print axioms interiorStopLoss_two

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
