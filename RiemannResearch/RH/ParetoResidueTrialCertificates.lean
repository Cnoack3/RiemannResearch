import RiemannResearch.RH.ParetoResidueCeiling

/-!
# Three exact complete Pareto errors

Source: user-provided rank 4, 6 and 10 trials and integer prefix certificates,
November 2026. The kernel evaluates only integer ceilings in each long sum.
-/

namespace RiemannResearch.RH.Pareto.ResidueCeiling

def fourCoefficients : List ℤ := [43, 29, 8, 15]
def sixCoefficients : List ℤ := [45, 30, 5, 14, -7, 9]
def tenCoefficients : List ℤ := [46, 30, 4, 15, -8, 8, 0, 1, -4, 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem four_ceiling_sum : ceilingSum 10000 (errorNumerator 100 fourCoefficients) 100 = 3461331 := by
  decide +kernel

theorem four_trial_error :
    ‖hilbertOne - trial 100 fourCoefficients‖ ^ 2 ≤ 449594431 / 10100000000 := by
  have hb := errorNumerator_abs_le 100 100 fourCoefficients (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 100 10000 100 100 fourCoefficients (by decide) (by decide) hb
  rw [four_ceiling_sum] at h
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem six_ceiling_sum : ceilingSum 10000 (errorNumerator 100 sixCoefficients) 200 = 2370497 := by
  decide +kernel

theorem six_trial_error :
    ‖hilbertOne - trial 100 sixCoefficients‖ ^ 2 ≤ 219573299 / 6700000000 := by
  have hb := errorNumerator_abs_le 100 135 sixCoefficients (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 100 10000 200 135 sixCoefficients (by decide) (by decide) hb
  rw [six_ceiling_sum] at h
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem ten_ceiling_sum : ceilingSum 10000 (errorNumerator 100 tenCoefficients) 1000 = 2043219 := by
  decide +kernel

theorem ten_trial_error :
    ‖hilbertOne - trial 100 tenCoefficients‖ ^ 2 ≤ 214092929 / 9100000000 := by
  have hb := errorNumerator_abs_le 100 176 tenCoefficients (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 100 10000 1000 176 tenCoefficients (by decide) (by decide) hb
  rw [ten_ceiling_sum] at h
  norm_num at h ⊢
  exact h

#print axioms four_trial_error
#print axioms six_trial_error
#print axioms ten_trial_error

end RiemannResearch.RH.Pareto.ResidueCeiling
