import RiemannResearch.RH.PhysicalCardinalResidueTrials

/-!
# A rank-twelve reflected residue certificate

An exact denominator-1000 legal trial extends unconditional positivity of the
physical section from the first eleven sites through the first fourteen.  The
complete Pareto error includes the infinite tail.  The same trial fails its
reflected inequality at site fifteen, recording the next arithmetic obstruction.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

def twelveCoefficients : List ℤ :=
  [459, 298, 39, 145, -78, 73, 3, 10, -42, 40, -12, 18]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
-- The exact 3,200-term ceiling calculation needs deeper recursion and more heartbeats.
theorem twelve_ceiling_sum :
    ceilingSum 10000 (errorNumerator 1000 twelveCoefficients) 3200 = 198270547 := by
  decide +kernel

theorem twelve_trial_error :
    ‖hilbertOne - trial 1000 twelveCoefficients‖ ^ 2 ≤ (21 : ℝ) / 1000 := by
  have hb := errorNumerator_abs_le 1000 1907 twelveCoefficients
    (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 1000 10000 3200 1907 twelveCoefficients
    (by decide) (by decide) hb
  rw [twelve_ceiling_sum] at h
  norm_num at h
  exact h.trans (by norm_num)

theorem first_fourteen_positive_from_twelve (n k : ℕ) (hn : 12 ≤ n + 1) (hk : 0 < k)
    (h : k ≤ 14) : 0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 1000 twelveCoefficients (21 / 1000) 14 n
    hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using twelve_trial_error

/-- The new reflected test first fails at site fifteen. -/
theorem twelve_first_omitted_reflected_test :
    ¬ reflectedTest 1000 twelveCoefficients (21 / 1000) 15 := by
  decide +kernel

/-- Here the repository diagonal at rank `n+1` ends at physical site `n`. -/
theorem diagonalHeadNonnegative_through_fourteen (n : ℕ) (hn : n ≤ 14) :
    diagonalHeadNonnegative n := by
  intro k hk hkn
  by_cases h₀ : 12 ≤ n + 1
  · exact (first_fourteen_positive_from_twelve n k h₀ hk (by omega)).le
  by_cases h₁ : 10 ≤ n + 1
  · exact (first_eleven_positive_from_ten n k h₁ hk (by omega)).le
  by_cases h₂ : 6 ≤ n + 1
  · exact (first_nine_positive_from_six n k h₂ hk (by omega)).le
  by_cases h₃ : 4 ≤ n + 1
  · exact (first_five_positive_from_four n k h₃ hk (by omega)).le
  have hweight : (1 / 6 : ℝ) ≤ positiveWeight k := by
    have : k ≤ 2 := by omega
    interval_cases k <;> norm_num [positiveWeight]
  exact (head_positive_of_trial_error (m := 2) (by omega) hk
    (two_stage_residual_lt_sixth.trans_le hweight)).le

#print axioms twelve_trial_error
#print axioms first_fourteen_positive_from_twelve
#print axioms twelve_first_omitted_reflected_test
#print axioms diagonalHeadNonnegative_through_fourteen

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
