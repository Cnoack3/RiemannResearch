import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock0
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock1
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock2
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock3
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock4
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock5
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock6
import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyBlock7

/-!
# A rank-120 reflected residue certificate

Source: constrained rational residue search requested by Christian Noack,
December 2026. Lean checks eight independent 10,000-site ceiling blocks, the
complete infinite Pareto tail, and all reflected inequalities exactly.

This certificate extends the available cofinal-head witness from length twenty
to length twenty-one. Since it uses 120 conductors, it applies from rank 120
onward and does not establish the missing low-rank diagonal signs.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

theorem hundredTwenty_ceiling_sum :
    ceilingSum 10000 (errorNumerator 100000 hundredTwentyCoefficients) 80000 =
      1158966915132 := by
  have h₁ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 0 10000
  rw [hundredTwenty_ceiling_block_0] at h₁
  have hz : ceilingSum 10000 (errorNumerator 100000 hundredTwentyCoefficients) 0 = 0 := rfl
  rw [hz, Nat.zero_add] at h₁
  have h₂ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 10000 10000
  rw [h₁, hundredTwenty_ceiling_block_1] at h₂
  norm_num at h₂
  have h₃ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 20000 10000
  rw [h₂, hundredTwenty_ceiling_block_2] at h₃
  norm_num at h₃
  have h₄ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 30000 10000
  rw [h₃, hundredTwenty_ceiling_block_3] at h₄
  norm_num at h₄
  have h₅ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 40000 10000
  rw [h₄, hundredTwenty_ceiling_block_4] at h₅
  norm_num at h₅
  have h₆ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 50000 10000
  rw [h₅, hundredTwenty_ceiling_block_5] at h₆
  norm_num at h₆
  have h₇ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 60000 10000
  rw [h₆, hundredTwenty_ceiling_block_6] at h₇
  norm_num at h₇
  have h₈ := ceilingSum_add_block 10000
    (errorNumerator 100000 hundredTwentyCoefficients) 70000 10000
  rw [h₇, hundredTwenty_ceiling_block_7] at h₈
  norm_num at h₈
  exact h₈

theorem hundredTwenty_trial_error :
    ‖hilbertOne - trial 100000 hundredTwentyCoefficients‖ ^ 2 ≤ (13 : ℝ) / 1000 := by
  have hb := errorNumerator_abs_le 100000 1052171 hundredTwentyCoefficients
    (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 100000 10000 80000 1052171
    hundredTwentyCoefficients (by decide) (by decide) hb
  rw [hundredTwenty_ceiling_sum] at h
  norm_num at h
  exact h.trans (by norm_num)

theorem first_twenty_one_positive_from_hundredTwenty (n k : ℕ)
    (hn : 120 ≤ n + 1) (hk : 0 < k) (h : k ≤ 21) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 100000 hundredTwentyCoefficients
    (13 / 1000) 21 n hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hundredTwenty_trial_error

/-- An exact witness for the length-21 instance of the open cofinal-head input. -/
theorem reflected_head_twenty_one_exists :
    ∃ (D : ℕ) (a : List ℤ) (C : ℚ), 0 < D ∧
      ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ) ∧
      ∀ j : Fin 21, reflectedTest D a C (j.val + 1) := by
  refine ⟨100000, hundredTwentyCoefficients, 13 / 1000, by norm_num, ?_,
    by decide +kernel⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hundredTwenty_trial_error

/-- The rank-120 witness first fails its reflected test at site 22. -/
theorem hundredTwenty_first_omitted_reflected_test :
    ¬ reflectedTest 100000 hundredTwentyCoefficients (13 / 1000) 22 := by
  decide +kernel

#print axioms hundredTwenty_trial_error
#print axioms first_twenty_one_positive_from_hundredTwenty
#print axioms reflected_head_twenty_one_exists
#print axioms hundredTwenty_first_omitted_reflected_test

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
