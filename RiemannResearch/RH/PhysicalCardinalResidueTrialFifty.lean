import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock0
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock1
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock2
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock3
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock4
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock5
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock6
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock7
import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyBlock8

/-!
# A rank-fifty reflected residue certificate

Source: constrained rational residue search requested by Christian Noack,
December 2026. Floating-point optimization was used only to locate the integer
vector. Lean checks nine independent 10,000-site ceiling blocks, the complete
infinite Pareto tail, and all reflected inequalities exactly.

This certificate extends the available cofinal-head witness from length
seventeen to length twenty. Since it uses fifty conductors, it applies from
rank fifty onward and does not establish the missing low-rank diagonal signs.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

theorem fifty_ceiling_sum :
    ceilingSum 10000 (errorNumerator 10000 fiftyCoefficients) 90000 = 12535900272 := by
  have h₁ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 0 10000
  rw [fifty_ceiling_block_0] at h₁
  have hz : ceilingSum 10000 (errorNumerator 10000 fiftyCoefficients) 0 = 0 := rfl
  rw [hz, Nat.zero_add] at h₁
  have h₂ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 10000 10000
  rw [h₁, fifty_ceiling_block_1] at h₂
  norm_num at h₂
  have h₃ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 20000 10000
  rw [h₂, fifty_ceiling_block_2] at h₃
  norm_num at h₃
  have h₄ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 30000 10000
  rw [h₃, fifty_ceiling_block_3] at h₄
  norm_num at h₄
  have h₅ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 40000 10000
  rw [h₄, fifty_ceiling_block_4] at h₅
  norm_num at h₅
  have h₆ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 50000 10000
  rw [h₅, fifty_ceiling_block_5] at h₆
  norm_num at h₆
  have h₇ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 60000 10000
  rw [h₆, fifty_ceiling_block_6] at h₇
  norm_num at h₇
  have h₈ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 70000 10000
  rw [h₇, fifty_ceiling_block_7] at h₈
  norm_num at h₈
  have h₉ := ceilingSum_add_block 10000 (errorNumerator 10000 fiftyCoefficients) 80000 10000
  rw [h₈, fifty_ceiling_block_8] at h₉
  norm_num at h₉
  exact h₉

theorem fifty_trial_error :
    ‖hilbertOne - trial 10000 fiftyCoefficients‖ ^ 2 ≤ (13 : ℝ) / 1000 := by
  have hb := errorNumerator_abs_le 10000 61712 fiftyCoefficients
    (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 10000 10000 90000 61712 fiftyCoefficients
    (by decide) (by decide) hb
  rw [fifty_ceiling_sum] at h
  norm_num at h
  exact h.trans (by norm_num)

private theorem fifty_reflected_tests :
    ∀ j : Fin 20, reflectedTest 10000 fiftyCoefficients (13 / 1000) (j.val + 1) := by
  decide +kernel

theorem first_twenty_positive_from_fifty (n k : ℕ) (hn : 50 ≤ n + 1) (hk : 0 < k)
    (h : k ≤ 20) : 0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 10000 fiftyCoefficients (13 / 1000) 20 n
    hn _ fifty_reflected_tests k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using fifty_trial_error

/-- An exact witness for the length-twenty instance of the open cofinal-head input. -/
theorem reflected_head_twenty_exists :
    ∃ (D : ℕ) (a : List ℤ) (C : ℚ), 0 < D ∧
      ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ) ∧
      ∀ j : Fin 20, reflectedTest D a C (j.val + 1) := by
  refine ⟨10000, fiftyCoefficients, 13 / 1000, by norm_num, ?_, fifty_reflected_tests⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat] using fifty_trial_error

/-- The rank-fifty witness first fails its reflected test at site twenty-one. -/
theorem fifty_first_omitted_reflected_test :
    ¬ reflectedTest 10000 fiftyCoefficients (13 / 1000) 21 := by
  decide +kernel

#print axioms fifty_trial_error
#print axioms first_twenty_positive_from_fifty
#print axioms reflected_head_twenty_exists
#print axioms fifty_first_omitted_reflected_test

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
