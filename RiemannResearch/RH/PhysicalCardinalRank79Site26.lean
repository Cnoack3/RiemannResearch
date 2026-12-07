import RiemannResearch.RH.PhysicalCardinalRank64Head
import RiemannResearch.RH.PhysicalCardinalRank79Block0
import RiemannResearch.RH.PhysicalCardinalRank79Block1
import RiemannResearch.RH.PhysicalCardinalRank79Block2
import RiemannResearch.RH.PhysicalCardinalRank79Block3
import RiemannResearch.RH.PhysicalCardinalRank79Tail

/-!
# A rank-79 trial for physical site 26

Conductors 2 through 80 and a 40,000-site head extend the certified prefix.
The tail uses the same signed covariance bound as the rank-64 witnesses.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank79
open ResidueCeiling

theorem site26_energy :
    ‖hilbertOne - trial 100000000 coefficients26‖ ^ 2 ≤
      ((431154546973901978415947 / 16001200020000000000000000 : ℚ) : ℝ) := by
  let E := errorNumerator 100000000 coefficients26
  have h₁ := roundedBlock_add 10000 E 10000 10000
  change roundedBlock 10000 E 0 20000 = _ at h₁
  rw [site26_block0, site26_block1] at h₁
  have h₂ := roundedBlock_add 10000 E 20000 10000
  change roundedBlock 10000 E 0 30000 = _ at h₂
  rw [h₁, site26_block2] at h₂
  have h₃ := roundedBlock_add 10000 E 30000 10000
  change roundedBlock 10000 E 0 40000 = _ at h₃
  rw [h₂, site26_block3] at h₃
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 40000 coefficients26
    (by decide) (by decide) (by decide) (by decide)
  rw [h₃, site26_covariance_tail] at h
  exact h.trans (Rat.cast_le.mpr (by decide +kernel))

theorem site26_reflected :
    reflectedTest 100000000 coefficients26 (27 / 1000) 26 := by decide +kernel

theorem first_twenty_six_positive_from_seventy_nine (N k : ℕ) (hN : 79 ≤ N)
    (hk : 0 < k) (h : k ≤ 26) : 0 < sectionCoordinate N k := by
  by_cases h₂₅ : k ≤ 25
  · exact first_twenty_five_positive_from_sixty_four N k (by omega) hk h₂₅
  have hk₂₆ : k = 26 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    apply section_positive_of_reflected_test 100000000 coefficients26 (27 / 1000) n 26
      hN _ (by decide) site26_reflected
    exact site26_energy.trans (Rat.cast_le.mpr (by decide +kernel))

#print axioms first_twenty_six_positive_from_seventy_nine

end PhysicalCardinal.Rank79
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
