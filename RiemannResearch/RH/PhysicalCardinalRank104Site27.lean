import RiemannResearch.RH.PhysicalCardinalRank79Site26
import RiemannResearch.RH.PhysicalCardinalRank104Block0
import RiemannResearch.RH.PhysicalCardinalRank104Block1
import RiemannResearch.RH.PhysicalCardinalRank104Block2
import RiemannResearch.RH.PhysicalCardinalRank104Block3
import RiemannResearch.RH.PhysicalCardinalRank104Tail

/-!
# A rank-104 trial for physical site 27

Source: direct finite residue optimization in the original digamma-section mean
ladder. Conductors 2 through 105 and a 40,000-site head extend the certified
physical prefix. The complete infinite tail retains the signed covariance and
the explicit Abel remainder from `FiniteResidueTrialTail`.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank104
open ResidueCeiling

theorem site27_energy :
    ‖hilbertOne - trial 100000000 coefficients27‖ ^ 2 ≤
      ((873182735943843903619447 / 32002400040000000000000000 : ℚ) : ℝ) := by
  let E := errorNumerator 100000000 coefficients27
  have h₁ := roundedBlock_add 10000 E 10000 10000
  change roundedBlock 10000 E 0 20000 = _ at h₁
  rw [site27_block0, site27_block1] at h₁
  have h₂ := roundedBlock_add 10000 E 20000 10000
  change roundedBlock 10000 E 0 30000 = _ at h₂
  rw [h₁, site27_block2] at h₂
  have h₃ := roundedBlock_add 10000 E 30000 10000
  change roundedBlock 10000 E 0 40000 = _ at h₃
  rw [h₂, site27_block3] at h₃
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 40000
    coefficients27 (by decide) (by decide) (by decide) (by decide)
  rw [h₃, site27_covariance_tail] at h
  exact h.trans (Rat.cast_le.mpr (by decide +kernel))

theorem site27_reflected :
    reflectedTest 100000000 coefficients27 (273 / 10000) 27 := by decide +kernel

theorem first_twenty_seven_positive_from_one_hundred_four (N k : ℕ) (hN : 104 ≤ N)
    (hk : 0 < k) (h : k ≤ 27) : 0 < sectionCoordinate N k := by
  by_cases h₂₆ : k ≤ 26
  · exact PhysicalCardinal.Rank79.first_twenty_six_positive_from_seventy_nine N k
      (by omega) hk h₂₆
  have hk₂₇ : k = 27 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    apply section_positive_of_reflected_test 100000000 coefficients27 (273 / 10000) n 27
      hN _ (by decide) site27_reflected
    exact site27_energy.trans (Rat.cast_le.mpr (by decide +kernel))

#print axioms site27_energy
#print axioms site27_reflected
#print axioms first_twenty_seven_positive_from_one_hundred_four

end PhysicalCardinal.Rank104
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
