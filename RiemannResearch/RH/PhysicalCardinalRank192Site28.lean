import RiemannResearch.RH.PhysicalCardinalRank104Site27
import RiemannResearch.RH.PhysicalCardinalRank192Block0
import RiemannResearch.RH.PhysicalCardinalRank192Block1
import RiemannResearch.RH.PhysicalCardinalRank192Block2
import RiemannResearch.RH.PhysicalCardinalRank192Block3
import RiemannResearch.RH.PhysicalCardinalRank192Block4
import RiemannResearch.RH.PhysicalCardinalRank192Block5
import RiemannResearch.RH.PhysicalCardinalRank192Block6
import RiemannResearch.RH.PhysicalCardinalRank192Block7
import RiemannResearch.RH.PhysicalCardinalRank192Block8
import RiemannResearch.RH.PhysicalCardinalRank192Block9
import RiemannResearch.RH.PhysicalCardinalRank192Block10
import RiemannResearch.RH.PhysicalCardinalRank192Block11
import RiemannResearch.RH.PhysicalCardinalRank192Block12
import RiemannResearch.RH.PhysicalCardinalRank192Block13
import RiemannResearch.RH.PhysicalCardinalRank192Block14
import RiemannResearch.RH.PhysicalCardinalRank192Block15
import RiemannResearch.RH.PhysicalCardinalRank192Tail

/-!
# A rank-192 trial for physical site 28

Source: direct finite residue optimization in the original digamma-section mean
ladder. Conductors 2 through 193 and a 160,000-site head extend the certified
physical prefix. The complete infinite tail retains the signed covariance and
the explicit Abel remainder from `FiniteResidueTrialTail`.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192
open ResidueCeiling

theorem site28_energy :
    ‖hilbertOne - trial 100000000 coefficients28‖ ^ 2 ≤
      ((28343374023681954003013037 / 1024019200080000000000000000 : ℚ) : ℝ) := by
  let E := errorNumerator 100000000 coefficients28
  have h1 := roundedBlock_add 10000 E 10000 10000
  change roundedBlock 10000 E 0 20000 = _ at h1
  rw [site28_block0, site28_block1] at h1
  have h2 := roundedBlock_add 10000 E 20000 10000
  change roundedBlock 10000 E 0 30000 = _ at h2
  rw [h1, site28_block2] at h2
  have h3 := roundedBlock_add 10000 E 30000 10000
  change roundedBlock 10000 E 0 40000 = _ at h3
  rw [h2, site28_block3] at h3
  have h4 := roundedBlock_add 10000 E 40000 10000
  change roundedBlock 10000 E 0 50000 = _ at h4
  rw [h3, site28_block4] at h4
  have h5 := roundedBlock_add 10000 E 50000 10000
  change roundedBlock 10000 E 0 60000 = _ at h5
  rw [h4, site28_block5] at h5
  have h6 := roundedBlock_add 10000 E 60000 10000
  change roundedBlock 10000 E 0 70000 = _ at h6
  rw [h5, site28_block6] at h6
  have h7 := roundedBlock_add 10000 E 70000 10000
  change roundedBlock 10000 E 0 80000 = _ at h7
  rw [h6, site28_block7] at h7
  have h8 := roundedBlock_add 10000 E 80000 10000
  change roundedBlock 10000 E 0 90000 = _ at h8
  rw [h7, site28_block8] at h8
  have h9 := roundedBlock_add 10000 E 90000 10000
  change roundedBlock 10000 E 0 100000 = _ at h9
  rw [h8, site28_block9] at h9
  have h10 := roundedBlock_add 10000 E 100000 10000
  change roundedBlock 10000 E 0 110000 = _ at h10
  rw [h9, site28_block10] at h10
  have h11 := roundedBlock_add 10000 E 110000 10000
  change roundedBlock 10000 E 0 120000 = _ at h11
  rw [h10, site28_block11] at h11
  have h12 := roundedBlock_add 10000 E 120000 10000
  change roundedBlock 10000 E 0 130000 = _ at h12
  rw [h11, site28_block12] at h12
  have h13 := roundedBlock_add 10000 E 130000 10000
  change roundedBlock 10000 E 0 140000 = _ at h13
  rw [h12, site28_block13] at h13
  have h14 := roundedBlock_add 10000 E 140000 10000
  change roundedBlock 10000 E 0 150000 = _ at h14
  rw [h13, site28_block14] at h14
  have h15 := roundedBlock_add 10000 E 150000 10000
  change roundedBlock 10000 E 0 160000 = _ at h15
  rw [h14, site28_block15] at h15
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 160000
    coefficients28 (by decide) (by decide) (by decide) (by decide)
  rw [h15, site28_covariance_tail] at h
  exact h.trans (Rat.cast_le.mpr (by decide +kernel))

theorem site28_reflected :
    reflectedTest 100000000 coefficients28 (277 / 10000) 28 := by decide +kernel

theorem first_twenty_eight_positive_from_one_hundred_ninety_two (N k : ℕ)
    (hN : 192 ≤ N) (hk : 0 < k) (h : k ≤ 28) : 0 < sectionCoordinate N k := by
  by_cases h₂₇ : k ≤ 27
  · exact PhysicalCardinal.Rank104.first_twenty_seven_positive_from_one_hundred_four N k
      (by omega) hk h₂₇
  have hk₂₈ : k = 28 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    apply section_positive_of_reflected_test 100000000 coefficients28 (277 / 10000) n 28
      hN _ (by decide) site28_reflected
    exact site28_energy.trans (Rat.cast_le.mpr (by decide +kernel))

#print axioms site28_energy
#print axioms site28_reflected
#print axioms first_twenty_eight_positive_from_one_hundred_ninety_two

end PhysicalCardinal.Rank192
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
