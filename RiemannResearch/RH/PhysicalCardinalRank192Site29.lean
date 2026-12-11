import RiemannResearch.RH.PhysicalCardinalRank192Site28
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block0
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block1
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block2
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block3
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block4
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block5
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block6
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block7
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block8
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block9
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block10
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block11
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block12
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block13
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block14
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block15
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block16
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block17
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block18
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block19
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block20
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block21
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block22
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block23
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block24
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block25
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block26
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block27
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block28
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block29
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block30
import RiemannResearch.RH.PhysicalCardinalRank192Site29Block31
import RiemannResearch.RH.PhysicalCardinalRank192Site29Tail

/-!
# A rank-192 trial for physical site 29

Source: direct finite residue optimization in the original digamma-section mean
ladder. Conductors 2 through 193 and a 160,000-site head extend the certified
physical prefix. The complete infinite tail retains the signed covariance and
the explicit Abel remainder from `FiniteResidueTrialTail`.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site29
open ResidueCeiling

theorem site29_energy :
    ‖hilbertOne - trial 100000000 coefficients29‖ ^ 2 ≤
      ((5860646700936442680979859 / 170669866680000000000000000 : ℚ) : ℝ) := by
  let E := errorNumerator 100000000 coefficients29
  have h1 := roundedBlock_add 10000 E 5000 5000
  change roundedBlock 10000 E 0 10000 = _ at h1
  rw [site29_block0, site29_block1] at h1
  have h2 := roundedBlock_add 10000 E 10000 5000
  change roundedBlock 10000 E 0 15000 = _ at h2
  rw [h1, site29_block2] at h2
  have h3 := roundedBlock_add 10000 E 15000 5000
  change roundedBlock 10000 E 0 20000 = _ at h3
  rw [h2, site29_block3] at h3
  have h4 := roundedBlock_add 10000 E 20000 5000
  change roundedBlock 10000 E 0 25000 = _ at h4
  rw [h3, site29_block4] at h4
  have h5 := roundedBlock_add 10000 E 25000 5000
  change roundedBlock 10000 E 0 30000 = _ at h5
  rw [h4, site29_block5] at h5
  have h6 := roundedBlock_add 10000 E 30000 5000
  change roundedBlock 10000 E 0 35000 = _ at h6
  rw [h5, site29_block6] at h6
  have h7 := roundedBlock_add 10000 E 35000 5000
  change roundedBlock 10000 E 0 40000 = _ at h7
  rw [h6, site29_block7] at h7
  have h8 := roundedBlock_add 10000 E 40000 5000
  change roundedBlock 10000 E 0 45000 = _ at h8
  rw [h7, site29_block8] at h8
  have h9 := roundedBlock_add 10000 E 45000 5000
  change roundedBlock 10000 E 0 50000 = _ at h9
  rw [h8, site29_block9] at h9
  have h10 := roundedBlock_add 10000 E 50000 5000
  change roundedBlock 10000 E 0 55000 = _ at h10
  rw [h9, site29_block10] at h10
  have h11 := roundedBlock_add 10000 E 55000 5000
  change roundedBlock 10000 E 0 60000 = _ at h11
  rw [h10, site29_block11] at h11
  have h12 := roundedBlock_add 10000 E 60000 5000
  change roundedBlock 10000 E 0 65000 = _ at h12
  rw [h11, site29_block12] at h12
  have h13 := roundedBlock_add 10000 E 65000 5000
  change roundedBlock 10000 E 0 70000 = _ at h13
  rw [h12, site29_block13] at h13
  have h14 := roundedBlock_add 10000 E 70000 5000
  change roundedBlock 10000 E 0 75000 = _ at h14
  rw [h13, site29_block14] at h14
  have h15 := roundedBlock_add 10000 E 75000 5000
  change roundedBlock 10000 E 0 80000 = _ at h15
  rw [h14, site29_block15] at h15
  have h16 := roundedBlock_add 10000 E 80000 5000
  change roundedBlock 10000 E 0 85000 = _ at h16
  rw [h15, site29_block16] at h16
  have h17 := roundedBlock_add 10000 E 85000 5000
  change roundedBlock 10000 E 0 90000 = _ at h17
  rw [h16, site29_block17] at h17
  have h18 := roundedBlock_add 10000 E 90000 5000
  change roundedBlock 10000 E 0 95000 = _ at h18
  rw [h17, site29_block18] at h18
  have h19 := roundedBlock_add 10000 E 95000 5000
  change roundedBlock 10000 E 0 100000 = _ at h19
  rw [h18, site29_block19] at h19
  have h20 := roundedBlock_add 10000 E 100000 5000
  change roundedBlock 10000 E 0 105000 = _ at h20
  rw [h19, site29_block20] at h20
  have h21 := roundedBlock_add 10000 E 105000 5000
  change roundedBlock 10000 E 0 110000 = _ at h21
  rw [h20, site29_block21] at h21
  have h22 := roundedBlock_add 10000 E 110000 5000
  change roundedBlock 10000 E 0 115000 = _ at h22
  rw [h21, site29_block22] at h22
  have h23 := roundedBlock_add 10000 E 115000 5000
  change roundedBlock 10000 E 0 120000 = _ at h23
  rw [h22, site29_block23] at h23
  have h24 := roundedBlock_add 10000 E 120000 5000
  change roundedBlock 10000 E 0 125000 = _ at h24
  rw [h23, site29_block24] at h24
  have h25 := roundedBlock_add 10000 E 125000 5000
  change roundedBlock 10000 E 0 130000 = _ at h25
  rw [h24, site29_block25] at h25
  have h26 := roundedBlock_add 10000 E 130000 5000
  change roundedBlock 10000 E 0 135000 = _ at h26
  rw [h25, site29_block26] at h26
  have h27 := roundedBlock_add 10000 E 135000 5000
  change roundedBlock 10000 E 0 140000 = _ at h27
  rw [h26, site29_block27] at h27
  have h28 := roundedBlock_add 10000 E 140000 5000
  change roundedBlock 10000 E 0 145000 = _ at h28
  rw [h27, site29_block28] at h28
  have h29 := roundedBlock_add 10000 E 145000 5000
  change roundedBlock 10000 E 0 150000 = _ at h29
  rw [h28, site29_block29] at h29
  have h30 := roundedBlock_add 10000 E 150000 5000
  change roundedBlock 10000 E 0 155000 = _ at h30
  rw [h29, site29_block30] at h30
  have h31 := roundedBlock_add 10000 E 155000 5000
  change roundedBlock 10000 E 0 160000 = _ at h31
  rw [h30, site29_block31] at h31
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 160000
    coefficients29 (by decide) (by decide) (by decide) (by decide)
  rw [h31, site29_covariance_tail] at h
  exact h.trans (Rat.cast_le.mpr (by decide +kernel))

theorem site29_reflected :
    reflectedTest 100000000 coefficients29 (7 / 200) 29 := by decide +kernel

theorem first_twenty_nine_positive_from_one_hundred_ninety_two (N k : ℕ)
    (hN : 192 ≤ N) (hk : 0 < k) (h : k ≤ 29) : 0 < sectionCoordinate N k := by
  by_cases h₂₈ : k ≤ 28
  · exact PhysicalCardinal.Rank192.first_twenty_eight_positive_from_one_hundred_ninety_two
      N k hN hk h₂₈
  have hk₂₉ : k = 29 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    apply section_positive_of_reflected_test 100000000 coefficients29 (7 / 200) n 29
      hN _ (by decide) site29_reflected
    exact site29_energy.trans (Rat.cast_le.mpr (by decide +kernel))

#print axioms site29_energy
#print axioms site29_reflected
#print axioms first_twenty_nine_positive_from_one_hundred_ninety_two

end PhysicalCardinal.Rank192Site29
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
