import RiemannResearch.RH.PhysicalCardinalRank192Site30
import RiemannResearch.RH.PhysicalCardinalRank64Site31
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block0
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block1
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block2
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block3
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block4
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block5
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block6
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block7
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block8
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block9
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block10
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block11
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block12
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block13
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block14
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block15
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block16
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block17
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block18
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block19
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block20
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block21
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block22
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block23
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block24
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block25
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block26
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block27
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block28
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block29
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block30
import RiemannResearch.RH.PhysicalCardinalRank192Site32Block31
import RiemannResearch.RH.PhysicalCardinalRank192Site32Tail

/-!
# A rank-192 trial for physical site 32

Source: direct finite residue optimization in the original digamma-section mean
ladder. The previously isolated exact site-31 witness is first joined to the
contiguous prefix through site 30. A new conductors-2-through-193 trial and
160,000-site head then extend that prefix through site 32. The infinite tail
retains the signed covariance and explicit Abel remainder.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site32
open ResidueCeiling

theorem site32_energy :
    ‖hilbertOne - trial 100000000 coefficients32‖ ^ 2 ≤
      ((6912899696411773541872133 / 227559822240000000000000000 : ℚ) : ℝ) := by
  let E := errorNumerator 100000000 coefficients32
  have h1 := roundedBlock_add 10000 E 5000 5000
  change roundedBlock 10000 E 0 10000 = _ at h1
  rw [site32_block0, site32_block1] at h1
  have h2 := roundedBlock_add 10000 E 10000 5000
  change roundedBlock 10000 E 0 15000 = _ at h2
  rw [h1, site32_block2] at h2
  have h3 := roundedBlock_add 10000 E 15000 5000
  change roundedBlock 10000 E 0 20000 = _ at h3
  rw [h2, site32_block3] at h3
  have h4 := roundedBlock_add 10000 E 20000 5000
  change roundedBlock 10000 E 0 25000 = _ at h4
  rw [h3, site32_block4] at h4
  have h5 := roundedBlock_add 10000 E 25000 5000
  change roundedBlock 10000 E 0 30000 = _ at h5
  rw [h4, site32_block5] at h5
  have h6 := roundedBlock_add 10000 E 30000 5000
  change roundedBlock 10000 E 0 35000 = _ at h6
  rw [h5, site32_block6] at h6
  have h7 := roundedBlock_add 10000 E 35000 5000
  change roundedBlock 10000 E 0 40000 = _ at h7
  rw [h6, site32_block7] at h7
  have h8 := roundedBlock_add 10000 E 40000 5000
  change roundedBlock 10000 E 0 45000 = _ at h8
  rw [h7, site32_block8] at h8
  have h9 := roundedBlock_add 10000 E 45000 5000
  change roundedBlock 10000 E 0 50000 = _ at h9
  rw [h8, site32_block9] at h9
  have h10 := roundedBlock_add 10000 E 50000 5000
  change roundedBlock 10000 E 0 55000 = _ at h10
  rw [h9, site32_block10] at h10
  have h11 := roundedBlock_add 10000 E 55000 5000
  change roundedBlock 10000 E 0 60000 = _ at h11
  rw [h10, site32_block11] at h11
  have h12 := roundedBlock_add 10000 E 60000 5000
  change roundedBlock 10000 E 0 65000 = _ at h12
  rw [h11, site32_block12] at h12
  have h13 := roundedBlock_add 10000 E 65000 5000
  change roundedBlock 10000 E 0 70000 = _ at h13
  rw [h12, site32_block13] at h13
  have h14 := roundedBlock_add 10000 E 70000 5000
  change roundedBlock 10000 E 0 75000 = _ at h14
  rw [h13, site32_block14] at h14
  have h15 := roundedBlock_add 10000 E 75000 5000
  change roundedBlock 10000 E 0 80000 = _ at h15
  rw [h14, site32_block15] at h15
  have h16 := roundedBlock_add 10000 E 80000 5000
  change roundedBlock 10000 E 0 85000 = _ at h16
  rw [h15, site32_block16] at h16
  have h17 := roundedBlock_add 10000 E 85000 5000
  change roundedBlock 10000 E 0 90000 = _ at h17
  rw [h16, site32_block17] at h17
  have h18 := roundedBlock_add 10000 E 90000 5000
  change roundedBlock 10000 E 0 95000 = _ at h18
  rw [h17, site32_block18] at h18
  have h19 := roundedBlock_add 10000 E 95000 5000
  change roundedBlock 10000 E 0 100000 = _ at h19
  rw [h18, site32_block19] at h19
  have h20 := roundedBlock_add 10000 E 100000 5000
  change roundedBlock 10000 E 0 105000 = _ at h20
  rw [h19, site32_block20] at h20
  have h21 := roundedBlock_add 10000 E 105000 5000
  change roundedBlock 10000 E 0 110000 = _ at h21
  rw [h20, site32_block21] at h21
  have h22 := roundedBlock_add 10000 E 110000 5000
  change roundedBlock 10000 E 0 115000 = _ at h22
  rw [h21, site32_block22] at h22
  have h23 := roundedBlock_add 10000 E 115000 5000
  change roundedBlock 10000 E 0 120000 = _ at h23
  rw [h22, site32_block23] at h23
  have h24 := roundedBlock_add 10000 E 120000 5000
  change roundedBlock 10000 E 0 125000 = _ at h24
  rw [h23, site32_block24] at h24
  have h25 := roundedBlock_add 10000 E 125000 5000
  change roundedBlock 10000 E 0 130000 = _ at h25
  rw [h24, site32_block25] at h25
  have h26 := roundedBlock_add 10000 E 130000 5000
  change roundedBlock 10000 E 0 135000 = _ at h26
  rw [h25, site32_block26] at h26
  have h27 := roundedBlock_add 10000 E 135000 5000
  change roundedBlock 10000 E 0 140000 = _ at h27
  rw [h26, site32_block27] at h27
  have h28 := roundedBlock_add 10000 E 140000 5000
  change roundedBlock 10000 E 0 145000 = _ at h28
  rw [h27, site32_block28] at h28
  have h29 := roundedBlock_add 10000 E 145000 5000
  change roundedBlock 10000 E 0 150000 = _ at h29
  rw [h28, site32_block29] at h29
  have h30 := roundedBlock_add 10000 E 150000 5000
  change roundedBlock 10000 E 0 155000 = _ at h30
  rw [h29, site32_block30] at h30
  have h31 := roundedBlock_add 10000 E 155000 5000
  change roundedBlock 10000 E 0 160000 = _ at h31
  rw [h30, site32_block31] at h31
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 160000
    coefficients32 (by decide) (by decide) (by decide) (by decide)
  rw [h31, site32_covariance_tail] at h
  exact h.trans (Rat.cast_le.mpr (by decide +kernel))

theorem site32_reflected :
    reflectedTest 100000000 coefficients32 (31 / 1000) 32 := by decide +kernel

/- The existing exact site-32 witness has enough reflected-ball slack to
certify the quantitative lower bound `1/10`, not merely positivity. -/
set_option maxRecDepth 100000 in
theorem site32_margin_test :
    reflectedMarginTest 100000000 coefficients32 (31 / 1000) (1 / 10) 32 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem site32_gt_one_tenth :
    (1 / 10 : ℝ) < sectionCoordinate 192 32 := by
  have h := section_gt_of_reflected_margin_test
    100000000 coefficients32 (31 / 1000) (1 / 10) 191 32
    (by decide) (site32_energy.trans (Rat.cast_le.mpr (by decide +kernel)))
    (by decide) site32_margin_test
  convert h using 1 <;> norm_num

theorem first_thirty_one_positive_from_one_hundred_ninety_two (N k : ℕ)
    (hN : 192 ≤ N) (hk : 0 < k) (h : k ≤ 31) : 0 < sectionCoordinate N k := by
  by_cases h₃₀ : k ≤ 30
  · exact PhysicalCardinal.Rank192Site30.first_thirty_positive_from_one_hundred_ninety_two
      N k hN hk h₃₀
  have hk₃₁ : k = 31 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    exact PhysicalCardinal.Rank64.site31_positive n (by omega)

theorem first_thirty_two_positive_from_one_hundred_ninety_two (N k : ℕ)
    (hN : 192 ≤ N) (hk : 0 < k) (h : k ≤ 32) : 0 < sectionCoordinate N k := by
  by_cases h₃₁ : k ≤ 31
  · exact first_thirty_one_positive_from_one_hundred_ninety_two N k hN hk h₃₁
  have hk₃₂ : k = 32 := by omega
  subst k
  cases N with
  | zero => omega
  | succ n =>
    apply section_positive_of_reflected_test 100000000 coefficients32 (31 / 1000) n 32
      hN _ (by decide) site32_reflected
    exact site32_energy.trans (Rat.cast_le.mpr (by decide +kernel))

/-- Exact signed numerator of the first site omitted by the rank-192/site-32
witness. Keeping this equality separate records why the attempted extension
of the same arithmetic trial fails. -/
theorem site33_raw_value :
    rawValue 0 coefficients32 33 = 184764920 := by
  decide +kernel

/-- The existing site-32 trial does not certify site 33: its complete error
allowance is larger than the reflected point threshold there. This is a
failure of this witness, not a sign assertion about the actual section. -/
theorem site33_reflected_failure :
    ¬ reflectedTest 100000000 coefficients32 (31 / 1000) 33 := by
  decide +kernel

/-- Concrete progress toward the cofinal-prefix lower-bound criterion: every
requested prefix through site 32 has a cofinal nonnegative realization,
already at stage 192. The known negative coordinate at stage 11 and site
9856 is outside this head and is not discarded. -/
theorem cofinal_nonnegative_prefix_through_thirty_two
    (K : ℕ) (hK : K ≤ 32) :
    ∃ N : ℕ, K ≤ N ∧ ∀ k : ℕ, 0 < k → k ≤ K →
      0 ≤ sectionCoordinate (N + 1) k := by
  refine ⟨191, by omega, fun k hk hkK => ?_⟩
  exact (first_thirty_two_positive_from_one_hundred_ninety_two 192 k
    (by norm_num) hk (by omega)).le

#print axioms site32_energy
#print axioms site32_reflected
#print axioms site32_margin_test
#print axioms site32_gt_one_tenth
#print axioms first_thirty_one_positive_from_one_hundred_ninety_two
#print axioms first_thirty_two_positive_from_one_hundred_ninety_two
#print axioms site33_raw_value
#print axioms site33_reflected_failure
#print axioms cofinal_nonnegative_prefix_through_thirty_two

end PhysicalCardinal.Rank192Site32
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
