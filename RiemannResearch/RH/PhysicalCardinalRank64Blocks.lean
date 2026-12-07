import RiemannResearch.RH.RoundedResidueTrialEnergy
import RiemannResearch.RH.PhysicalCardinalResidueTrials

/-!
# Four-block assembly for rank-64 site certificates

Christian Noack's December 2026 trials use denominator 10⁸ and energy unit 10⁻¹².
The four disjoint blocks cover the physical sites 1 through 20,000.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

theorem energy_of_four_blocks (a : List ℤ) (b₀ b₁ b₂ b₃ : ℕ) (t C : ℚ)
    (h₀ : roundedBlock 10000 (errorNumerator 100000000 a) 0 5000 = b₀)
    (h₁ : roundedBlock 10000 (errorNumerator 100000000 a) 5000 5000 = b₁)
    (h₂ : roundedBlock 10000 (errorNumerator 100000000 a) 10000 5000 = b₂)
    (h₃ : roundedBlock 10000 (errorNumerator 100000000 a) 15000 5000 = b₃)
    (ht : covarianceTailBound 100000000 20000 a = t)
    (hc : ((b₀ + b₁ + b₂ + b₃ : ℕ) : ℚ) / 1000000000000 + t ≤ C) :
    ‖hilbertOne - trial 100000000 a‖ ^ 2 ≤ (C : ℝ) := by
  let E := errorNumerator 100000000 a
  have hhead : roundedBlock 10000 E 0 20000 = b₀ + b₁ + b₂ + b₃ := by
    calc
      _ = roundedBlock 10000 E 0 15000 + roundedBlock 10000 E 15000 5000 :=
        roundedBlock_add 10000 E 15000 5000
      _ = (roundedBlock 10000 E 0 10000 + roundedBlock 10000 E 10000 5000) +
          roundedBlock 10000 E 15000 5000 := by rw [roundedBlock_add 10000 E 10000 5000]
      _ = _ := by
        rw [roundedBlock_add 10000 E 5000 5000, h₀, h₁, h₂, h₃]
  have h := trial_error_le_rounded_covariance 100000000 1000000000000 10000 20000 a
    (by decide) (by decide) (by decide) (by decide)
  change roundedBlock 10000 (errorNumerator 100000000 a) 0 20000 = _ at hhead
  rw [hhead, ht] at h
  exact h.trans (Rat.cast_le.mpr hc)

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
