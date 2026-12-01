import RiemannResearch.RH.PhysicalCardinalResidueTrialTwelve

/-!
# A rank-forty reflected residue certificate

Source: constrained rational residue search requested by Christian Noack,
December 2026. Floating-point optimization was used only to find the integer
vector below. Lean checks the complete 50,000-site ceiling prefix, the infinite
Pareto tail, and every reflected inequality exactly.

This certificate extends the available cofinal-head witness from length fourteen
to length seventeen. Because it uses forty conductors, it applies from rank forty
onward and does not establish the diagonal sign condition at ranks fifteen
through seventeen.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

def fortyCoefficients : List ℤ :=
  [471, 310, 26, 162, -105, 103, -4, 8, -57, 56, -10, 43, -30, -39, -10, 41,
    -4, 25, -2, -17, -16, 17, 5, -1, -13, -1, -5, 9, 16, 8, 4, -9, -14, -7,
    3, 9, -9, -8, 1, 11]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
-- Exact reduction of the 50,000-site integer ceiling certificate.
theorem forty_ceiling_sum :
    ceilingSum 1000 (errorNumerator 1000 fortyCoefficients) 50000 = 12901177 := by
  decide +kernel

theorem forty_trial_error :
    ‖hilbertOne - trial 1000 fortyCoefficients‖ ^ 2 ≤ (547 : ℝ) / 40000 := by
  have hb := errorNumerator_abs_le 1000 6179 fortyCoefficients
    (by decide +kernel) (by decide +kernel)
  have h := trial_error_le_ceiling 1000 1000 50000 6179 fortyCoefficients
    (by decide) (by decide) hb
  rw [forty_ceiling_sum] at h
  norm_num at h
  exact h.trans (by norm_num)

theorem first_seventeen_positive_from_forty (n k : ℕ) (hn : 40 ≤ n + 1) (hk : 0 < k)
    (h : k ≤ 17) : 0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 1000 fortyCoefficients (547 / 40000) 17 n
    hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using forty_trial_error

/-- An exact witness for the length-seventeen instance of the open cofinal-head input. -/
theorem reflected_head_seventeen_exists :
    ∃ (D : ℕ) (a : List ℤ) (C : ℚ), 0 < D ∧
      ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ) ∧
      ∀ j : Fin 17, reflectedTest D a C (j.val + 1) := by
  refine ⟨1000, fortyCoefficients, 547 / 40000, by norm_num, ?_, by decide +kernel⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat] using forty_trial_error

/-- The new rank-forty witness first fails its reflected test at site eighteen. -/
theorem forty_first_omitted_reflected_test :
    ¬ reflectedTest 1000 fortyCoefficients (547 / 40000) 18 := by
  decide +kernel

#print axioms forty_trial_error
#print axioms first_seventeen_positive_from_forty
#print axioms reflected_head_seventeen_exists
#print axioms forty_first_omitted_reflected_test

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
