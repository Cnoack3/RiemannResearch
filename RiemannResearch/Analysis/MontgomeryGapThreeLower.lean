import RiemannResearch.Analysis.MontgomeryTaylorMicroscopicDensity

/-! # A fixed-width lower bound for the actual positive-gap statistic

At width three the two-neighbor packing inequality is stronger than its
one-neighbor specialization. Every counted pair has strictly positive gap.
The optional input theorem can also use any independent estimate for the
proportion of simple critical zeros, including the published PRZZ bound.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate

/-- A lower proportion for simple critical zeros gives the actual
sharp-width lower bound, with all occurrences retained in the count. -/
theorem positiveGapMass_lower_of_simpleCriticalInput {a R z : ℝ}
    (hs : ∀ ε > 0, ∃ H : ℝ, ∀ T ≥ H,
      (a - ε) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ))
    (hR : 0 < R) (k : ℕ)
    (hz : z < (k : ℝ) * a - (k : ℝ) * (k + 1) / (2 * R)) :
    ∀ᶠ T : ℝ in atTop, z < positiveGapMass T R := by
  have hcrit : CumulativeDistinctCriticalProportion a := by
    intro ε hε
    obtain ⟨H, hH⟩ := hs ε hε
    exact ⟨H, fun T hT => (hH T hT).trans (by exact_mod_cast (trivial_chain₀ 0 T).1)⟩
  exact eventually_microscopic_gap_ge_of_distinct_fraction
    hcrit.distinct_ordinates hR k hz

/-- Using two ranks and the repository's checked Montgomery–Taylor
certificate gives a strict eventual bound at the fixed rational width 3. -/
theorem microscopic_gap_three_gt_345001_div_1000000 :
    ∀ᶠ T : ℝ in atTop, 345001/1000000 < positiveGapMass T 3 := by
  apply eventually_microscopic_gap_ge_montgomeryTaylor (by norm_num : (0:ℝ) < 3) 2
  norm_num
  linarith only [montgomeryTaylor_fraction_gt_1345001_div_2000000]

end RiemannResearch.Analysis.MontgomeryPositiveGap
