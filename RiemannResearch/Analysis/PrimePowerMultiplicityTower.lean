import RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision

/-! # Prime-power tower for pointwise ordinate-collision detection

At level M the two-prime tower contains all words 2^a 3^b with
0 ≤ a,b < M. Its positive kernel is the product of the normalized Fejér
kernels at 2 and 3. The two prime phases jointly separate real ordinates.
The imported finite-height theorem shows that the tower converges to the
exact number of zero consecutive gaps, with all analytic multiplicities
retained.

The cofinal strict-certificate criterion is already formalized in
ConsecutiveTwoPrimeCollision.lean. This module gives the tower a stable
entry point and records the exact analytic bottleneck: the width must grow
at least on the logarithmic scale, while the existing uniform all-word
Landau error becomes too large at the extreme word 6^M.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimePowerMultiplicityTower

open RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision
open RiemannResearch.Analysis.ActualZeroOrdinate

/-- The level-M prime-power tower score on genuine adjacent zero occurrences. -/
def towerScore (T : ℝ) (M : ℕ) : ℝ := score T M

/-- Fixed-height tower convergence to the exact integer number of tied
consecutive occurrences. -/
theorem towerScore_tendsto_collision_count (T : ℝ) :
    Tendsto (fun M : ℕ => towerScore T (M + 1)) atTop
      (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  simpa [towerScore] using tendsto_score T

/-- A strict level below one is equivalent to vanishing total ordinate-collision
excess. This is an exact finite-height statement, not a density-one statement. -/
theorem towerScore_certificate_iff (T : ℝ) :
    (∃ M : ℕ, 0 < M ∧ towerScore T M < 1) ↔
      (∑ τ ∈ RiemannResearch.Analysis.ActualZeroCollisionCertificate.actualOrdinateSupport T,
        RiemannResearch.Analysis.ActualZeroCollisionCertificate.actualOrdinateMultiplicity T τ *
          (RiemannResearch.Analysis.ActualZeroCollisionCertificate.actualOrdinateMultiplicity T τ - 1)) < 2 := by
  simpa [towerScore] using (excess_lt_two_iff_exists_score T).symm

/-- Cofinal strict tower certificates are equivalent to RH and pointwise
simplicity of every nontrivial zero. -/
theorem cofinal_tower_certificate_iff_global :
    (∃ᶠ T : ℝ in atTop, ∃ M : ℕ, 0 < M ∧ towerScore T M < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  simpa [towerScore] using cofinal_score_iff_global

/-- Widths below the logarithmic threshold cannot certify no collisions. -/
theorem eventually_towerScore_ge_one_in_log_band {b : ℝ}
    (hb : b < 1 / (2 * Real.pi)) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ,
      (m : ℝ) * (Real.log 2 + Real.log 3) ≤ b * Real.log T →
        1 ≤ towerScore T (m + 1) := by
  simpa [towerScore] using eventually_score_ge_one_in_log_band hb

/-- The existing all-word Landau envelope is eventually too large to close
the all-pair route at the necessary tower width. -/
theorem tower_extreme_word_budget {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℝ, 0 ≤ N →
      N ^ 2 < (N + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 →
      N + 2 < (C ^ 2 * ((6 : ℝ) ^ m) ^ 5) / ((m + 1 : ℕ) : ℝ) ^ 4 := by
  exact extreme_word_landau_budget hC

end RiemannResearch.Analysis.PrimePowerMultiplicityTower
