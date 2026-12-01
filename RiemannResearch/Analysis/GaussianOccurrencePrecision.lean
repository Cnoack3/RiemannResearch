import RiemannResearch.Analysis.GaussianExcessSharpening
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer

/-! One-sided absolute collision test at the calibrated Gaussian precision.
The arithmetic upper bound needed at arbitrarily large cutoffs is an open condition. -/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

open ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Difference between the two diagonal conventions. Adding this repeat count
to the distinct-root detector restores collisions from a multiple line zero. -/
theorem calibratedOccurrencePower_eq_rootExcess_add (T : ℝ) :
    absoluteGaussianExcess (distinctRootGaussianPrecision T) T =
      calibratedSineRootExcess T +
        (multiplicityExcess (cutoff T) zeroMult : ℝ) +
        (Ncount 0 T : ℝ) * sinePalmGaussianMass (distinctRootGaussianPrecision T) := by
  unfold calibratedSineRootExcess reconstructedDistinctRootMass
  ring

/-- Unequal-ordinate terms are positive. Only the reconstruction error is paid
on the lower side; the upper side also pays the calibrated unequal-gap bound. -/
theorem calibratedOccurrencePower_one_sided {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T) :
    let C := absoluteGaussianExcess (distinctRootGaussianPrecision T) T
    let E := (actualCollision T : ℝ) - (Ncount 0 T : ℝ)
    let ε := 1 / (1152 * (Ncount 0 T : ℝ)^2)
    E - ε ≤ C ∧ C ≤ E + 1 / 8 + ε := by
  dsimp only
  let a := distinctRootGaussianPrecision T
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp := reconstructedDistinctRoot_inverseCountSq_error (T := T) hN ha
  rw [distinctRootGaussianMass, reconstructedDistinctRootMass] at hp
  have hcol := actualCollision_eq_rootDiagonal_add T
  rw [multiplicityCollision_eq_count_add_excess,
      show multiplicityCount (cutoff T) zeroMult = Ncount 0 T from (count_eq_sum T).symm] at hcol
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hcol
  simp only [Nat.cast_add] at hcast
  have hu₀ := unequalGaussianTotal_nonneg a T
  have hu : unequalGaussianTotal a T ≤ 1 / 8 := (distinctRootGaussianPrecision_bounds hT hN).2
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  change _ ≤ absoluteGaussianExcess a T ∧ absoluteGaussianExcess a T ≤ _
  constructor <;> linarith only [hlo, hhi, hcast, hu₀, hu]

/-- A threshold within inverse-square precision of the first possible collision. -/
theorem calibratedOccurrencePower_lt_two_sub_error_iff {T : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) :
    absoluteGaussianExcess (distinctRootGaussianPrecision T) T <
        2 - 1 / (1152 * (Ncount 0 T : ℝ)^2) ↔
      actualCollision T < Ncount 0 T + 2 := by
  obtain ⟨hlo, hhi⟩ := calibratedOccurrencePower_one_sided hT hN
  constructor
  · intro h
    have hr : (actualCollision T : ℝ) < (Ncount 0 T : ℝ) + 2 := by
      linarith only [hlo, h]
    exact_mod_cast hr
  · intro h
    have hsum := actualCollision_eq_count_add_excess T
    obtain ⟨k, hk⟩ := actualCollision_sub_count_even T
    have heq : actualCollision T = Ncount 0 T := by omega
    rw [heq] at hhi
    have hn₁ : 1 ≤ Ncount 0 T := hN
    have h1 : 1 ≤ (Ncount 0 T : ℝ) := by exact_mod_cast hn₁
    have hden : 1152 ≤ 1152 * (Ncount 0 T : ℝ)^2 := by nlinarith [sq_nonneg ((Ncount 0 T : ℝ) - 1)]
    have hε : 1 / (1152 * (Ncount 0 T : ℝ)^2) ≤ 1 / 1152 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    linarith only [hhi, hε]

theorem cofinal_calibratedOccurrencePower_lt_two_sub_error_iff :
    (∃ᶠ T : ℝ in atTop, absoluteGaussianExcess (distinctRootGaussianPrecision T) T <
      2 - 1 / (1152 * (Ncount 0 T : ℝ)^2)) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply Iff.trans _ MontgomeryFormFactor.frequently_collision_lt_count_add_two_iff_global
  have he := (eventually_gt_atTop (1 : ℝ)).and eventually_count_pos
  constructor
  · intro h
    exact (h.and_eventually he).mono fun T ⟨ht, hT, hN⟩ =>
      (calibratedOccurrencePower_lt_two_sub_error_iff hT hN).mp ht
  · intro h
    exact (h.and_eventually he).mono fun T ⟨ht, hT, hN⟩ =>
      (calibratedOccurrencePower_lt_two_sub_error_iff hT hN).mpr ht

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.cofinal_calibratedOccurrencePower_lt_two_sub_error_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_calibratedOccurrencePower_lt_two_sub_error_iff

end RiemannResearch.Analysis.ActualZeroOrdinate
