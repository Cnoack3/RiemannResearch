import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerRecovery
import RiemannResearch.Analysis.MontgomeryFejerDensity
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerGapMass
import RiemannResearch.Analysis.MontgomeryFejerLinearGrid
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryFejerRationalMinimum
import RiemannResearch.Analysis.FejerBandwidthAverage
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Real.Sqrt
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering the even cross count with a two-unit error budget

Source: the ordered-pair symmetry in the user's Fejér criteria. Parity follows
from the two sums of squares and survives arbitrary analytic multiplicities.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

/-- Both diagonals are congruent to the number of occurrences modulo two. -/
theorem distinctZeroCollision_even (T : ℝ) : Even (distinctZeroCollision T) := by
  classical
  have hp (s : Finset ℂ) :
      (∑ ρ ∈ s, zeroMult ρ ^ 2) % 2 = (∑ ρ ∈ s, zeroMult ρ) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
        Nat.add_mod (zeroMult a), ih, pow_two, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (zeroMult a) with h | h <;> rw [h] <;> norm_num
  have ha : analyticPairCount T % 2 = Ncount 0 T % 2 := by
    rw [analyticPairCount_eq_sum_sq, count_eq_sum]
    exact hp _
  obtain ⟨m, hm⟩ := actualCollision_sub_count_even T
  have hN : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    exact Nat.le_add_right ..
  have hc := collision_eq_analytic_add_distinctZeroCollision T
  exact ⟨distinctZeroCollision T / 2, by omega⟩

end RiemannResearch.Analysis.ActualZeroCollisionCertificate

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroCollisionCertificate

private theorem decode_even {T v : ℝ} (hl : (distinctZeroCollision T : ℝ) ≤ v)
    (hu : v < (distinctZeroCollision T : ℝ) + 2) :
    2 * ⌊v / 2⌋ = (distinctZeroCollision T : ℤ) := by
  obtain ⟨m, hm⟩ := distinctZeroCollision_even T
  rw [hm, Nat.cast_add] at hl hu ⊢
  have he : ⌊v / 2⌋ = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    constructor <;> linarith only [hl, hu]
  rw [he, two_mul]

/-- Two units suffice for the exact count. The radius need only satisfy R² > B/2. -/
theorem fejer_even_recovery {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    (hB : fejerGapBudget T < 2 * R ^ 2) :
    let v := (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ)
    2 * ⌊v / 2⌋ = (distinctZeroCollision T : ℤ) := by
  dsimp only
  rw [normalized_fejer_sub_analytic_eq hT hR]
  have hg := (fejerNonzeroGapRemainder_le_gapBudget hT hR).trans_lt
    ((div_lt_iff₀ (by positivity : 0 < R ^ 2)).mpr hB)
  exact decode_even (le_add_of_nonneg_right (fejerNonzeroGapRemainder_nonneg T R))
    (by linarith only [hg])

/-- The radius and mesh share a single two-unit budget. -/
theorem grid_even_recovery {T R : ℝ} (hT : 1 < T) (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hb : fejerGapBudget T / R ^ 2 +
      (fejerArithmeticGridStep T R M) ^ 2 / 3 * fejerGapMass T < 2) :
    2 * ⌊(fejerArithmeticGridEnergy T R M - (analyticPairCount T : ℝ)) / 2⌋ =
      (distinctZeroCollision T : ℤ) := by
  obtain ⟨hl, hu⟩ := grid_surplus_le_gapMass hT hR hM
  have he := normalized_fejer_sub_analytic_eq hT hR
  apply decode_even
  · linarith only [hl, he, fejerNonzeroGapRemainder_nonneg T R]
  · linarith only [hb, he, hu, fejerNonzeroGapRemainder_le_gapBudget hT hR]

/-- Under RH there is no need for the extra unit in the squared resolving radius. -/
theorem fejer_strict_of_RH {T R : ℝ} (hRH : RiemannHypothesis)
    (hT : 1 < T) (hR : 0 < R) (hB : fejerGapBudget T < R ^ 2) :
    let v := (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ)
    0 ≤ v ∧ v < 1 := by
  dsimp only
  rw [fejer_sub_analytic_eq_gap_of_RH hRH hT hR]
  exact ⟨fejerNonzeroGapRemainder_nonneg T R, (fejerNonzeroGapRemainder_le_gapBudget hT hR).trans_lt
    ((div_lt_one (by positivity : 0 < R ^ 2)).mpr hB)⟩

open FejerBandwidthAverage

/-- The same selected numerator decodes the count with a two-unit allowance.
The measured zero-frequency deficit can also certify ordinary flooring. -/
theorem rationalGridMinimum_even :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 2 ≤ q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      6 * fejerGapMass T < 89 * (q : ℝ) ^ 2 →
      ∃ hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let V := rationalGridMinimum T R M q hn
        2 * ⌊V / 2⌋ = (distinctZeroCollision T : ℤ) ∧
        (6 * fejerGapMass T < 17 * (q : ℝ) ^ 2 → ⌊V⌋ = (distinctZeroCollision T : ℤ)) := by
  obtain ⟨C, hC, hsel⟩ := exists_grid_linear_error
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hsize hb
  have hp : 0 < q := by omega
  have hp' : 0 < (q : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨k, hk, hu⟩ := hsel T R M q hT hM hp hr hsize (fun _ => hq)
  have ht : 1 < T := by linarith
  have hw := one_le_fejer_bandwidth_of_double_resolving_radius hT hr
  have hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty := ⟨k, hk⟩
  let V := rationalGridMinimum T R M q hn
  have hl : (distinctZeroCollision T : ℝ) ≤ V := by
    unfold V rationalGridMinimum
    apply Finset.le_inf'
    intro j hj
    have hjw := ((mem_rationalBandwidthGrid_iff hp j).mp hj).1
    exact cross_le_grid_sub_analytic ht
      (div_pos ((zero_lt_one.trans_le hw).trans_le hjw) (Real.log_pos ht)) hM
  have hv : V < (distinctZeroCollision T : ℝ) + 55 / 72 +
      fejerGapMass T / (12 * (q : ℝ) ^ 2) := by
    unfold V rationalGridMinimum
    exact lt_of_le_of_lt (Finset.inf'_le _ hk) hu
  have hd : 0 < 12 * (q : ℝ) ^ 2 := by positivity
  have htwo : fejerGapMass T / (12 * (q : ℝ) ^ 2) < 89 / 72 :=
    (div_lt_iff₀ hd).mpr (by linarith only [hb])
  refine ⟨hn, decode_even hl (by linarith only [hv, htwo]), ?_⟩
  intro h
  have hone : fejerGapMass T / (12 * (q : ℝ) ^ 2) < 17 / 72 :=
    (div_lt_iff₀ hd).mpr (by linarith only [h])
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  exact ⟨hl, show V < (distinctZeroCollision T : ℝ) + 1 by linarith only [hv, hone]⟩

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_even_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_even_recovery

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.grid_even_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grid_even_recovery

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_strict_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_strict_of_RH

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_even

end RiemannResearch.Analysis.MontgomeryFormFactor
