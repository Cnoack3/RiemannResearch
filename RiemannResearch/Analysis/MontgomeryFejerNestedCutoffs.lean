/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.MontgomeryFejerResolution

/-!
# Fejér resolution on nested zero cutoffs

At a fixed physical bandwidth, the oscillatory contribution of an old pair
is independent of the terminal height. The finite increment consists exactly
of ordered pairs having at least one newly admitted root. The same nesting
for the inverse-square envelope gives one dimensionless radius for a whole
closed height interval.
-/

noncomputable section
open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPoisson

private def weightedRootPair (K : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  (zeroMult p.1 : ℝ) * ((zeroMult p.2 : ℝ) * K p)

private theorem copyPair_sum_eq (T : ℝ) (K : ℂ × ℂ → ℝ) :
    (∑ i : Copies T, ∑ j : Copies T, K (i.1.1, j.1.1)) =
      ∑ p ∈ (cutoff T) ×ˢ (cutoff T), weightedRootPair K p := by
  classical
  calc
    _ = realSum T (fun ρ => realSum T (fun η => K (ρ, η))) := by
      rw [realSum_eq_copies]
      apply Finset.sum_congr rfl
      intro i hi
      rw [realSum_eq_copies]
    _ = _ := by simp only [realSum, Finset.sum_product, weightedRootPair, Finset.mul_sum]

private theorem cutoffPairs_subset {T U : ℝ} (hTU : T ≤ U) :
    (cutoff T) ×ˢ (cutoff T) ⊆ (cutoff U) ×ˢ (cutoff U) := by
  have hsub : cutoff T ⊆ cutoff U := by
    intro ρ hρ
    obtain ⟨hz, hpos, hheight⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz, hpos, hheight.trans hTU⟩
  intro p hp
  exact Finset.mem_product.mpr ⟨hsub (Finset.mem_product.mp hp).1,
    hsub (Finset.mem_product.mp hp).2⟩

/-- A different-height ordered pair's oscillatory contribution at physical
bandwidth W, counted with both analytic multiplicities. -/
def physicalFejerPair (W : ℝ) (p : ℂ × ℂ) : ℝ :=
  weightedRootPair (fun q => if q.1.im = q.2.im then 0 else
    cauchyWeight (q.1.im - q.2.im) * sincSquared W (q.1.im - q.2.im)) p

theorem physicalFejerPair_nonneg (W : ℝ) (p : ℂ × ℂ) : 0 ≤ physicalFejerPair W p := by
  unfold physicalFejerPair weightedRootPair
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg _)
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by unfold cauchyWeight; positivity) (sincSquared_nonneg _ _)

theorem fejerNonzeroGapRemainder_eq_physicalPairs (T R : ℝ) :
    fejerNonzeroGapRemainder T R =
      ∑ p ∈ (cutoff T) ×ˢ (cutoff T), physicalFejerPair (R * Real.log T) p := by
  classical
  unfold physicalFejerPair
  rw [← copyPair_sum_eq]
  simp only [fejerNonzeroGapRemainder, copyOrdinate, sincSquared, mul_assoc]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.1.1.im = j.1.1.im <;> simp only [h, if_pos, if_neg]

/-- At matching physical bandwidths the increment is exactly the contribution
from pairs for which at least one root first appears above T. -/
theorem fejerNonzeroGapRemainder_increment {T U R S : ℝ} (hTU : T ≤ U)
    (hband : R * Real.log T = S * Real.log U) :
    fejerNonzeroGapRemainder U S = fejerNonzeroGapRemainder T R +
      ∑ p ∈ ((cutoff U) ×ˢ (cutoff U)) \ ((cutoff T) ×ˢ (cutoff T)),
        physicalFejerPair (S * Real.log U) p := by
  classical
  rw [fejerNonzeroGapRemainder_eq_physicalPairs, fejerNonzeroGapRemainder_eq_physicalPairs,
    hband, add_comm, Finset.sum_sdiff (cutoffPairs_subset hTU)]

theorem fejerNonzeroGapRemainder_le_of_same_physical_band {T U R S : ℝ}
    (hTU : T ≤ U) (hband : R * Real.log T = S * Real.log U) :
    fejerNonzeroGapRemainder T R ≤ fejerNonzeroGapRemainder U S := by
  rw [fejerNonzeroGapRemainder_increment hTU hband]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => physicalFejerPair_nonneg _ p)

/-- A terminal oscillatory bound strictly below two suffices throughout the
interval at the same physical bandwidth. This can use actual phase cancellation. -/
theorem fejer_critical_line_iff_of_terminal_remainder {T U R S : ℝ}
    (hT : 1 < T) (hTU : T ≤ U) (hR : 0 < R)
    (hband : R * Real.log T = S * Real.log U) (hterminal : fejerNonzeroGapRemainder U S < 2) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ) < 2 ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  constructor
  · intro h
    exact (fejer_critical_line_iff hT).mp ⟨R, hR, by linarith only [h]⟩
  · intro hall
    have hc := (collision_eq_analyticPairCount_iff T).mpr hall
    rw [normalized_fejer_eq_collision_add_nonzeroGap hT hR, hc]
    have hrem := (fejerNonzeroGapRemainder_le_of_same_physical_band hTU hband).trans_lt hterminal
    linarith only [hrem]

/-- The cutoff dependence in the inverse-square envelope is removed by
multiplying by the square of the logarithmic height. -/
private def physicalGapCoefficient (p : ℂ × ℂ) : ℝ :=
  if p.1.im = p.2.im then 0 else
    4 * cauchyWeight (p.1.im - p.2.im) / (p.1.im - p.2.im) ^ 2

private theorem scaled_fejerGapBudget_eq {T : ℝ} (hT : 1 < T) :
    (Real.log T) ^ 2 * fejerGapBudget T =
      ∑ p ∈ (cutoff T) ×ˢ (cutoff T), weightedRootPair physicalGapCoefficient p := by
  classical
  rw [← copyPair_sum_eq]
  simp only [fejerGapBudget, Finset.mul_sum, copyOrdinate, physicalGapCoefficient]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i.1.1.im = j.1.1.im
  · simp [h]
  · simp only [if_neg h, fejerGapCoefficient, mul_pow]
    field_simp [(Real.log_pos hT).ne', sub_ne_zero.mpr h]

theorem scaled_fejerGapBudget_le {T U : ℝ} (hT : 1 < T) (hTU : T ≤ U) :
    (Real.log T) ^ 2 * fejerGapBudget T ≤ (Real.log U) ^ 2 * fejerGapBudget U := by
  classical
  rw [scaled_fejerGapBudget_eq hT, scaled_fejerGapBudget_eq (hT.trans_le hTU)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (cutoffPairs_subset hTU)
  intro p _ _
  unfold weightedRootPair physicalGapCoefficient
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg _)
  split_ifs
  · exact le_rfl
  · unfold cauchyWeight
    positivity

/-- One dimensionless radius resolves the nonzero-gap remainder below one
pair at every T in [a,U]. Only the upper cutoff supplies the finite gap budget. -/
theorem fejerNonzeroGapRemainder_lt_one_on_interval {a U R : ℝ} (ha : 1 < a)
    (hR : 0 < R) (hband : Real.log U * fejerResolvingRadius U ≤ Real.log a * R)
    {T : ℝ} (haT : a ≤ T) (hTU : T ≤ U) : fejerNonzeroGapRemainder T R < 1 := by
  have hT := ha.trans_le haT
  have hU := hT.trans_le hTU
  have hlogTU : Real.log U * fejerResolvingRadius U ≤ Real.log T * R :=
    hband.trans (mul_le_mul_of_nonneg_right (Real.log_le_log (zero_lt_one.trans ha) haT) hR.le)
  have hsq := mul_self_le_mul_self
    (mul_nonneg (Real.log_pos hU).le (fejerResolvingRadius_pos U).le) hlogTU
  have hr : (fejerResolvingRadius U) ^ 2 = fejerGapBudget U + 1 :=
    Real.sq_sqrt (by linarith only [fejerGapBudget_nonneg U])
  have hupper : (Real.log T) ^ 2 * fejerGapBudget T < (Real.log T) ^ 2 * R ^ 2 := calc
    _ ≤ (Real.log U) ^ 2 * fejerGapBudget U := scaled_fejerGapBudget_le hT hTU
    _ < (Real.log U) ^ 2 * (fejerGapBudget U + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos (Real.log_pos hU))
    _ = (Real.log U * fejerResolvingRadius U) ^ 2 := by rw [mul_pow, hr]
    _ ≤ (Real.log T * R) ^ 2 := by simpa only [pow_two] using hsq
    _ = _ := mul_pow _ _ _
  have hbudget : fejerGapBudget T < R ^ 2 := by
    by_contra! h
    exact (not_le_of_gt hupper) (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply (fejerNonzeroGapRemainder_le_gapBudget hT hR).trans_lt
  apply (div_lt_iff₀ (sq_pos_of_pos hR)).2
  simpa only [one_mul] using hbudget

/-- A single radius and the terminal inverse-gap budget yield the complete
strict Fejér test simultaneously throughout an entire closed interval. -/
theorem fejer_critical_line_iff_on_interval {a U R : ℝ} (ha : 1 < a) (hR : 0 < R)
    (hband : Real.log U * fejerResolvingRadius U ≤ Real.log a * R)
    {T : ℝ} (haT : a ≤ T) (hTU : T ≤ U) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ) < 2 ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  apply fejer_critical_line_iff_of_terminal_remainder (ha.trans_le haT) le_rfl hR rfl
  exact (fejerNonzeroGapRemainder_lt_one_on_interval ha hR hband haT hTU).trans (by norm_num)

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerNonzeroGapRemainder_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerNonzeroGapRemainder_increment
/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.scaled_fejerGapBudget_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scaled_fejerGapBudget_le
/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_critical_line_iff_on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_critical_line_iff_on_interval

end RiemannResearch.Analysis.MontgomeryFormFactor
