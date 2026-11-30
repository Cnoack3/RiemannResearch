import RiemannResearch.CategoryTheory.ParetoCharacterCrossShortfall
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.LegalTailMeanCapacityZeroProduct
import RiemannResearch.RH.ParetoConductor241Covariance
import RiemannResearch.RH.MixedCaptureLegalTrials
import RiemannResearch.RH.MobiusCoefficientStabilization

/-! # The limiting two-prime shortfall and the legal tail capacities

The constant in the finite-character shortfall is determined by the base-stage
capacity. Comparing it with the supremum of the rescaled capacities keeps the
additional projection gap explicit. The Mellin product and the conductor-241
trial then bound the same limiting quantity from opposite sides.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.CategoryTheory.ParetoCharacterScreenedEnergy

open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.PrimePowerSchur
open CoefficientStabilization MixedConductorBasis
open RiemannResearch.Analysis.SingleObservationProjection

/-- The part of the diagonal upper bound which remains after both character tails vanish. -/
def diagonalShortfallLimit : ℝ :=
  ((Real.log 2)^2 + (Real.log 3)^2) * (‖normalizedScreenedTwo‖^2 - 1)

private theorem baseCapacity_pos : 0 < normalizedLegalTailMeanCapacity 0 := by
  rw [normalizedLegalTailMeanCapacity_zero]
  exact one_sub_limitEnergy_pos

private theorem baseCapacity_le_sup :
    normalizedLegalTailMeanCapacity 0 ≤ ⨆ K, normalizedLegalTailMeanCapacity K := by
  have hb : BddAbove (Set.range normalizedLegalTailMeanCapacity) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (legalTailMeanCapacity_normalized_bounds k).2
  exact le_ciSup hb 0

/-- The inverse base capacity, with the unit contribution removed, gives the limit. -/
theorem diagonalShortfallLimit_eq_baseCapacity :
    diagonalShortfallLimit = ((Real.log 2)^2 + (Real.log 3)^2) *
      (1 / normalizedLegalTailMeanCapacity 0 - 1) := by
  rw [diagonalShortfallLimit, normalizedScreenedTwo_norm_sq, normalizedLegalTailMeanCapacity_zero]

/-- Separate the rescaled capacity deficit and the gap from physical base to supremum. -/
theorem diagonalShortfallLimit_capacity_split :
    let base := normalizedLegalTailMeanCapacity 0
    let sup := ⨆ K, normalizedLegalTailMeanCapacity K
    diagonalShortfallLimit = ((Real.log 2)^2 + (Real.log 3)^2) *
      ((1 - sup) / sup + (sup - base) / (base * sup)) := by
  let c := ⨆ K, normalizedLegalTailMeanCapacity K
  have hc : 0 < c := baseCapacity_pos.trans_le baseCapacity_le_sup
  change diagonalShortfallLimit = _ * ((1 - c) / c +
    (c - normalizedLegalTailMeanCapacity 0) / (normalizedLegalTailMeanCapacity 0 * c))
  rw [diagonalShortfallLimit_eq_baseCapacity]
  congr 1
  field_simp [baseCapacity_pos.ne', hc.ne'] <;> ring

/-- Every finite family of distinct right zeros gives a reciprocal-product floor. -/
theorem diagonalShortfallLimit_ge_zeroProduct {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hzre : ∀ i, (1 / 2 : ℝ) < (z i).re) (hinj : Function.Injective z)
    (hz1 : ∀ i, z i ≠ 1) (hzero : ∀ i, riemannZeta (z i) = 0) :
    ((Real.log 2)^2 + (Real.log 3)^2) * (1 / mellinZeroProduct z - 1) ≤
      diagonalShortfallLimit := by
  have h : normalizedLegalTailMeanCapacity 0 ≤ mellinZeroProduct z :=
    legalTailMeanCapacity_finite_zero_product_gap 0 z hzre hinj hz1 hzero
  rw [diagonalShortfallLimit_eq_baseCapacity]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (one_div_le_one_div_of_le baseCapacity_pos h) _) (by positivity)

/-- A tolerance for the limiting character shortfall is met exactly when some finite legal
squared projection error crosses its explicit threshold. -/
theorem diagonalShortfallLimit_lt_iff_finiteEnergy {ε : ℝ} (hε : 0 < ε) :
    diagonalShortfallLimit < ε ↔
      ∃ n : ℕ, energy n < ε / (((Real.log 2)^2 + (Real.log 3)^2) + ε) := by
  let k : ℝ := (Real.log 2)^2 + (Real.log 3)^2
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hp := one_sub_limitEnergy_pos
  have heq : diagonalShortfallLimit = k * limitEnergy / (1 - limitEnergy) := by
    rw [diagonalShortfallLimit, normalizedScreenedTwo_norm_sq]
    dsimp [k]
    field_simp [hp.ne'] <;> ring
  have hlt : diagonalShortfallLimit < ε ↔ limitEnergy < ε / (k + ε) := by
    rw [heq, div_lt_iff₀ hp, lt_div_iff₀ (add_pos hk hε)]
    constructor <;> intro h <;> nlinarith only [h]
  constructor
  · intro h
    exact (energy_tendsto.eventually_lt_const (hlt.mp h)).exists
  · rintro ⟨n, hn⟩
    apply hlt.mpr
    have he : limitEnergy ≤ energy n := by
      rw [energy_eq_limit_add]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact he.trans_lt hn

/-- The complete conductor-241 covariance trial bounds the limiting shortfall from above. -/
theorem diagonalShortfallLimit_covariance241_bounds :
    0 ≤ diagonalShortfallLimit ∧ diagonalShortfallLimit ≤
      ((Real.log 2)^2 + (Real.log 3)^2) *
        ((2093945167971946997 : ℝ) / 236526271832028053003) := by
  have hh := RiemannResearch.RH.GroupedResidueMass.Conductor241.screenedTwo_squared_distance_le_covariance
  rw [norm_sub_sq_real, ← real_inner_comm hilbertOne normalizedScreenedTwo,
    normalizedScreenedTwo_mean, hilbertOne_norm_sq] at hh
  unfold diagonalShortfallLimit
  constructor
  · apply mul_nonneg (by positivity)
    nlinarith only [one_le_norm_normalizedScreenedTwo, sq_nonneg (‖normalizedScreenedTwo‖ - 1)]
  · exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)

/-- Along each cofinal tower the excess above the base-capacity obstruction vanishes. -/
theorem diagonalShortfallUpper_sub_limit_tower (s : ℕ → Finset Index)
    (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => diagonalShortfallUpper (s n) - diagonalShortfallLimit) atTop (𝓝 0) := by
  have ht : Tendsto (diagonalShortfallUpper ∘ s) atTop (𝓝 diagonalShortfallLimit) :=
    diagonalShortfallUpper_tendsto.comp hs
  simpa only [Function.comp_apply, sub_self] using
    ht.sub (tendsto_const_nhds (x := diagonalShortfallLimit))

#print axioms diagonalShortfallLimit_capacity_split
#print axioms diagonalShortfallLimit_ge_zeroProduct
#print axioms diagonalShortfallLimit_lt_iff_finiteEnergy
#print axioms diagonalShortfallLimit_covariance241_bounds
#print axioms diagonalShortfallUpper_sub_limit_tower

end RiemannResearch.CategoryTheory.ParetoCharacterScreenedEnergy
