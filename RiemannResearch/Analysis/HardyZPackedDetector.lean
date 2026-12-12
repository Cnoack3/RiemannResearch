import RiemannResearch.Analysis.HardyZPackedScore
import RiemannResearch.Analysis.HardyZDetectorFloor
import RiemannResearch.Analysis.HardyZRegularMesh
import RiemannResearch.Analysis.CriticalProportionClosedWindow

/-!
# Partial arithmetic recovery for the Hardy detector

These statements go beyond the unrotated Montgomery–Taylor floor. The
order of limits in the grid statement is height first, resolution second.
The endpoint one remains open.
-/
noncomputable section
open Filter Zeta23 Zeta23.RvM
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

theorem packed_gain : ThmD.HD 1 + 0.000001327518 < packedFraction := by
  have h := montgomeryTaylor_fraction_gt_67250070367941
  unfold packedFraction overlapRate
  rw [lt_div_iff₀ (by norm_num)]
  linarith

theorem packed_decimal : 0.67250203119 < packedFraction := by
  linarith [packed_gain, montgomeryTaylor_fraction_gt_67250070367941]

/-- The height is chosen before the resolution. -/
theorem packed_regular_floor {κ : ℝ} (hκ : κ < packedFraction) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      κ * (Ncount 0 T : ℝ) ≤ regularHits T n :=
  regular_floor_of_cumulative packed_cumulative hκ

/-- The raw slope detector needs no auxiliary weights for this fraction. -/
theorem packed_slope_floor {κ : ℝ} (hκ : κ < packedFraction) :
    ∀ᶠ T : ℝ in atTop, ∃ B : ℝ, 0 < B ∧
      B ^ 2 * (κ * (Ncount 0 T : ℝ)) ≤ raw.slopeMass B T := by
  obtain ⟨U,hU⟩ := packed_cumulative (packedFraction - κ) (by linarith)
  filter_upwards [eventually_ge_atTop U] with T hT
  obtain ⟨B,hb,hm⟩ := raw_cap T
  refine ⟨B,hb,?_⟩
  rw [hm T le_rfl, simpleCount_N0simple]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [sub_sub_cancel] using hU T hT

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_gain

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_decimal

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_regular_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_regular_floor

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_slope_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_slope_floor

end RiemannResearch.Analysis.CriticalSignDetector
