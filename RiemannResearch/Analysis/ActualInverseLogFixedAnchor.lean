import RiemannResearch.Analysis.ActualInverseLogPairDiscrepancy
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional rectangle counts with one fixed occurrence

As the reciprocal-logarithmic scale tends to zero, a fixed positive ordinate
approaches the fractional endpoint from the right. The pointwise rectangle law
has an atom in its first marginal. A moving threshold detects the full jump.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Hold label `j` fixed and give equal weight to its strictly later labels through T. -/
def inverseLogAnchorCDF (T : ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (((Finset.range (Ncount 0 T - (j + 1))).filter fun k =>
    inverseLogFract T j < x ∧ inverseLogFract T (k + (j + 1)) < y).card : ℝ) /
      ((Ncount 0 T - (j + 1) : ℕ) : ℝ)

/-- The strict lower-left rectangle probability of (0,U) for endpoints in [0,1]. -/
def inverseLogAnchorLimit (x y : ℝ) : ℝ := if 0 < x then y else 0

private theorem anchorCDF_factor (T : ℝ) (j : ℕ) (x y : ℝ) :
    inverseLogAnchorCDF T j x y =
      if inverseLogFract T j < x then inverseLogLagCDF T (j + 1) 1 y else 0 := by
  have hunit (i : ℕ) : inverseLogFract T i < 1 := Int.fract_lt_one _
  by_cases h : inverseLogFract T j < x <;>
    simp [inverseLogAnchorCDF, inverseLogLagCDF, inverseLogLagCount, h, hunit]

/-- For a fixed occurrence the fractional representative tends to zero through positive values. -/
theorem tendsto_inverseLogFract_fixed_label (j : ℕ) :
    Tendsto (fun T : ℝ => inverseLogFract T j) atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, 0 < inverseLogFract T j := by
  let g := ThreePrimeFirstGap.ordinate j
  obtain ⟨R, hR, he⟩ := ThreePrimeFirstGap.exists_cutoff_ordinate j
  have hg : 0 < g := by
    change 0 < ThreePrimeFirstGap.ordinate j
    rw [he]
    exact (cutoffOrdinate_bounds hR).1
  let h (T : ℝ) := (1 / (2 * Real.pi * Real.log T)) * g
  have ht : Tendsto h atTop (𝓝 0) := by
    apply (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun T : ℝ => (g / (2 * Real.pi)) / Real.log T) atTop (𝓝 0)).congr
    intro T
    rw [div_div]
    dsimp only [h]
    ring
  have hp : ∀ᶠ T : ℝ in atTop, 0 < h T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    dsimp only [h]
    positivity [Real.log_pos hT]
  have heq : h =ᶠ[atTop] (fun T => inverseLogFract T j) := by
    filter_upwards [prefixCount_atTop.eventually_gt_atTop j, hp,
      ht.eventually (Iio_mem_nhds zero_lt_one)] with T hn hlo hhi
    change h T = Int.fract ((1 / (2 * Real.pi * Real.log T)) * cutoffOrdinate T j)
    rw [← ThreePrimeFirstGap.ordinate_eq_cutoff hn]
    exact (Int.fract_eq_self.mpr ⟨hlo.le, hhi⟩).symm
  refine ⟨ht.congr' heq, ?_⟩
  filter_upwards [hp, heq] with T hpos hequal
  exact hequal ▸ hpos

/-- At each fixed pair of endpoints in the unit square the forward-anchor CDF
tends to the strict rectangle probability of (0,U). -/
theorem tendsto_inverseLogAnchorCDF (j : ℕ) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T : ℝ => inverseLogAnchorCDF T j x y) atTop (𝓝 (inverseLogAnchorLimit x y)) := by
  by_cases hx : 0 < x
  · rw [inverseLogAnchorLimit, if_pos hx]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_inverseLogFract_fixed_label j).1.eventually (Iio_mem_nhds hx),
      eventually_uniform_inverseLog_fixed_lag_pairs (j + 1) hε] with T hT hU
    rw [Real.dist_eq, anchorCDF_factor, if_pos hT]
    simpa only [min_eq_right hy.2] using hU 1 (by simp) y hy
  · rw [inverseLogAnchorLimit, if_neg hx]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)).congr
    intro T
    have he : ¬ inverseLogFract T j < x :=
      not_lt_of_ge ((le_of_not_gt hx).trans (Int.fract_nonneg _))
    rw [anchorCDF_factor, if_neg he]

private theorem anchorCDF_bounds (T : ℝ) (j : ℕ) (x y : ℝ) :
    0 ≤ inverseLogAnchorCDF T j x y ∧ inverseLogAnchorCDF T j x y ≤ 1 := by
  let n := Ncount 0 T - (j + 1)
  let q := ((Finset.range n).filter fun k =>
    inverseLogFract T j < x ∧ inverseLogFract T (k + (j + 1)) < y).card
  have hq : q ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  change 0 ≤ (q : ℝ) / n ∧ (q : ℝ) / n ≤ 1
  refine ⟨by positivity, ?_⟩
  by_cases hn : 0 < n
  · exact (div_le_one (by exact_mod_cast hn : 0 < (n : ℝ))).mpr (by exact_mod_cast hq)
  · rw [show n = 0 by omega]
    simp

/-- The supremum discrepancy with the limiting law is exactly one at every
sufficiently large height, witnessed by putting the first threshold at the anchor itself. -/
theorem eventually_inverseLogAnchor_pair_discrepancy_one (j : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      fractionRectangleDiscrepancy (inverseLogAnchorCDF T j) inverseLogAnchorLimit = 1 := by
  filter_upwards [(tendsto_inverseLogFract_fixed_label j).2] with T hp
  let x : Icc (0 : ℝ) 1 := ⟨inverseLogFract T j, hp.le, (Int.fract_lt_one _).le⟩
  let y : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let f (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    |inverseLogAnchorCDF T j p.1 p.2 - inverseLogAnchorLimit p.1 p.2|
  let : Nonempty (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := ⟨(x, y)⟩
  have hub (p) : f p ≤ 1 := by
    have ha := anchorCDF_bounds T j p.1 p.2
    have hb : 0 ≤ inverseLogAnchorLimit p.1 p.2 ∧ inverseLogAnchorLimit p.1 p.2 ≤ 1 := by
      dsimp only [inverseLogAnchorLimit]
      split
      · exact p.2.property
      · norm_num
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have he : f (x, y) = 1 := by
    change |inverseLogAnchorCDF T j (inverseLogFract T j) 1 -
      inverseLogAnchorLimit (inverseLogFract T j) 1| = 1
    simp [anchorCDF_factor, inverseLogAnchorLimit, hp]
  have hb : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨p, rfl⟩; exact hub p⟩
  change (⨆ p, f p) = 1
  apply le_antisymm (ciSup_le hub)
  calc
    1 = f (x, y) := he.symm
    _ ≤ ⨆ p, f p := le_ciSup hb (x, y)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inverseLogAnchorCDF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inverseLogAnchorCDF

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_inverseLogAnchor_pair_discrepancy_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_inverseLogAnchor_pair_discrepancy_one

end RiemannResearch.Analysis.ActualZeroOrdinate
