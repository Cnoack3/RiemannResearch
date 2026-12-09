import RiemannResearch.RH.ParetoPrimeSourceDivergence
import RiemannResearch.Analysis.DiscretePrefixHardy
import Mathlib.Tactic

/-! Bounds for the actual normalized residue columns in counting coordinates.
A physical site `m > 0` has counting-space index `m - 1`. The two squared
coordinate estimates and the full column bound come from ParetoPrimeSourceDivergence.
The maximum kernel estimate combines them to control synthesis. -/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.RawResidueBounds
open CoefficientStabilization

theorem column_coordinate_formula (d : ℕ) (hd : 0 < d) (k : ℕ) :
    normalizedResidueHilbert d hd k = Real.sqrt (paretoWeight k) *
      ((↑((k + 1) % d) : ℝ) / (d : ℝ)) := by
  have h := congrFun (normalizedResidueHilbert_sequence d hd) (k + 1)
  have hw := (Real.sqrt_pos.mpr (paretoWeight_pos k)).ne'
  change normalizedResidueHilbert d hd k / Real.sqrt (paretoWeight k) =
    (↑((k + 1) % d) : ℝ) / (d : ℝ) at h
  rw [div_eq_iff hw] at h
  simpa only [mul_comm] using h

theorem column_coordinate_le_max (d : ℕ) (hd : 0 < d) (k : ℕ) :
    |normalizedResidueHilbert d hd k| ≤ 1 / max ((k : ℝ) + 1) (d : ℝ) := by
  have hsite : 0 < (k : ℝ) + 1 := by positivity
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases le_total ((k : ℝ) + 1) (d : ℝ) with h | h
  · rw [max_eq_right h]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    simpa only [sq_abs, div_pow, one_pow] using normalizedResidue_coordinate_sq_le_inv_sq d hd k
  · rw [max_eq_left h]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, div_pow, one_pow]
    apply (normalizedResidue_coordinate_sq_le_weight d hd k).trans
    unfold paretoWeight
    apply one_div_le_one_div_of_le (sq_pos_of_pos hsite)
    nlinarith

theorem column_norm_sq_bound (d : ℕ) (hd : 0 < d) :
    ‖normalizedResidueHilbert d hd‖ ^ 2 ≤ 2 / (d : ℝ) :=
  normalizedResidue_norm_sq_le d hd

/-- These concrete unit-coordinate inputs alone rule out an ℓ² lower bound. -/
theorem exists_column_below {b : ℝ} (hb : 0 < b) :
    ∃ i : ℕ, ‖residueAtom i‖ ^ 2 < b := by
  obtain ⟨i, hi⟩ := exists_nat_gt (2 / b)
  refine ⟨i, (column_norm_sq_bound (i + 2) (by omega)).trans_lt ?_⟩
  have hi' : 2 / b < ((i + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hc := (div_lt_iff₀ hb).mp hi'
  rw [div_lt_iff₀ (by positivity : 0 < ((i + 2 : ℕ) : ℝ))]
  linarith only [hc]

end RiemannResearch.RH.Pareto.RawResidueBounds
