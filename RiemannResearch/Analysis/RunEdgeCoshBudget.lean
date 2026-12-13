import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic displacement cost for the reflected origin

The reflected amplitude is even. Keep the exact cosh excess, the logarithm
of the last included prime and the unit path duration. The estimate holds
at every positive rank, with no asymptotic or arithmetic premise.
See MARKED_AIRY_PREFACTOR_BOUNDS.md for the density optimization.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimePhasePassage

/-- A uniform bound on individual rewards costs only the length of the clock
interval, even if the optimizing cut changes. -/
theorem Cells.unit_passage_le_of_cell_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X Y : Fin n → ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : Fin n, ∀ r < 3 * m, |X i r - Y i r| ≤ D) :
    |passage (Cells.row m X) 0 1 - passage (Cells.row m Y) 0 1| ≤ Real.sqrt m * D := by
  have hs : 0 < Real.sqrt (m : ℝ) := by positivity
  suffices hinc : ∀ (i : Fin n) (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ 1 →
      |(Cells.row m X i v - Cells.row m X i u) -
        (Cells.row m Y i v - Cells.row m Y i u)| ≤ Real.sqrt m * D * (v-u) by
    simpa using passage_stability_of_increment_bound hn _ _
      (Cells.continuous_row m X) (Cells.continuous_row m Y) zero_le_one hinc
  intro i u v _ huv _
  have huv' : (m : ℝ) * (u+1) ≤ m * (v+1) := by gcongr
  have hmass : (∑ r ∈ Finset.range (3*m), (Cells.overlap m r v - Cells.overlap m r u)) ≤
      (m : ℝ) * (v-u) := by
    apply (SharedArray.sum_clipped_increment_le (3*m) huv').trans
    exact le_of_eq (by ring)
  rw [Cells.row_increment_difference, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (3*m), D * (Cells.overlap m r v - Cells.overlap m r u) := by
      apply Finset.sum_le_sum
      intro r hr
      have ho : 0 ≤ Cells.overlap m r v - Cells.overlap m r u := by
        apply sub_nonneg.mpr
        unfold Cells.overlap
        gcongr
      rw [abs_mul, abs_of_nonneg ho]
      exact mul_le_mul_of_nonneg_right (h i r (Finset.mem_range.mp hr)) ho
    _ ≤ D * ((m : ℝ) * (v-u)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmass hD
    _ = _ := by
      linear_combination (D*(v-u)) * (Real.sq_sqrt (Nat.cast_nonneg m)).symm

namespace SharedArray
open ActualInfinitePrimeTorus PrimeOrbitCosine

/-- The paired amplitudes cancel the full linear term. -/
theorem cosh_excess_identity (x : ℝ) :
    Real.cosh x - 1 = (Real.exp x - 1)^2 / (2 * Real.exp x) := by
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem cosh_excess_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x - 1 ≤ x^2 * Real.exp x / 2 := by
  have h : Real.exp x - 1 ≤ x * Real.exp x := by
    have h₀ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₀
    linarith only [h₀]
  rw [cosh_excess_identity]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.exp x)).mpr
  calc
    _ ≤ (x * Real.exp x)^2 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp hx)) h _
    _ = _ := by ring

/-- The cost for the actual cubic mesh. The last included prime is used
even for small n. -/
def coshFieldBudget (n : ℕ) (δ : ℝ) : ℝ :=
  (n : ℝ)^(1/6 : ℝ) * (Real.sqrt (n^3 : ℕ) *
    (Real.sqrt 2 * (Real.cosh (δ * lastLog n) - 1)))

theorem coshFieldBudget_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ coshFieldBudget n δ := by
  have h := sub_nonneg.mpr (Real.one_le_cosh (δ * lastLog n))
  unfold coshFieldBudget
  positivity

theorem coshFieldBudget_quadratic (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    coshFieldBudget n δ ≤ (n : ℝ)^(1/6 : ℝ) * (Real.sqrt (n^3 : ℕ) *
      (Real.sqrt 2 * ((δ * lastLog n)^2 * Real.exp (δ * lastLog n) / 2))) := by
  unfold coshFieldBudget
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cosh_excess_quadratic (mul_nonneg hδ (lastLog_pos n).le))
      (by positivity)) (by positivity)) (by positivity)

/-- The signed difference in a cell has exactly the even amplitude excess. -/
theorem reflected_step_sub_orbit (m j r : ℕ) (d γ : ℝ) :
    step .pareto m j r d γ - step .orbit m j r d γ =
      (Real.cosh (d * logCell m j r) - 1) * primeStep m j r γ := by
  rw [sub_mul]
  rfl

theorem markedOriginScore_close_cosh {T δ : ℝ} (hn : 0 < rows T)
    (z : ℂ) (hz : |z.re - 1/2| ≤ δ) :
    |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤
      coshFieldBudget (rows T) δ := by
  let n := rows T
  let d := z.re - 1/2
  let X := fun (v : View) (i : Fin n) (r : ℕ) =>
    step v (n^3) (RowOrder.decreasing.index i) r d z.im
  let D := Real.sqrt 2 * (Real.cosh (δ * lastLog n) - 1)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh _))
  have hstep : ∀ i : Fin n, ∀ r < 3*n^3, |X .pareto i r - X .orbit i r| ≤ D := by
    intro i r hr
    let j := RowOrder.decreasing.index i
    have hlog : 0 ≤ logCell (n^3) j r := Real.log_nonneg
      (by exact_mod_cast (orderedPrime (j.val*(3*n^3)+r)).property.one_le)
    have ht : |d * logCell (n^3) j r| ≤ δ * lastLog n := by
      rw [abs_mul, abs_of_nonneg hlog]
      exact mul_le_mul hz (row_le_lastLog j hr) hlog ((abs_nonneg _).trans hz)
    have hc : Real.cosh (d * logCell (n^3) j r) ≤ Real.cosh (δ * lastLog n) :=
      Real.cosh_le_cosh.mpr (ht.trans (le_abs_self _))
    have hp : |primeStep (n^3) j r z.im| ≤ Real.sqrt 2 := by
      unfold primeStep
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
    dsimp only [X, D]
    rw [reflected_step_sub_orbit, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)),
      mul_comm (Real.sqrt 2)]
    exact mul_le_mul (sub_le_sub_right hc 1) hp (abs_nonneg _)
      (sub_nonneg.mpr (Real.one_le_cosh _))
  have h := Cells.unit_passage_le_of_cell_bound hn (pow_pos hn 3) (X .pareto) (X .orbit) hD hstep
  rw [markedOriginScore, originScore, ← field_orbit .decreasing (rows T) (mesh T) d]
  unfold field
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simp only [left, right, mul_zero, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms coshFieldBudget_quadratic
#print axioms markedOriginScore_close_cosh

end SharedArray
end RiemannResearch.Analysis.PrimePhasePassage
