import RiemannResearch.Analysis.FejerFrequencyGrid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear interpolation for a finite Fejér grid

Source: the two-node argument in §8 of RH_MELLIN_FEJER_GRID.md.
Convexity after a quadratic correction replaces differentiating a double sum.
-/

noncomputable section
namespace RiemannResearch.Analysis.FejerFrequencyGrid

private theorem cos_chord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : ℝ) :
    a * Real.cos x + b * Real.cos y ≤ Real.cos (a * x + b * y) + a * b * (x - y) ^ 2 / 2 := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => -Real.cos t + t * t / 2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_univ)
      (f' := fun t => Real.sin t + t) (f'' := fun t => Real.cos t + 1)
    · fun_prop
    · intro t _
      have hd := (Real.hasDerivAt_cos t).neg.add (((hasDerivAt_id' t).mul
        (hasDerivAt_id' t)).div_const 2)
      simp only [neg_neg, mul_one, one_mul, show (t + t) / 2 = t by ring] at hd
      exact hd.hasDerivWithinAt
    · intro t _
      exact ((Real.hasDerivAt_sin t).add (hasDerivAt_id' t)).hasDerivWithinAt
    · intro t _
      linarith [Real.neg_one_le_cos t]
  have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  have hsq : a * (x * x / 2) + b * (y * y / 2) =
      (a * x + b * y) * (a * x + b * y) / 2 + a * b * (x - y) ^ 2 / 2 := by
    rw [show b = 1 - a by linarith only [hab]]
    ring
  linarith only [h, hsq]

private theorem index_moments (M : ℕ) :
    (∑ j : Fin M, ((j : ℕ) : ℝ)) = (M : ℝ) * (M - 1 : ℝ) / 2 ∧
    (∑ j : Fin M, ((j : ℕ) : ℝ) ^ 2) = (M : ℝ) * (M - 1 : ℝ) * (2 * M - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih =>
    constructor
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih.1, Nat.cast_succ]
      ring
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih.2, Nat.cast_succ]
      ring

/-- Exact second moment before dividing by the square of the mesh size. -/
theorem grid_index_second_moment (M : ℕ) :
    (∑ j : Fin M, ∑ k : Fin M, (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) ^ 2) =
      (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 := by
  obtain ⟨h₁, h₂⟩ := index_moments M
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂]
  ring

/-- An upper chord inequality, valid across all resonances. -/
theorem gridKernel_chord {M : ℕ} (hM : 0 < M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : ℝ) :
    a * gridKernel M x + b * gridKernel M y ≤ gridKernel M (a * x + b * y) +
      a * b * (x - y) ^ 2 * ((M : ℝ) ^ 2 - 1) / 3 := by
  let d (j k : Fin M) := ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)
  let c (z : ℝ) (j k : Fin M) := Real.cos (d j k * (2 * z))
  let u := a * b * (x - y) ^ 2
  have hp (j k : Fin M) :
      a * c x j k + b * c y j k ≤ c (a * x + b * y) j k + (2 * u) * (d j k) ^ 2 := by
    have h := cos_chord ha hb hab (d j k * (2 * x)) (d j k * (2 * y))
    rw [show a * (d j k * (2 * x)) + b * (d j k * (2 * y)) = d j k * (2 * (a * x + b * y)) by ring] at h
    exact h.trans_eq (by dsimp [c, u]; ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => hp j k))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have h2 : (∑ j, ∑ k, (d j k) ^ 2) = (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 :=
    grid_index_second_moment M
  rw [h2] at hs
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [gridKernel_eq_cosAverage, ← mul_div_assoc, ← add_div]
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  exact hs.trans_eq (by dsimp [c, d, u]; ring)

end RiemannResearch.Analysis.FejerFrequencyGrid
