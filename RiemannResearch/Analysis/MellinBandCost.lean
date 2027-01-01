import RiemannResearch.Analysis.MellinMeanSquare
import RiemannResearch.Analysis.CompositeMellinWidths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of the sieve replacement error to the normalized frequency band

For Notes 458 and 493 we use the full unweighted band, with no arithmetic
assumption in the passage from small mean square to small band norm.
-/

noncomputable section
open Filter MeasureTheory Finset Real
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def bandCost (X : ℕ) (T : ℝ) (c : ℕ → ℝ) : ℝ :=
  (log X ^ 2 / X) * √(∫ t, ‖∑ n ∈ Ioc X (2 * X),
    (c n : ℂ) * phase (log (n / (X : ℝ))) t‖ ^ 2 ∂band T)

theorem cost_sq {X : ℕ} {T : ℝ} (hx : 0 < X) (hl : 1 ≤ log X)
    (ht : 0 ≤ T) (hu : T ≤ X) (c : ℕ → ℝ) :
    bandCost X T c ^ 2 ≤
      (18 / (2 * π)) * log X ^ 5 * ((∑ n ∈ Ioc X (2 * X), c n ^ 2) / X) := by
  have hm := mellin_mean_square hx ht (fun n => (c n : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have h : 2 * T + 8 * X * (1 + log X) ≤ 18 * X * log X := by
    nlinarith [mul_le_mul_of_nonneg_left hl hx'.le]
  unfold bandCost
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  calc
    _ ≤ (log X ^ 2 / X)^2 * (1 / (2 * π) * (18 * X * log X *
        ∑ n ∈ Ioc X (2 * X), c n ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp

theorem cost_rapid {T : ℕ → ℝ} {c : ℕ → ℕ → ℝ}
    (ht : ∀ᶠ X in atTop, 0 ≤ T X ∧ T X ≤ (X : ℝ))
    (hc : Rapid fun X => (∑ n ∈ Ioc X (2 * X), c X n ^ 2) / X) :
    Rapid fun X => bandCost X (T X) (c X) := by
  intro a
  have h := (hc (a+a+5)).const_mul (18 / (2 * π))
  rw [mul_zero] at h
  have h' := h.sqrt
  rw [sqrt_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun X => by unfold bandCost; positivity) ?_ h'
  filter_upwards [ht, eventually_gt_atTop 0, log_atTop_nat.eventually
    (eventually_ge_atTop 1)] with X hT hx hl
  change 1 ≤ log X at hl
  have hL : 0 ≤ log X := by linarith
  rw [Real.le_sqrt (by unfold bandCost; positivity) (by positivity), mul_pow]
  refine (mul_le_mul_of_nonneg_left (cost_sq hx hl hT.1 hT.2 (c X)) (sq_nonneg _)).trans_eq ?_
  rw [abs_of_nonneg hL, pow_add, pow_add]
  ring

end RiemannResearch.Analysis.CompositeMellinTransfer
