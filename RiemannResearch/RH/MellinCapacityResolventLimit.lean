import RiemannResearch.RH.MellinCapacityResolvent
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
# The actual Mellin capacity limit retains the arithmetic residual

Source: the exact distinguished-vector defect in `MellinCapacityResolvent`
and Mathlib's dominated convergence theorem for series (Tannery's theorem).

For fixed strictly positive occupations and positive regularizers tending
to zero, the complete regularization cost tends to zero. Consequently the
actual resolvent capacity tends to `1 - limitEnergy`, not to one without
an additional arithmetic vanishing estimate. No uniform lower bound on
the occupations or global summability of the occupations is assumed.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinOccupations
open CoefficientStabilization

/-- Strictly positive fixed occupations make only the regularization cost vanish. -/
theorem capacityTarget_regularization_tendsto_zero
    (θ : ℕ → ℝ) (hθpos : ∀ j, 0 < θ j)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, (ε n / (θ j + ε n)) * (modeAlpha j) ^ 2)
      atTop (𝓝 0) := by
  have hterm (j : ℕ) :
      Tendsto (fun n => (ε n / (θ j + ε n)) * (modeAlpha j) ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    have hden : Tendsto (fun n => θ j + ε n) atTop (𝓝 (θ j)) := by
      have hc : Tendsto (fun _ : ℕ => θ j) atTop (𝓝 (θ j)) := tendsto_const_nhds
      simpa only [add_zero] using hc.add hεzero
    have hquot : Tendsto (fun n => ε n / (θ j + ε n)) atTop (𝓝 (0 : ℝ)) := by
      have hq : Tendsto (ε / (fun n => θ j + ε n)) atTop (𝓝 ((0 : ℝ) / θ j)) :=
        hεzero.div hden (ne_of_gt (hθpos j))
      have hfun : (ε / (fun n => θ j + ε n)) =
          (fun n => ε n / (θ j + ε n)) := by
        funext n
        rfl
      rw [hfun, zero_div] at hq
      exact hq
    simpa only [zero_mul] using hquot.mul_const ((modeAlpha j) ^ 2)
  have hbound (n j : ℕ) :
      ‖(ε n / (θ j + ε n)) * (modeAlpha j) ^ 2‖ ≤ (modeAlpha j) ^ 2 := by
    have hd : 0 < θ j + ε n := add_pos (hθpos j) (hε n)
    have hq0 : 0 ≤ ε n / (θ j + ε n) := div_nonneg (hε n).le hd.le
    have hq1 : ε n / (θ j + ε n) ≤ 1 :=
      (div_le_one hd).2 (le_add_of_nonneg_left (hθpos j).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq0 (sq_nonneg _))]
    calc
      _ ≤ 1 * (modeAlpha j) ^ 2 := mul_le_mul_of_nonneg_right hq1 (sq_nonneg _)
      _ = (modeAlpha j) ^ 2 := one_mul _
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n j => (ε n / (θ j + ε n)) * (modeAlpha j) ^ 2)
    (g := fun _ : ℕ => (0 : ℝ)) (bound := fun j => (modeAlpha j) ^ 2)
    modeAlpha_sq_hasSum.summable hterm (Eventually.of_forall hbound)
  simpa only [tsum_zero] using ht

/-- The actual full-space resolvent converges to the arithmetic captured energy. -/
theorem capacityTarget_resolvent_tendsto_capturedEnergy
    (θ : ℕ → ℝ) (hθpos : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n =>
      (inner ℂ capacityTarget (((operator θ (fun j => (hθpos j).le) hθ1).comp
        (regularizedInverse θ (fun j => (hθpos j).le) (ε n) (hε n)))
          capacityTarget)).re)
      atTop (𝓝 (1 - limitEnergy)) := by
  have hreg := capacityTarget_regularization_tendsto_zero θ hθpos ε hε hεzero
  have heq : (fun n =>
      (inner ℂ capacityTarget (((operator θ (fun j => (hθpos j).le) hθ1).comp
        (regularizedInverse θ (fun j => (hθpos j).le) (ε n) (hε n)))
          capacityTarget)).re) =
      (fun n => (1 - limitEnergy) -
        ∑' j, (ε n / (θ j + ε n)) * (modeAlpha j) ^ 2) := by
    funext n
    have hd := capacityTarget_resolvent_defect θ (fun j => (hθpos j).le)
      hθ1 (ε n) (hε n)
    linarith
  rw [heq]
  have hc : Tendsto (fun _ : ℕ => (1 - limitEnergy)) atTop
      (𝓝 (1 - limitEnergy)) := tendsto_const_nhds
  simpa only [sub_zero] using hc.sub hreg

end RiemannResearch.RH.Pareto.MellinOccupations
