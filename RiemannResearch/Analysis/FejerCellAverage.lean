import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the chord error over consecutive rational cells

For a lower bound at both nodes, the average cost of the interpolation
parabola on a full cell is two thirds of its maximum. The reciprocal
primitive also retains the variation of the inverse-square gap bound.
-/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace RiemannResearch.Analysis.FejerBandwidthAverage

private theorem cell_integral {x y U K J : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, U - K / t ^ 2 - (t - x) * (y - t) * J / 3 ≤ f t) :
    (y - x) * (U - J * (y - x) ^ 2 / 18) + K / y - K / x ≤ ∫ t in x..y, f t := by
  let F := fun t : ℝ => U * t + K / t +
    J / 3 * (t ^ 3 / 3 - (x + y) * t ^ 2 / 2 + x * y * t)
  let g := fun t : ℝ => U - K / t ^ 2 - (t - x) * (y - t) * J / 3
  have hn : ∀ t ∈ [[x, y]], t ≠ (0 : ℝ) := by
    rw [uIcc_of_le hxy]
    exact fun _ ht => (hx.trans_le ht.1).ne'
  have hg : ContinuousOn g [[x, y]] := by
    unfold g
    have hdiv : ContinuousOn (fun t : ℝ => K / t ^ 2) [[x, y]] :=
      continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))
    exact (continuousOn_const.sub hdiv).sub (by fun_prop)
  have hd : ∀ t ∈ [[x, y]], HasDerivAt F (g t) t := by
    intro t ht
    have d := hasDerivAt_id' t
    have p := ((d.pow 3).div_const 3).sub (((d.pow 2).const_mul (x + y)).div_const 2)
    have e := ((d.const_mul U).add ((hasDerivAt_const t K).div d (hn t ht))).add
      ((p.add (d.const_mul (x * y))).const_mul (J / 3))
    convert! e using 1
    simp [g]
    ring
  calc
    _ = F y - F x := by dsimp [F]; ring
    _ = ∫ t in x..y, g t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg.intervalIntegrable).symm
    _ ≤ _ := intervalIntegral.integral_mono_on hxy hg.intervalIntegrable
      (hf.intervalIntegrable ..) h

/-- Sum exact cell integrals. The grid can have any positive number of full cells. -/
theorem integrated_grid_chord {U K J q : ℝ} {f : ℝ → ℝ} (hq : 0 < q)
    (hf : Continuous f) {m n : ℤ} (hmn : m ≤ n) (hp : 0 < (m : ℝ) / q)
    (h : ∀ i : ℤ, m ≤ i → i < n → ∀ t ∈ Icc ((i : ℝ) / q) (((i : ℝ) + 1) / q),
      U - K / t ^ 2 - (t - (i : ℝ) / q) * (((i : ℝ) + 1) / q - t) * J / 3 ≤ f t) :
    let a := (m : ℝ) / q
    let b := (n : ℝ) / q
    (b - a) * (U - J / (18 * q ^ 2)) + K / b - K / a ≤ ∫ t in a..b, f t := by
  dsimp only
  induction n, hmn using Int.leInduction with
  | base => simp
  | succ i hi ih =>
    have h₁ := ih (fun j hj hj' => h j hj (by omega))
    have hx : 0 < (i : ℝ) / q :=
      hp.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hi) hq.le)
    have h₂ := cell_integral hf hx (div_le_div_of_nonneg_right
      (show (i : ℝ) ≤ (i : ℝ) + 1 by linarith) hq.le) (h i hi (by omega))
    rw [show ((i : ℝ) + 1) / q - (i : ℝ) / q = 1 / q by ring,
      show J * (1 / q) ^ 2 / 18 = J / (18 * q ^ 2) by ring] at h₂
    rw [Int.cast_add, Int.cast_one, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable ((m : ℝ) / q) ((i : ℝ) / q)) (hf.intervalIntegrable ..)]
    refine le_trans ?_ (add_le_add h₁ h₂)
    apply le_of_eq
    ring

end RiemannResearch.Analysis.FejerBandwidthAverage
