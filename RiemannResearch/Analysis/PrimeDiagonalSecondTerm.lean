import RiemannResearch.Analysis.MontgomeryPrimeDiagonalPrefix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second term in the one-site prime diagonal

Source: Quantitative logarithmic prime pairs, RH edition, (25) and (32).
The finite transfer accepts any two prefix error budgets. The unconditional
implementation uses the repository's strong PNT, with a saving of any
fixed log power. The sharper square-root rate requires the RH prefix bound.
-/
noncomputable section
open Filter
open scoped BigOperators Topology ArithmeticFunction
namespace RiemannResearch.Analysis.LogarithmicPrimePairs
open MontgomeryHorizontalBessel

def squarePrefixError (x : ℝ) :=
  (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n ^ 2) - (x * Real.log x - x + 1)

def scaledDiagonal (A B X : ℝ) :=
  (∑ n ∈ Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊, Λ n ^ 2) / (X * Real.log X)

def secondTerm (A B : ℝ) := B * Real.log B - A * Real.log A - (B - A)

theorem diagonal_exact {A B X : ℝ} (ha : 0 < A) (hab : A ≤ B) (hx : 1 < X) :
    Real.log X * (scaledDiagonal A B X - (B - A)) - secondTerm A B =
      (squarePrefixError (B * X) - squarePrefixError (A * X)) / X := by
  have hb := ha.trans_le hab
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hu : ⌊A * X⌋₊ ≤ ⌊B * X⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab hx0.le)
  have hset : Finset.Icc 0 ⌊B * X⌋₊ =
      Finset.Icc 0 ⌊A * X⌋₊ ∪ Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 0 ⌊A * X⌋₊) (Finset.Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      not_lt_of_ge (Finset.mem_Icc.mp h1).2 (Finset.mem_Ioc.mp h2).1
  rw [scaledDiagonal, secondTerm, squarePrefixError, squarePrefixError, hset,
    Finset.sum_union hd, Real.log_mul ha.ne' hx0.ne', Real.log_mul hb.ne' hx0.ne']
  field_simp
  ring

theorem diagonal_budget {A B X a b : ℝ} (ha : 0 < A) (hab : A ≤ B) (hx : 1 < X)
    (hea : |squarePrefixError (A * X)| ≤ a) (heb : |squarePrefixError (B * X)| ≤ b) :
    |Real.log X * (scaledDiagonal A B X - (B - A)) - secondTerm A B| ≤ (b + a) / X := by
  have hp := zero_lt_one.trans hx
  rw [diagonal_exact ha hab hx, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add heb hea)) hp.le

theorem diagonal_log_powers (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B X : ℝ, 0 < A → A ≤ B → 1 < X → 2 ≤ A * X →
    |Real.log X * (scaledDiagonal A B X - (B - A)) - secondTerm A B| ≤
      C * (B / Real.log (B * X) ^ j + A / Real.log (A * X) ^ j) := by
  obtain ⟨C, hc, h⟩ := mangoldtSquare_error_logPow j
  refine ⟨C, hc, ?_⟩
  intro A B X ha hab hx hax
  have hp := zero_lt_one.trans hx
  have hbx := hax.trans (mul_le_mul_of_nonneg_right hab hp.le)
  refine (diagonal_budget ha hab hx (h _ hax) (h _ hbx)).trans ?_
  apply le_of_eq
  rw [div_eq_iff hp.ne']
  ring

theorem diagonal_second_limit {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) :
    Tendsto (fun X : ℝ => Real.log X * (scaledDiagonal A B X - (B - A))) atTop
      (𝓝 (secondTerm A B)) := by
  have hb := ha.trans_le hab
  obtain ⟨C, _, h⟩ := diagonal_log_powers 1
  have hA : Tendsto (fun X : ℝ => A * X) atTop atTop := tendsto_id.const_mul_atTop ha
  have hB : Tendsto (fun X : ℝ => B * X) atTop atTop := tendsto_id.const_mul_atTop hb
  have hu := (((tendsto_const_nhds (x := B)).div_atTop
    (Real.tendsto_log_atTop.comp hB)).add ((tendsto_const_nhds (x := A)).div_atTop
      (Real.tendsto_log_atTop.comp hA))).const_mul C
  simp only [Function.comp_def, add_zero, mul_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hu
  filter_upwards [eventually_gt_atTop (1 : ℝ), hA.eventually_ge_atTop 2] with X hx hax
  simpa only [Real.norm_eq_abs, pow_one] using h A B X ha hab hx hax

/-- info: 'RiemannResearch.Analysis.LogarithmicPrimePairs.diagonal_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_budget

/-- info: 'RiemannResearch.Analysis.LogarithmicPrimePairs.diagonal_log_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_log_powers

/-- info: 'RiemannResearch.Analysis.LogarithmicPrimePairs.diagonal_second_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_second_limit

end RiemannResearch.Analysis.LogarithmicPrimePairs
