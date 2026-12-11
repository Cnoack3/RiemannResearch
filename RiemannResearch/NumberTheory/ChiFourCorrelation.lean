import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Exact signed correlations for the primitive character modulo four

The real-valued character below is the canonical integer character
`ZMod.χ₄`, embedded in ℝ.  Its shift-product identity yields an exact
correlation formula for arbitrary finite weights.  In the von Mangoldt
specialization the even-index contribution is retained explicitly.

No Hardy–Littlewood asymptotic, zero-free statement, or GRH assumption is used.
-/

open scoped BigOperators ArithmeticFunction

namespace RiemannResearch.NumberTheory.ChiFourCorrelation

theorem integer_square (n : ℕ) :
    ZMod.χ₄ (n : ZMod 4) ^ 2 = if n % 2 = 0 then 0 else 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem integer_product_shift (n h : ℕ) :
    ZMod.χ₄ (n : ZMod 4) * ZMod.χ₄ ((n + h : ℕ) : ZMod 4) =
      ZMod.χ₄ ((h + 1 : ℕ) : ZMod 4) *
        ZMod.χ₄ (n : ZMod 4) ^ 2 := by
  simp only [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num <;> omega

noncomputable def value (n : ℕ) : ℝ := (ZMod.χ₄ (n : ZMod 4) : ℝ)

theorem value_eq (n : ℕ) :
    value n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold value
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem value_square (n : ℕ) :
    value n ^ 2 = if n % 2 = 0 then 0 else 1 := by
  rw [value_eq]
  split_ifs <;> norm_num

theorem value_product_shift (n h : ℕ) :
    value n * value (n + h) = value (h + 1) * value n ^ 2 := by
  unfold value
  exact_mod_cast integer_product_shift n h

theorem weighted_correlation (s : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) :
    (∑ n ∈ s, w n * (value n * value (n + h))) =
      value (h + 1) * ∑ n ∈ s.filter (fun n => n % 2 ≠ 0), w n := by
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [value_product_shift, value_square]
  by_cases he : n % 2 = 0 <;> simp [he]
  ring

theorem weighted_correlation_odd (s : Finset ℕ) (w : ℕ → ℝ)
    {h : ℕ} (hh : h % 2 = 1) :
    (∑ n ∈ s, w n * (value n * value (n + h))) = 0 := by
  rw [weighted_correlation, value_eq]
  have he : (h + 1) % 2 = 0 := by omega
  simp [he]

noncomputable def correlation (s : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ n ∈ s, Λ n * Λ (n+h)

noncomputable def evenCorrection (s : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => n % 2 = 0), Λ n * Λ (n+h)

noncomputable def twistedCorrelation (s : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ n ∈ s, (Λ n * value n) * (Λ (n+h) * value (n+h))

theorem twistedCorrelation_exact (s : Finset ℕ) (h : ℕ) :
    twistedCorrelation s h =
      value (h+1) * (correlation s h - evenCorrection s h) := by
  have hp := Finset.sum_filter_add_sum_filter_not s (fun n => n % 2 = 0)
      (fun n => Λ n * Λ (n+h))
  have hw := weighted_correlation s (fun n => Λ n * Λ (n+h)) h
  have he : (∑ n ∈ s.filter (fun n => n % 2 ≠ 0), Λ n * Λ (n+h)) =
      correlation s h - evenCorrection s h := by
    unfold correlation evenCorrection
    linarith
  rw [he] at hw
  rw [← hw]
  unfold twistedCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  ring


end RiemannResearch.NumberTheory.ChiFourCorrelation
