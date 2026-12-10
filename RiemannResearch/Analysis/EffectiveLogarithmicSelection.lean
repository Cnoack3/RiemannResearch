import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Effective selection from a logarithmic prefix bound

Source: the spectral-projection research agenda, target (E1).
This gives a finite, explicit search interval. Executable certification of
individual masses requires a separate proved enclosure procedure.
The exact prefix-mass hypothesis is retained before taking an average.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.EffectiveLogarithmicSelection

/-- The elementary logarithmic estimate used to obtain a polynomial search cap. -/
theorem log_one_add_le_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ Real.sqrt x := by
  let f : ℝ → ℝ := fun y => y - Real.log (y ^ 2 + 1)
  have hd (y : ℝ) : HasDerivAt f (1 - (2 * y) / (y ^ 2 + 1)) y := by
    have hs : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).add_const 1
    have hden : y ^ 2 + 1 ≠ 0 := ne_of_gt (by positivity)
    exact (hasDerivAt_id y).sub (hs.log hden)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    have hden : 0 < y ^ 2 + 1 := by positivity
    have hratio : 2 * y / (y ^ 2 + 1) ≤ 1 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [sq_nonneg (y - 1)]
    linarith
  have hm := hmono (Real.sqrt_nonneg x)
  simp only [f, zero_pow (by decide : 2 ≠ 0), zero_add, Real.log_one, sub_zero,
    Real.sq_sqrt hx] at hm
  linarith

/-- The averaging step, with a finite search interval and the complete prefix
mass as the hypothesis. -/
theorem small_mode_in_Ico_of_prefix_le
    (mass : ℕ → ℝ) (hpos : ∀ j, 0 ≤ mass j)
    (L n : ℕ) (hn : 0 < n) (hLn : 2 * L ≤ n)
    (eps : ℝ) (heps : 0 < eps)
    (hprefix : (∑ j ∈ Finset.range n, mass j) ≤ eps * (n : ℝ) / 2) :
    ∃ j : ℕ, L ≤ j ∧ j < n ∧ mass j ≤ eps := by
  classical
  by_contra hnot
  have hall (j : ℕ) (hLj : L ≤ j) (hjn : j < n) : eps < mass j :=
    lt_of_not_ge (fun h => hnot ⟨j, hLj, hjn, h⟩)
  have hLlt : L < n := by omega
  have hstrict : (∑ _j ∈ Finset.Ico L n, eps) <
      ∑ j ∈ Finset.Ico L n, mass j := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact (hall j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).le
    · exact ⟨L, Finset.mem_Ico.mpr ⟨le_rfl, hLlt⟩, hall L le_rfl hLlt⟩
  have hlow : ((n - L : ℕ) : ℝ) * eps <
      ∑ j ∈ Finset.Ico L n, mass j := by
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using hstrict
  have hsub : (∑ j ∈ Finset.Ico L n, mass j) ≤ ∑ j ∈ Finset.range n, mass j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    · intro j _ _
      exact hpos j
  have hhalf : (n : ℝ) ≤ 2 * ((n - L : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - L) by omega)
  have hmul := mul_le_mul_of_nonneg_right hhalf heps.le
  nlinarith

/-- A logarithmic prefix bound yields the explicit interval in target (E1).
The scale k may be any nonnegative real number. -/
theorem small_mode_in_explicit_interval
    (mass : ℕ → ℝ) (hpos : ∀ j, 0 ≤ mass j)
    (k eps : ℝ) (hk : 0 ≤ k) (heps : 0 < eps)
    (L n : ℕ) (hn : 1 ≤ n) (hLn : 2 * L ≤ n)
    (hquad : (16 * k / eps) ^ 2 ≤ (n : ℝ))
    (hlinear : 1024 * k / eps ≤ (n : ℝ))
    (hprefix : (∑ j ∈ Finset.range n, mass j) ≤
      k * (4 * Real.log ((n : ℝ) + 1) + 256)) :
    ∃ j : ℕ, L ≤ j ∧ j < n ∧ mass j ≤ eps := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hroot0 := Real.sqrt_nonneg (n : ℝ)
  have hroot_sq := Real.sq_sqrt hn0
  have hq0 : 0 ≤ 16 * k / eps := by positivity
  have hroot : 16 * k / eps ≤ Real.sqrt (n : ℝ) := by
    nlinarith
  have hq := (div_le_iff₀ heps).mp hroot
  have hl := (div_le_iff₀ heps).mp hlinear
  have hprod := mul_le_mul_of_nonneg_right hq hroot0
  have hs : eps * Real.sqrt (n : ℝ) ^ 2 = eps * (n : ℝ) :=
    congrArg (fun t : ℝ => eps * t) hroot_sq
  have hlog := log_one_add_le_sqrt (n : ℝ) hn0
  have hmass : (∑ j ∈ Finset.range n, mass j) ≤ eps * (n : ℝ) / 2 := by
    have hscaled := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * k)
    nlinarith
  exact small_mode_in_Ico_of_prefix_le mass hpos L n (by omega) hLn eps heps hmass

end RiemannResearch.Analysis.EffectiveLogarithmicSelection
