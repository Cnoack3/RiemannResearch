import Lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MixedTP06Mellin

theorem chebyshev_increment_telescope (b : ℕ → ℝ) (n : ℕ) :
    (∑ s ∈ Finset.range n, (b s - b (s+1))) = b 0 - b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem power_margin_le (m : ℕ) {a r : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) :
    ((m+1 : ℕ) : ℝ)*r^m*(a-r) ≤ a^(m+1)-r^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hr
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr ha (m+1)) (sub_nonneg.mpr ha)
    push_cast at *
    simp only [Nat.succ_eq_add_one, pow_succ] at *
    nlinarith only [h₁,h₂]

theorem twin_chebyshev_gain {u b L Y : ℝ} (hu : 4 ≤ u) (hb : 3/4 < b)
    (hL : 0 < L) (hY : 0 < Y) (hs : 1024*Y ≤ u*L) :
    192*Y*L < b*L^2*((u+1/u)/2-1) := by
  have hp : 0 < u := by linarith
  have h1 : u/4 ≤ (u+1/u)/2-1 := by linarith [one_div_nonneg.mpr hp.le]
  have h2 := mul_le_mul_of_nonneg_right hs hL.le
  have h3 := mul_lt_mul_of_pos_right hb (show 0 < L^2*(u/4) by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b*L^2 by
    have : 0 < b := by linarith
    positivity)
  nlinarith only [h2,h3,h4]

run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declName in ([``chebyshev_increment_telescope, ``power_margin_le, ``twin_chebyshev_gain] : List Lean.Name) do
    for axiomName in (← Lean.collectAxioms declName) do
      unless allowed.contains axiomName do
        throwError "unexpected axiom {axiomName} in {declName}"

#print axioms chebyshev_increment_telescope
#print axioms power_margin_le
#print axioms twin_chebyshev_gain
end MixedTP06Mellin
