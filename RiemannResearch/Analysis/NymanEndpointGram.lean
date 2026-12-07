import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint tests for the monomial Gram matrix on the unit interval

Eliminating the first row of the Cauchy Gram matrix preserves its entries on
the remaining indices after normalization at the endpoint. The pivot of degree
j has squared norm `1/(2*j+1)`. The resulting polynomial represents
endpoint evaluation on the first m degrees, as in the shifted Legendre argument
of `RiemannResearch/NYMAN_OPTIMAL_TRIAL_COST.md`.
-/
noncomputable section
open Polynomial
namespace RiemannResearch.Analysis.EndpointGram

private def pair (p q : ℝ[X]) := ∫ t in (0 : ℝ)..1, p.eval t * q.eval t

private theorem pair_symm (p q : ℝ[X]) : pair p q = pair q p := by
  simp only [pair, mul_comm]

private def combine (a b : ℝ) (p q : ℝ[X]) := C a * p + C b * q

private theorem pair_combine (a b : ℝ) (p q r : ℝ[X]) :
    pair (combine a b p q) r = a * pair p r + b * pair q r := by
  have hp : Continuous (fun t : ℝ => a * p.eval t * r.eval t) := (continuous_const.mul p.continuous).mul r.continuous
  have hq : Continuous (fun t : ℝ => b * q.eval t * r.eval t) := (continuous_const.mul q.continuous).mul r.continuous
  simp only [pair, combine, eval_add, eval_mul, eval_C, add_mul]
  rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private theorem pair_combine_right (a b : ℝ) (p q r : ℝ[X]) :
    pair r (combine a b p q) = a * pair r p + b * pair r q := by
  rw [pair_symm r, pair_combine, pair_symm p, pair_symm q]

private def A (a k : ℕ) : ℝ := ((k : ℝ) + a + 1) / (k - (a : ℝ))
private def B (a k : ℕ) : ℝ := -(2 * (a : ℝ) + 1) / (k - (a : ℝ))

private def row : ℕ → ℕ → ℝ[X]
  | 0, k => (1-X)^k
  | a+1, k => combine (A a k) (B a k) (row a k) (row a a)

/-- The optimal unnormalized endpoint test on polynomials of degree below m. -/
def test : ℕ → ℝ[X]
  | 0 => 0
  | a+1 => combine 1 (2*(a:ℝ)+1) (test a) (row a a)

private theorem row_zero (a k : ℕ) (h : a ≤ k) : (row a k).eval 0 = 1 := by
  induction a generalizing k with
  | zero => simp [row]
  | succ a ih =>
    have hk : (a : ℝ) < k := by exact_mod_cast h
    simp only [row, combine, eval_add, eval_mul, eval_C, ih k (by omega), ih a le_rfl, mul_one]
    unfold A B
    field_simp [(sub_pos.mpr hk).ne']
    ring

theorem test_endpoint (m : ℕ) : (test m).eval 0 = (m : ℝ)^2 := by
  induction m with
  | zero => simp [test]
  | succ m ih => simp [test, combine, ih, row_zero m m le_rfl]; ring

private theorem row_degree (a k : ℕ) (h : a ≤ k) : (row a k).natDegree ≤ k := by
  induction a generalizing k with
  | zero =>
    simpa [row] using (show ((1 - X : ℝ[X])^k).natDegree ≤ k by
      calc
        _ ≤ k * (1-X : ℝ[X]).natDegree := natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left _ ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
        _ = k := by simp)
  | succ a ih =>
    change (C _ * row a k + C _ * row a a).natDegree ≤ k
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (ih k (by omega))
    · exact (natDegree_C_mul_le _ _).trans ((ih a le_rfl).trans (by omega))

theorem test_degree {m : ℕ} (hm : 0 < m) : (test m).natDegree < m := by
  cases m with
  | zero => omega
  | succ m =>
    induction m with
    | zero => norm_num [test, combine, row]
    | succ m ih =>
      change (C 1 * test (m+1) + C _ * row (m+1) (m+1)).natDegree < m+2
      apply Nat.lt_succ_of_le
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans (Nat.le_of_lt (ih (by omega)))
      · exact (natDegree_C_mul_le _ _).trans (row_degree _ _ le_rfl)

private theorem gram (a : ℕ) :
    (∀ k l, a ≤ k → a ≤ l → pair (row a k) (row a l) = 1/((k : ℝ)+l+1)) ∧
    (∀ k, a ≤ k → pair (test a) (row a k) = 0) ∧
    pair (test a) (test a) = (a : ℝ)^2 := by
  induction a with
  | zero =>
    refine ⟨?_, by simp [test, pair], by simp [test, pair]⟩
    intro k l _ _
    simp only [row, pair, eval_pow, eval_sub, eval_one, eval_X, ← pow_add]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(k+l)) 1]
    simp [integral_pow, Nat.cast_add]
  | succ a ih =>
    obtain ⟨hg, ho, he⟩ := ih
    have hz (k : ℕ) (h : a < k) : (k : ℝ) - a ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast h.ne')
    have hd (k l : ℕ) : (k : ℝ)+l+1 ≠ 0 := by positivity
    constructor
    · intro k l hk hl
      simp only [row, pair_combine, pair_combine_right, hg k l (by omega) (by omega),
        hg k a (by omega) le_rfl, hg a l le_rfl (by omega), hg a a le_rfl le_rfl, A, B]
      field_simp [hz k (by omega), hz l (by omega), hd] <;> ring
    constructor
    · intro k hk
      simp only [test, row, pair_combine, pair_combine_right, ho k (by omega), ho a le_rfl,
        hg a k le_rfl (by omega), hg a a le_rfl le_rfl, A, B]
      field_simp [hz k (by omega), hd] <;> ring
    · simp only [test, pair_combine, pair_combine_right, he, ho a le_rfl,
        show pair (row a a) (test a) = 0 by rw [pair_symm, ho a le_rfl], hg a a le_rfl le_rfl]
      push_cast
      field_simp [hd] <;> ring

theorem test_energy (m : ℕ) :
    (∫ t in (0 : ℝ)..1, ((test m).eval t)^2) = (m : ℝ)^2 := by
  simpa [pair, sq] using (gram m).2.2

end RiemannResearch.Analysis.EndpointGram
