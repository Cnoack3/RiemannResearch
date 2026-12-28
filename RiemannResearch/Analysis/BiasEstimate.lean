import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.SignedSharp
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Signed gamma correction to the empirical Gram matrix

Source: the signed contour analysis for growing stationary recovery.
Subtract the conjugate-symmetric gamma endpoint before estimating the
residual. Only the endpoint carries the inverse ordinary gap.
-/

noncomputable section
open Filter Finset Zeta23
namespace RiemannResearch.Analysis.SharpStationary
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer GrowingStationary
open SelectedRecovery SignedSharp

/-- Signed correction with zero diagonal and a real normalizing count. -/
def bias (T : ℝ) (n m : ℕ) : ℂ :=
  (if n = m then 0 else if m < n then gammaTerm T (Real.log n - Real.log m)
    else star (gammaTerm T (Real.log m - Real.log n))) / (Ncount 0 T : ℂ)

theorem bias_diag (T : ℝ) (n : ℕ) : bias T n n = 0 := by simp [bias]

private theorem bias_swap {n m : ℕ} (h : n < m) (T : ℝ) :
    ‖err T n m - bias T n m‖ = ‖err T m n - bias T m n‖ ∧
    ‖bias T n m‖ = ‖bias T m n‖ := by
  simp only [err, bias, if_neg h.ne, if_neg h.ne', if_pos h, if_neg (not_lt.mpr h.le),
    sub_zero, ← sub_div, norm_div, norm_star]
  rw [← neg_sub (Real.log m) (Real.log n), ordinateSum_neg, ← star_sub, norm_star] <;> simp

private theorem bias_normalize {T c A B : ℝ} {z : ℂ} (hc : 0 < c) (ht : 1 < T)
    (hn : c * T * Real.log T ≤ (Ncount 0 T : ℝ))
    (hb : ‖z‖ ≤ A * Real.log T * B) :
    ‖z / (Ncount 0 T : ℂ)‖ ≤ A / c / T * B := by
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hn).trans ?_
  refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ c * T * Real.log T)).trans ?_
  exact le_of_eq (by field_simp <;> ring)

private theorem bias_gaps {X : ℕ} {T n m : ℝ} (hx : 3 ≤ X) (hxt : (X : ℝ) ≤ T)
    (hm : 0 < m) (hmn : m < n) (hn : n ≤ 2 * X) (h2 : n < 2 * m) :
    1 / (2 - n / m) ≤ 2 * Real.log T * (scale X * (1 / (2 * m - n))) ∧
    1 / Real.log (n / m) ≤ 2 * (X : ℝ) * (1 / (n - m)) := by
  have hn0 := hm.trans hmn
  have ha := sub_pos.mpr hmn
  have hb := sub_pos.mpr h2
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : (n - m) / n ≤ Real.log (n / m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hn0)
    rw [Real.log_div hm.ne' hn0.ne'] at h
    rw [Real.log_div hn0.ne' hm.ne', sub_div, div_self hn0.ne']
    linarith
  have hs := scale_pos hx
  have hscale : (X : ℝ) ≤ scale X * Real.log T := by
    calc
      _ = scale X * L X := (scale_mul hx).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxt) hs.le
  constructor
  · calc
      _ = m * (1 / (2 * m - n)) := by
        rw [show 2 - n / m = (2 * m - n) / m by field_simp]
        field_simp
      _ ≤ 2 * (scale X * Real.log T) * (1 / (2 * m - n)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 1 / ((n - m) / n) := one_div_le_one_div_of_le (by positivity) hlog
      _ = n * (1 / (n - m)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

set_option maxHeartbeats 550000 in
-- This comparison retains both gap costs and a common count normalization.
private theorem bias_ordered (rh : RiemannHypothesis) {C c T : ℝ} (hC : 0 < C)
    (hs : ∀ T x : ℝ, 10 ≤ T → 1 < x → x < 2 →
      ‖landauSum T (Real.log x) - gammaTerm T (Real.log x)‖ ≤
        C * (Real.log (T + 3) + 1 / (2 - x)))
    (hc : 0 < c) (ht : c * T * Real.log T ≤ (Ncount 0 T : ℝ)) (hT : 10 ≤ T)
    {X n m : ℕ} (hx : 3 ≤ X) (hxt : (X : ℝ) ≤ T)
    (hn : n ∈ block X) (hm : m ∈ block X) (hmn : m < n) :
    ‖err T n m - bias T n m‖ ≤ (2 * C + 6) / c / T * (1 + scale X * (1 / corner n m)) ∧
    ‖bias T n m‖ ≤ (2 * C + 6) / c / T * ((X : ℝ) * (1 / |(n : ℝ) - m|)) := by
  have ht1 : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht1
  have hL : Real.log (T + 3) ≤ 2 * Real.log T := by
    rw [two_mul, ← Real.log_mul ht0.ne' ht0.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hn' := mem_Ioc.mp hn
  have hm' := mem_Ioc.mp hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have h2 : (n : ℝ) < 2 * m := by exact_mod_cast (show n < 2 * m by omega)
  have hnx : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn'.2
  have h1 : (1 : ℝ) < n / (m : ℝ) := (lt_div_iff₀ hm0).mpr (by simpa using hmn')
  have h2' := (div_lt_iff₀ hm0).mpr h2
  have hd := sub_pos.mpr hmn'
  have hr := sub_pos.mpr h2
  have hx0 := scale_pos hx
  obtain ⟨hedge, hgap⟩ := bias_gaps hx hxt hm0 hmn' hnx h2
  simp only [err, bias, if_neg hmn.ne', if_pos hmn, sub_zero, ← sub_div,
    ← Real.log_div hn0.ne' hm0.ne', ordinate_eq rh, corner, min_eq_right hmn.le,
    max_eq_left hmn.le, abs_of_pos hd]
  constructor
  · refine bias_normalize hc ht1 ht ((hs T _ hT h1 h2').trans ?_)
    refine (mul_le_mul_of_nonneg_left (add_le_add hL hedge) hC.le).trans ?_
    have hp : 0 ≤ Real.log T * (scale X * (1 / (2 * (m : ℝ) - n))) := by positivity
    linarith only [hp, hl]
  · refine bias_normalize hc ht1 ht ((gamma_bound (by linarith : 8 ≤ T) (Real.log_pos h1)).trans ?_)
    rw [show 3 * Real.log T / Real.log ((n : ℝ) / m) =
        3 * Real.log T * (1 / Real.log ((n : ℝ) / m)) by ring]
    refine (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 3 * Real.log T)).trans ?_
    have hp : 0 ≤ C * Real.log T * ((X : ℝ) * (1 / ((n : ℝ) - m))) := by positivity
    linarith only [hp]

/-- The ordinary gap enters only the estimated size of the subtracted
term. The remaining error depends on the near-two corner. -/
theorem bias_estimate (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X → (X : ℝ) ≤ T →
      ∀ n ∈ block X, ∀ m ∈ block X,
        ‖err T n m - bias T n m‖ ≤ K / T * (1 + scale X * (1 / corner n m)) ∧
        ‖bias T n m‖ ≤ K / T * ((X : ℝ) * (1 / |(n : ℝ) - m|)) := by
  obtain ⟨C, hC, hs⟩ := signed_landau
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  refine ⟨(2 * C + 6) / c, by positivity, ?_⟩
  filter_upwards [hcount, eventually_count_pos, eventually_ge_atTop (10 : ℝ)] with T ht hN hT
  intro X hx hxt n hn m hm
  rcases lt_trichotomy n m with h|h|h
  · obtain ⟨he, hb⟩ := bias_swap h T
    rw [he, hb, abs_sub_comm (n : ℝ) (m : ℝ),
      show corner n m = corner m n by unfold corner; rw [min_comm n m, max_comm n m]]
    exact bias_ordered rh hC hs hc ht hT hx hxt hm hn h
  · subst m
    have ht0 : 0 < T := by linarith
    have hs0 := scale_pos hx
    have hn0 : (0 : ℝ) < n := by
      have hn' := mem_Ioc.mp hn
      exact_mod_cast (show 0 < n by omega)
    have hp : 0 < corner n n := by simp [corner, two_mul, hn0]
    rw [err_diag hN, bias_diag, sub_zero, norm_zero]
    constructor <;> positivity
  · exact bias_ordered rh hC hs hc ht hT hx hxt hn hm h

/-- info: 'RiemannResearch.Analysis.SharpStationary.bias_estimate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bias_estimate

end RiemannResearch.Analysis.SharpStationary
