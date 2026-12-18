import RiemannResearch.Analysis.DirichletPolynomialMeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated logarithmic lists for the equal-height twin diagonal
Source: FMZ · Haar · Primes, journal entry equal-heights.
Keep the smaller spacing penalty for the sum frequency.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.FMZSampling

def block (X : ℕ) := Finset.Ioc X (2 * X)
def diff (n : ℕ) := Real.log n - Real.log ((n : ℝ)+2)
def carrier (X : ℕ) := Real.log 2 + 2 * Real.log ((X : ℝ)+1)
def plus (X n : ℕ) := Real.log n + Real.log ((n : ℝ)+2) - carrier X

theorem coordinates {X n : ℕ} (_hX : 1 ≤ X) (hn : n ∈ block X) :
    2 ≤ (n : ℝ) ∧ (X : ℝ)+1 ≤ n ∧ (n : ℝ) ≤ 2*X := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
  exact ⟨by exact_mod_cast (show 2 ≤ n by omega), by exact_mod_cast ha, by exact_mod_cast hb⟩

theorem diff_small {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ block X) :
    |diff n| ≤ 1 := by
  obtain ⟨h,_,_⟩ := coordinates hX hn
  have h0 : 0 < (n : ℝ) := by linarith
  have h2 := Real.log_le_log (by positivity : 0 < (n : ℝ)+2)
    (by linarith : (n : ℝ)+2 ≤ 2*n)
  rw [Real.log_mul (by norm_num) h0.ne'] at h2
  unfold diff
  exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],
    by linarith [Real.log_le_log h0 (by linarith : (n : ℝ) ≤ n+2)]⟩

theorem plus_small {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ block X) :
    |plus X n| ≤ 1 := by
  obtain ⟨_,ha,hb⟩ := coordinates hX hn
  have h0 : 0 < (X : ℝ)+1 := by positivity
  have he (u : ℝ) (hl : (X : ℝ)+1 ≤ u) (hu : u ≤ 2*(X+1:ℝ)) :
      Real.log ((X:ℝ)+1) ≤ Real.log u ∧
      Real.log u ≤ Real.log 2 + Real.log ((X:ℝ)+1) := by
    rw [← Real.log_mul (by norm_num) h0.ne']
    exact ⟨Real.log_le_log h0 hl, Real.log_le_log (h0.trans_le hl) hu⟩
  obtain ⟨a,b⟩ := he n ha (by linarith)
  obtain ⟨c,d⟩ := he (n+2) (by linarith) (by linarith)
  unfold plus carrier
  exact abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)], by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem diff_space {X m n : ℕ} (hX : 1 ≤ X) (hm : m ∈ block X) (hn : n ∈ block X) :
    |(m : ℝ) - n| ≤ 2 * ((X:ℝ)+1)^2 * |diff m - diff n| := by
  obtain ⟨_,_,ha⟩ := coordinates hX hm
  obtain ⟨_,_,hb⟩ := coordinates hX hn
  have h (a b : ℝ) (h1 : 0 < b) (h2 : a ≤ 2*X) (h3 : b ≤ 2*X) :
      a*(b+2) ≤ 4*((X:ℝ)+1)^2 := by
    nlinarith only [mul_le_mul h2 (show b+2 ≤ 2*((X:ℝ)+1) by linarith)
      (by linarith : 0 ≤ b+2) (by positivity), Nat.cast_nonneg (α := ℝ) X]
  have hm0 : 0 < (m : ℝ) := by linarith [(coordinates hX hm).1]
  have hn0 : 0 < (n : ℝ) := by linarith [(coordinates hX hn).1]
  have hlog := Real.abs_sub_le_mul_abs_log_sub_of_le (by positivity)
    (h _ _ hn0 ha hb) (by positivity) (h _ _ hm0 hb ha)
  rw [Real.log_mul hm0.ne' (by positivity), Real.log_mul hn0.ne' (by positivity),
    show (m:ℝ)*(n+2)-n*(m+2) = 2*(m-n:ℝ) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    show Real.log m + Real.log (n+2 : ℝ) - (Real.log n + Real.log (m+2 : ℝ)) =
      diff m - diff n by unfold diff; ring] at hlog
  linarith

theorem plus_space {X m n : ℕ} (hX : 1 ≤ X) (hm : m ∈ block X) (hn : n ∈ block X) :
    |(m : ℝ) - n| ≤ 2 * ((X:ℝ)+1) * |plus X m - plus X n| := by
  obtain ⟨_,hma,ha⟩ := coordinates hX hm
  obtain ⟨_,hna,hb⟩ := coordinates hX hn
  have h (a : ℝ) (h1 : 0 < a) (h2 : a ≤ 2*X) :
      a*(a+2) ≤ 4*((X:ℝ)+1)^2 := by
    nlinarith [mul_le_mul h2 (show a+2 ≤ 2*((X:ℝ)+1) by linarith)
      (by linarith : 0 ≤ a+2) (by positivity), Nat.cast_nonneg (α := ℝ) X]
  have hm0 : 0 < (m : ℝ) := by linarith [(coordinates hX hm).1]
  have hn0 : 0 < (n : ℝ) := by linarith [(coordinates hX hn).1]
  have hlog := Real.abs_sub_le_mul_abs_log_sub_of_le (by positivity)
    (h _ hm0 ha) (by positivity) (h _ hn0 hb)
  rw [Real.log_mul hm0.ne' (by positivity), Real.log_mul hn0.ne' (by positivity),
    show (m:ℝ)*(m+2)-n*(n+2) = (m+n+2:ℝ)*(m-n:ℝ) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < (m+n+2:ℝ)),
    show Real.log m + Real.log (m+2 : ℝ) - (Real.log n + Real.log (n+2 : ℝ)) =
      plus X m - plus X n by unfold plus; ring] at hlog
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*((X:ℝ)+1))).mp
  linarith only [hlog, mul_le_mul_of_nonneg_right
    (show 2*((X:ℝ)+1) ≤ (m+n+2:ℝ) by linarith) (abs_nonneg (m-n:ℝ))]

end RiemannResearch.Analysis.FMZSampling
