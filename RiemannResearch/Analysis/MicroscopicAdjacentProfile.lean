import RiemannResearch.Analysis.MicroscopicRetainedProfile
import Mathlib.Tactic

/-!
# Adjacent windows with the diagonal canceled exactly

Twice the number of retained cross pairs is the retained count for
the union less the two internal counts. The optimal continuous
relaxation uses the square root of 8 J (J+1), in place of 6 J (J+1).
-/
noncomputable section
namespace RiemannResearch.Analysis.MicroscopicRankCover

def crossCap (J : ℕ) : ℝ := 4*(J:ℝ)+2 - Real.sqrt (8*(J:ℝ)*(J+1))

theorem crossCap_lower (J : ℕ) : (J:ℝ)+1 ≤ crossCap J := by
  have h : Real.sqrt (8*(J:ℝ)*(J+1)) ≤ 3*(J:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    nlinarith only [sq_nonneg ((J:ℝ)-1)]
  unfold crossCap
  linarith only [h]

theorem crossCap_upper {J : ℕ} (hj : 0 < J) :
    crossCap J ≤ (4-Real.sqrt 8)*(J:ℝ)+1 := by
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hs : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have h : Real.sqrt 8 * (J:ℝ) + 1 ≤ Real.sqrt (8*(J:ℝ)*(J+1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [add_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    linarith only [hJ,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) J)]
  unfold crossCap
  linarith only [h]

theorem cross_diagonal_bound (J k : ℕ) :
    retained J (k+k) - 2*retained J k ≤ crossCap J * k := by
  have hlo := mul_le_mul_of_nonneg_right (crossCap_lower J) (Nat.cast_nonneg (α:=ℝ) k)
  rcases le_total J k with h|h
  · rw [retained_linear (show J ≤ k+k by omega),retained_linear h]
    push_cast
    have hh : (J:ℝ) ≤ k := by exact_mod_cast h
    linarith only [hlo,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (J:ℝ)+1)]
  rw [retained_sq h]
  rcases le_total (k+k) J with hk|hk
  · rw [retained_sq hk]
    push_cast
    have hh : (k:ℝ)+k ≤ J := by exact_mod_cast hk
    linarith only [hlo,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),
      Nat.cast_nonneg (α:=ℝ) k]
  rw [retained_linear hk]
  push_cast
  unfold crossCap
  have hs := Real.sq_sqrt (show 0 ≤ 8*(J:ℝ)*(J+1) by positivity)
  nlinarith only [hs,sq_nonneg (4*(k:ℝ) - Real.sqrt (8*(J:ℝ)*(J+1)))]

theorem cross_profile_bound (J a b : ℕ) :
    retained J (a+b) - (retained J a + retained J b) ≤ crossCap J / 2 * (a+b:ℕ) := by
  push_cast
  linarith only [retained_midpoint J a b,cross_diagonal_bound J a,cross_diagonal_bound J b]

end RiemannResearch.Analysis.MicroscopicRankCover
