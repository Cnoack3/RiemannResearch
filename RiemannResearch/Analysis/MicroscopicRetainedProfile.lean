import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Retaining an index band in consecutive labels

The count includes both orientations and the diagonal. The loss is
twice the number of long increasing pairs. The exact finite test for
a linear majorant needs only the first J window populations.
-/
noncomputable section
namespace RiemannResearch.Analysis.MicroscopicRankCover

def retained (J k : ℕ) : ℝ := (k:ℝ)^2 - 2 * ((k-J).choose 2 : ℝ)

theorem retained_sq {J k : ℕ} (h : k ≤ J) : retained J k = (k:ℝ)^2 := by
  simp [retained, Nat.sub_eq_zero_of_le h]

theorem retained_linear {J k : ℕ} (h : J ≤ k) :
    retained J k = (2*(J:ℝ)+1)*k - (J:ℝ)*(J+1) := by
  have hc (n : ℕ) : 2 * (n.choose 2 : ℝ) = (n:ℝ)*((n:ℝ)-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      push_cast
      linarith
  rw [retained, hc, Nat.cast_sub h]
  ring

theorem retained_support (J k : ℕ) {s : ℝ} (hs : 2 * s ≤ 2 * (J : ℝ) + 1) :
    2*s*k - s^2 ≤ retained J k := by
  rcases le_total k J with h|h
  · rw [retained_sq h]
    nlinarith [sq_nonneg ((k:ℝ)-s)]
  rw [retained_linear h]
  have hk : (J:ℝ) ≤ k := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hk),sq_nonneg ((J:ℝ)-s)]

theorem retained_midpoint (J a b : ℕ) :
    2 * retained J (a+b) ≤ retained J (a+a) + retained J (b+b) := by
  rcases le_total (a+b) J with h|h
  · have hu : ((a:ℝ)+b) ≤ J := by exact_mod_cast h
    have hs : 2*((a:ℝ)+b) ≤ 2*(J:ℝ)+1 := by linarith
    have h1 := retained_support J (a+a) hs
    have h2 := retained_support J (b+b) hs
    rw [retained_sq h]
    push_cast at h1 h2 ⊢
    linarith
  have hl (k : ℕ) : (2*(J:ℝ)+1)*k - (J:ℝ)*(J+1) ≤ retained J k := by
    rcases le_or_gt J k with h'|h'
    · exact (retained_linear h').symm.le
    rw [retained_sq h'.le]
    have hk : (k:ℝ) ≤ J := by exact_mod_cast h'.le
    nlinarith [sq_nonneg ((J:ℝ)-k)]
  have h1 := hl (a+a)
  have h2 := hl (b+b)
  rw [retained_linear h]
  push_cast at h1 h2 ⊢
  linarith

def ProfileCap (J : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, retained J (k+k) - 3/2 * retained J k ≤ c*k

theorem profileCap_iff_finite {J : ℕ} (hJ : 0 < J) (c : ℝ) :
    ProfileCap J c ↔ ∀ k : ℕ, 1 ≤ k → k ≤ J →
      retained J (k+k) - 3/2 * retained J k ≤ c*k := by
  constructor
  · exact fun h k _ _ => h k
  intro h k
  by_cases hk : k = 0
  · simp [hk, retained]
  rcases le_total k J with hu|hu
  · exact h k (by omega) hu
  have hb := h J hJ le_rfl
  rw [retained_linear (show J ≤ J+J by omega),retained_linear le_rfl] at hb
  rw [retained_linear (show J ≤ k+k by omega),retained_linear hu]
  push_cast at hb ⊢
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hle : (J:ℝ) ≤ k := by exact_mod_cast hu
  have hz : 3/2*(J:ℝ)+1 ≤ c := by
    apply (mul_le_mul_iff_left₀ hj).mp
    linarith
  nlinarith only [hb,mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hle),
    mul_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) (sub_nonneg.mpr hle)]

def rootCap (J : ℕ) : ℝ := 4*(J:ℝ)+2 - Real.sqrt (6*(J:ℝ)*(J+1))

theorem root_profileCap {J : ℕ} (hJ : 0 < J) : ProfileCap J (rootCap J) := by
  apply (profileCap_iff_finite hJ _).mpr
  intro k _ hk
  have hj : (k:ℝ) ≤ J := by exact_mod_cast hk
  let s := Real.sqrt (6*(J:ℝ)*(J+1))
  have hs : s^2 = 6*(J:ℝ)*(J+1) := Real.sq_sqrt (by positivity)
  change _ ≤ (4*(J:ℝ)+2-s)*k
  rw [retained_sq hk]
  rcases le_total (k+k) J with h|h
  · rw [retained_sq h]
    push_cast
    have hu : (k:ℝ)+k ≤ J := by exact_mod_cast h
    have he : s ≤ 5/2*(J:ℝ)+2 := by
      nlinarith [sq_nonneg (J:ℝ),Nat.cast_nonneg (α:=ℝ) J]
    nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k), sq_nonneg (k:ℝ)]
  rw [retained_linear h]
  push_cast
  nlinarith only [hs,sq_nonneg (3*(k:ℝ)-s)]

theorem first_profileCap : ProfileCap 1 (5/2) := by
  apply (profileCap_iff_finite (by decide : 0 < 1) _).mpr
  intro k hk hl
  rw [show k = 1 by omega]
  norm_num [retained, Nat.choose]

theorem adjacent_profile_bound {J : ℕ} {c : ℝ} (hc : ProfileCap J c) (a b : ℕ) :
    retained J (a+b) - 3/4 * (retained J a + retained J b) ≤ c/2 * (a+b:ℕ) := by
  push_cast
  linarith only [retained_midpoint J a b,hc a,hc b]

end RiemannResearch.Analysis.MicroscopicRankCover
