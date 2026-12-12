/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingBlockGrid
import RiemannResearch.Analysis.ActualSelbergExcessProfiles

/-!
# What the scalar one-log bounds alone can imply

First quantify the actual unconditional bound on the desired scale.
The second part gives an integer-mass example for abstract profiles.
Even simultaneous slope bounds with constants
1 / (2 - a), together with the one-log Ingham curve, do not force the
moving excess estimate by pointwise comparison alone.

Source: the proposed passage to two through a family of slopes.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Unconditional comparison on the full strip to be tested.
The extra log power records the loss of the Ingham tangent with
respect to the slope-two scale. -/
theorem moving_excess_with_log_loss (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ v ∈ Icc (1 / 2 : ℝ) 1,
        (v - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
        rightLogExcessWindow H T v ≤ C * T *
          (Real.exp (-2 * ((v - 1 / 2) * Real.log T)) *
           (Real.log T) ^ (2 + (2 / 3) * B)) := by
  obtain ⟨C,hC,h⟩ := exists_split_ingham_logExcess
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T ht ht1
  intro H hH v hv hb
  have hs := ht H hH v v hv.1 le_rfl hv.2
  simp only [sub_self, zero_mul, zero_add] at hs
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC ht0.le)
  rw [← Real.rpow_natCast _ 2, Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hl,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hb]

theorem moving_excess_75_14_with_log_loss :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ v ∈ Icc (1 / 2 : ℝ) 1,
        (v - 1 / 2) * Real.log T ≤ 75 / 14 * Real.log (Real.log T) →
        rightLogExcessWindow H T v ≤ C * T *
          (Real.exp (-2 * ((v - 1 / 2) * Real.log T)) *
           (Real.log T) ^ (39 / 7 : ℝ)) := by
  have h := moving_excess_with_log_loss (75 / 14)
  rw [show (2 : ℝ) + (2 / 3) * (75 / 14) = 39 / 7 by norm_num] at h
  exact h

#print axioms moving_excess_75_14_with_log_loss

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.MovingExcessProfile

/-- All m points in a block have the same real part β. -/
def countAt (m : ℕ) (β σ : ℝ) : ℝ := if σ ≤ β then (m : ℝ) else 0

private theorem ingham_conversion {T σ : ℝ} (ht : 4 ≤ T)
    (hs : 1 / 2 ≤ σ) (hs' : σ ≤ 2 / 3) :
    2 * T * Real.log T * Real.exp (-(3 / 2 : ℝ) * ((σ - 1 / 2) * Real.log T)) ≤
      8 * (T / 2) ^ (3 * (1 - σ) / (2 - σ)) * Real.log (T / 2) := by
  let q := 3 * (1 - σ) / (2 - σ)
  have ht0 : 0 < T := by linarith
  have hd : 0 < 2 - σ := by linarith
  have hq : q ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hp : 1 - 3 / 2 * (σ - 1 / 2) ≤ q := by
    apply (le_div_iff₀ hd).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs')]
  have hhalf : 0 < T / 2 := by positivity
  have hl : Real.log T ≤ 2 * Real.log (T / 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ T / 2 by linarith)
    rw [Real.log_div ht0.ne' (by norm_num)] at h ⊢
    linarith
  have hcomp : T ^ q ≤ 2 * (T / 2) ^ q := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
    rw [Real.rpow_one] at h
    calc
      _ = (2 * (T / 2)) ^ q := by rw [show 2 * (T / 2) = T by ring]
      _ = (2 : ℝ) ^ q * (T / 2) ^ q := Real.mul_rpow (by norm_num) hhalf.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hp' := (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith) hp).trans hcomp
  have he : T ^ (1 - 3 / 2 * (σ - 1 / 2)) =
      T * Real.exp (-(3 / 2 : ℝ) * ((σ - 1 / 2) * Real.log T)) := by
    rw [Real.rpow_def_of_pos ht0, show Real.log T * (1 - 3 / 2 * (σ - 1 / 2)) =
      Real.log T + -(3 / 2 : ℝ) * ((σ - 1 / 2) * Real.log T) by ring,
      Real.exp_add, Real.exp_log ht0]
  rw [he] at hp'
  have hlog := Real.log_nonneg (show 1 ≤ T by linarith)
  change _ ≤ 8 * (T / 2) ^ q * Real.log (T / 2)
  linarith only [mul_le_mul hp' hl hlog (by positivity)]
/-- For any proposed D one can choose a *fixed* integer k and then
use every sufficiently large T, hence also arbitrarily large powers
of two. All constants in the two count majorants are independent of D.
The payoff m(β-σ_k) exceeds D T exp(-2k). -/
theorem one_log_profiles_insufficient {B : ℝ} (hB : 0 < B) (D : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ T : ℝ in atTop, (k : ℝ) ≤ B * Real.log (Real.log T) ∧
      ∃ β : ℝ, ∃ m : ℕ, 1 / 2 + (k : ℝ) / Real.log T < β ∧ β ≤ 2 / 3 ∧
        (∀ a : ℝ, 0 ≤ a → a < 2 → ∀ σ : ℝ, 1 / 2 ≤ σ →
          countAt m β σ ≤ 1 / (2 - a) * T * Real.log T *
            Real.exp (-a * ((σ - 1 / 2) * Real.log T))) ∧
        (∀ σ ∈ Icc (1 / 2 : ℝ) 1, countAt m β σ ≤
          8 * (T / 2) ^ (3 * (1 - σ) / (2 - σ)) * Real.log (T / 2)) ∧
        D * T * Real.exp (-2 * (k : ℝ)) <
          (m : ℝ) * (β - (1 / 2 + (k : ℝ) / Real.log T)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 ((D + 1) * Real.exp 2))
  have hk2 : (2 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hD : (D + 1) * Real.exp 2 < k := (le_max_right _ _).trans_lt hk
  refine ⟨k,by exact_mod_cast hk2.le,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (6 * ((k : ℝ) + 1)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((k : ℝ) / B),
    eventually_ge_atTop (Real.exp (2 * (k : ℝ)))] with T ht hl hb hb'
  have ht0 : 0 < T := by linarith
  have hl1 : 1 ≤ Real.log T := by linarith only [hl,hk2]
  have hl0 := zero_lt_one.trans_le hl1
  let x := (k : ℝ) + 1
  let β := 1 / 2 + x / Real.log T
  let M := (k : ℝ) * Real.exp (-2 * x) * (T * Real.log T)
  let m := ⌊M⌋₊
  have hx : (β - 1 / 2) * Real.log T = x := by
    unfold β
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hl0.ne']
  have hβ : β ≤ 2 / 3 := by
    have hs := (div_le_iff₀ hl0).mpr (show x ≤ 1 / 6 * Real.log T by
      unfold x; linarith only [hl])
    unfold β
    linarith only [hs]
  have hgap : β - (1 / 2 + (k : ℝ) / Real.log T) = 1 / Real.log T := by
    unfold β x
    ring
  have hs (a : ℝ) (ha : 0 ≤ a) (ha' : a < 2) (σ : ℝ) (_ : 1 / 2 ≤ σ) :
      countAt m β σ ≤ 1 / (2 - a) * T * Real.log T *
        Real.exp (-a * ((σ - 1 / 2) * Real.log T)) := by
    have hd := sub_pos.mpr ha'
    unfold countAt
    split_ifs with h
    · have h₁ : (2 - a) * (k : ℝ) ≤ Real.exp ((2 - a) * x) := by
        have h := Real.add_one_le_exp ((2 - a) * x)
        unfold x at h
        linarith only [h,hd]
      have h₂ : (k : ℝ) * Real.exp (-2 * x) ≤ 1 / (2 - a) * Real.exp (-a * x) := by
        rw [one_div,← div_eq_inv_mul]
        apply (le_div_iff₀ hd).mpr
        have h := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-2 * x)).le
        rw [← Real.exp_add,show (2 - a) * x + -2 * x = -a * x by ring] at h
        linarith only [h]
      have h₃ := (mul_le_mul_of_nonneg_right (sub_le_sub_right h (1 / 2)) hl0.le).trans hx.le
      have h₄ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h₃ (neg_nonpos.mpr ha))
      apply (Nat.floor_le (show 0 ≤ M by unfold M; positivity)).trans
      unfold M
      linarith only [mul_le_mul_of_nonneg_right (h₂.trans
        (mul_le_mul_of_nonneg_left h₄ (by positivity))) (mul_pos ht0 hl0).le]
    · positivity
  refine ⟨by rw [mul_comm B]; exact (div_le_iff₀ hB).mp hb,β,m,
    sub_pos.mp (by rw [hgap]; exact one_div_pos.mpr hl0),hβ,hs,?_,?_⟩
  · intro σ hσ
    by_cases h : σ ≤ β
    · have h' := hs (3 / 2) (by norm_num) (by norm_num) σ hσ.1
      rw [show (1 : ℝ) / (2 - 3 / 2) = 2 by norm_num] at h'
      exact h'.trans (ingham_conversion ht hσ.1 (h.trans hβ))
    · rw [countAt,if_neg h]
      have hlog := Real.log_nonneg (show 1 ≤ T / 2 by linarith only [ht])
      positivity
  · rw [hgap,← mul_div_assoc, mul_one]
    apply (lt_div_iff₀ hl0).mpr
    have hf : M < (m : ℝ) + 1 := Nat.lt_floor_add_one M
    have h₁ := mul_lt_mul_of_pos_right hD (Real.exp_pos (-2 * x))
    rw [mul_assoc,← Real.exp_add,show 2 + -2 * x = -2 * (k : ℝ) by unfold x; ring] at h₁
    have h₂ : 1 ≤ T * Real.exp (-2 * (k : ℝ)) := by
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
      exact (one_le_div (Real.exp_pos _)).mpr hb'
    have h₃ := one_le_mul_of_one_le_of_one_le h₂ hl1
    unfold M at hf
    linarith only [hf,h₃,mul_lt_mul_of_pos_right h₁ (mul_pos ht0 hl0)]

#print axioms one_log_profiles_insufficient

end RiemannResearch.Analysis.MovingExcessProfile
