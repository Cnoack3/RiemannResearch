/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotProductSplit

/-!
# An extra exponential saving in the moving energy excess

Take H = ceil(T^(1-3/k)) for k at least three. The short segment is
absorbed by the spare factor T^(1/k). The late discrepancy contributes
H^(1-2σ) ≤ exp(6-2k). This replaces exp(-2k) by exp(-4k) in the
excess term. The residual power T^(1-2/k) is still unbounded.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate


def splitScale (T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.log T - 3 * (Real.log T / k))

theorem splitScale_power {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ splitScale T k ∧ splitScale T k ≤ movingScale T k ∧
    Real.exp (-2 * (k : ℝ)) * (⌈splitScale T k⌉₊ : ℝ) ^ (1 - 2 * movingSigma T k) ≤
      Real.exp 6 * Real.exp (-4 * (k : ℝ)) := by
  have hl := Real.log_pos ht
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h : 0 < splitScale T k := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · rw [splitScale, Real.one_le_exp_iff]
    have h1 := mul_le_mul_of_nonneg_right hk3 (div_nonneg hl.le hk0.le)
    rw [mul_div_cancel₀ _ hk0.ne'] at h1
    exact sub_nonneg.mpr h1
  · rw [splitScale, movingScale, Real.exp_le_exp]
    linarith only [div_pos hl hk0]
  have hs : 1 - 2 * movingSigma T k ≤ 0 := by
    unfold movingSigma
    linarith only [div_pos hk0 hl]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h (Nat.le_ceil _) hs)
    (Real.exp_pos (-2 * (k : ℝ))).le).trans_eq
  rw [Real.rpow_def_of_pos h, ← Real.exp_add, ← Real.exp_add, splitScale, Real.log_exp]
  congr 1
  unfold movingSigma
  field_simp <;> ring

private theorem spare_factor {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      Real.log T ^ 5 * Real.exp (4 * (k : ℝ)) ≤ Real.exp (Real.log T / k) := by
  have hlim : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 2 *
      Real.exp (-(Real.log (Real.log T)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  let R := 5 + 4 * B
  have hr : 0 < R := by unfold R; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hlim.eventually_le_const (show 0 < 1 / (B * R) by positivity)] with T ht hj hq
  intro k hk hkB
  have hl := Real.log_pos ht
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  change 1 ≤ Real.log (Real.log T) at hj
  have hj0 : 0 < Real.log (Real.log T) := by linarith only [hj]
  rw [Real.exp_neg, Real.exp_log hl, ← div_eq_mul_inv, div_le_div_iff₀ hl (by positivity)] at hq
  have hbig : R * Real.log (Real.log T) ≤ Real.log T / k := by
    apply (le_div_iff₀ hk0).mpr
    apply (mul_le_mul_of_nonneg_left hkB (by positivity : 0 ≤ R * Real.log (Real.log T))).trans
    linarith only [hq]
  have he : Real.log T ^ 5 = Real.exp (5 * Real.log (Real.log T)) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hl]
  rw [he, ← Real.exp_add, Real.exp_le_exp]
  unfold R at hbig
  linarith only [hbig, hkB]

theorem splitScale_absorbed {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      splitScale T k * Real.log T ^ 4 ≤ movingCost T k * Real.exp (-4 * (k : ℝ)) := by
  filter_upwards [spare_factor hB, eventually_gt_atTop (1 : ℝ)] with T h ht
  intro k hk hb
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < splitScale T k := Real.exp_pos _
  have he : movingCost T k = splitScale T k * Real.exp (Real.log T / k) *
      (2 * k / Real.log T) := by
    rw [movingCost_eq ht0, Real.rpow_def_of_pos ht0, splitScale, ← Real.exp_add]
    congr 2
    ring
  rw [he, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    ← mul_div_assoc, le_div_iff₀ hl]
  have h1 := mul_le_mul_of_nonneg_left (h k hk hb) hs.le
  linarith only [h1, mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (k : ℝ) by linarith)
    (by positivity : 0 ≤ splitScale T k * Real.exp (Real.log T / k))]

private theorem split_poles {T : ℝ} (hl : 1 ≤ Real.log T) {k N : ℕ} (hk : 2 ≤ k)
    (hs : 1 / 2 < movingSigma T k) (hn : 1 ≤ N) (hN : (N : ℝ) ≤ T) :
    2 * poleZeta (movingSigma T k) * reciprocalMass N ^ 3 ≤ 32 * Real.log T ^ 4 := by
  have hl0 : 0 < Real.log T := zero_lt_one.trans_le hl
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1 / (2 * movingSigma T k - 1) ≤ Real.log T := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * movingSigma T k - 1)]
    rw [show Real.log T * (2 * movingSigma T k - 1) = 2 * k by
      unfold movingSigma
      field_simp <;> ring]
    linarith only [hk2]
  have hz : poleZeta (movingSigma T k) ≤ 2 * Real.log T := by
    apply (weightZeta_power_bounds hs).2.trans
    linarith only [hi, hl]
  have hm : reciprocalMass N ≤ 2 * Real.log T := by
    apply (reciprocalMass_le N).trans
    linarith only [Real.log_le_log (Nat.cast_pos.mpr hn) hN, hl]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2))
    (pow_le_pow_left₀ (reciprocalMass_nonneg N) hm 3)
    (pow_nonneg (reciprocalMass_nonneg N) _) (by positivity)).trans_eq
  ring

def splitConstant : ℝ := 8 * (8 * Real.exp 2 + 8) + 32 + 26112 * Real.exp 6

theorem movingResidueRows_gain {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingResidueRows T k| ≤ splitConstant * movingCost T k * Real.exp (-4 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    movingLength_bounds hB, movingSharp_lengths hB, movingResidueRows_split_bound hB,
    splitScale_absorbed hB] with T ht hl hy hh hsplit ha
  intro k hk hb
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hs, _, hn, hy0, _, _, _⟩ := hh k hk2 hb
  obtain ⟨_, _, hlo, hN⟩ := hy k hk2 hb
  obtain ⟨h1, h2, h3⟩ := splitScale_power ht hk
  have hL : 1 ≤ Real.log T ^ 4 := one_le_pow₀ hl
  have hH : 1 ≤ ⌈splitScale T k⌉₊ := Nat.one_le_cast.mp (h1.trans (Nat.le_ceil _))
  have hHN : ⌈splitScale T k⌉₊ ≤ movingLength T k := by
    apply Nat.ceil_le.mpr
    apply h2.trans
    apply le_trans _ hlo
    linarith only [hy0, mul_le_mul_of_nonneg_left hl hy0.le]
  have hq : (⌈splitScale T k⌉₊ : ℝ) ≤ 2 * splitScale T k := by
    linarith only [h1, Nat.ceil_lt_add_one (zero_le_one.trans h1)]
  have hc : 0 ≤ movingCost T k := by
    have ht0 := zero_lt_one.trans ht
    have hs0 : 0 < 2 * movingSigma T k - 1 := by linarith
    unfold movingCost
    positivity
  let U := movingCost T k * Real.exp (-4 * (k : ℝ))
  have hsU : splitScale T k ≤ U :=
    (le_mul_of_one_le_right (zero_le_one.trans h1) hL).trans (ha k hk2 hb)
  have hLU : Real.log T ^ 4 ≤ U :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ Real.log T ^ 4) h1).trans (ha k hk2 hb)
  have he : Real.exp (-2 * (k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hf : 4 * (⌈splitScale T k⌉₊ : ℝ) * ((8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ))) ≤
      8 * (8 * Real.exp 2 + 8) * U := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hq.trans
      (mul_le_mul_of_nonneg_left hsU (by norm_num : (0 : ℝ) ≤ 2))) (by norm_num : (0 : ℝ) ≤ 4))
      (mul_le_of_le_one_right (by positivity : 0 ≤ 8 * Real.exp 2 + 8) he)
      (by positivity) (by unfold U; positivity)).trans_eq
    ring
  apply (hsplit k hk2 hb _ hH hHN).trans
  have hp := split_poles hl hk2 hs hn hN
  unfold U at hf hLU
  unfold splitConstant
  linarith only [hf, hp, hLU, mul_le_mul_of_nonneg_left h3 hc]

/-- For every fixed width and real upper heights. The second term
still prevents the desired depth-uniform estimate. -/
theorem movingEnergy_split_gain {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ C * T * Real.exp (-2 * (k : ℝ)) +
        1024 * Real.pi * splitConstant * T * movingCost T k * Real.exp (-4 * (k : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := movingRowRemainder_upper hB
  obtain ⟨K, hK, h2⟩ := movingEnergy_two
  refine ⟨A + K, by positivity, ?_⟩
  filter_upwards [ha, h2, movingResidueRows_gain hB, eventually_gt_atTop (1 : ℝ)]
    with T he htwo hr ht
  intro k hk hb
  have ht0 := zero_lt_one.trans ht
  by_cases h : 3 ≤ k
  · have hx := he k hk hb
    unfold movingRowRemainder at hx
    linarith only [hx, mul_le_mul_of_nonneg_left (abs_le.mp (hr k h hb)).2
      (by positivity : 0 ≤ Real.pi * T),
      (by positivity : 0 ≤ K * T * Real.exp (-2 * (k : ℝ)))]
  have hk2 : k = 2 := by omega
  subst k
  have hc : 0 ≤ movingCost T 2 := by
    rw [movingCost_eq ht0]
    have hl := Real.log_pos ht
    positivity
  have hsplit : 0 ≤ splitConstant := by unfold splitConstant; positivity
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [show -2 * ((2 : ℕ) : ℝ) = -4 by norm_num]
  linarith only [htwo, (by positivity : 0 ≤ A * T * Real.exp (-4))]

#print axioms movingResidueRows_gain
#print axioms movingEnergy_split_gain

end RiemannResearch.Analysis.ConreyBaluyot
