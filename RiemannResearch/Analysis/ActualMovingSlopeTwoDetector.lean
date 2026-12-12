/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ActualSelbergTruncatedNearLine
import RiemannResearch.Analysis.DyadicPowerLogBound
import RiemannResearch.Analysis.ActualZeroDensityLogExcess
import RiemannResearch.Analysis.ActualZeroCountUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slope two on a shrinking strip

Source: user-provided detector and FMZ proposal. The upper cutoff moves
like B log log T / log T. The cap at 3/4 gives a fixed geometric ratio.
The amplitude and cap errors in the dyadic excess remain explicit.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Open analytic hypothesis only on a shrinking transition strip. -/
def MovingSlopeTwoExcess (B : ℝ) : Prop :=
  ∃ A D E H : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 1 < H ∧
    ∀ T : ℝ, H ≤ T → ∀ v ∈ Icc (1 / 2 + A / Real.log T) (3 / 4 : ℝ),
      (v - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T v ≤
        D * T * Real.exp (-(2 * Real.log T) * (v - 1 / 2)) + E * Real.log T

theorem moving_ratio_tendsto_zero (B : ℝ) :
    Tendsto (fun T : ℝ => B * (Real.log (Real.log T) / Real.log T)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    have h' : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
      apply h.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      simp only [Function.comp_def, pow_one, Real.exp_neg, Real.exp_log (Real.log_pos hT),
        div_eq_mul_inv]
    simpa only [mul_zero] using h'.const_mul B

/-- The new assumption follows from the fixed-strip version at any b > 1/2. -/
theorem SlopeTwoDetectorExcess.moving {b : ℝ}
    (hd : SlopeTwoDetectorExcess b) (hb : 1 / 2 < b) (B : ℝ) :
    MovingSlopeTwoExcess B := by
  obtain ⟨A, D, E, H, hD, hE, hH, hw⟩ := hd
  have hlim := moving_ratio_tendsto_zero B
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hlim.eventually_le_const (sub_pos.mpr hb))
  refine ⟨A, D, E, max H U, hD, hE, hH.trans_le (le_max_left _ _), ?_⟩
  intro T hT v hv hlim'
  have hH' := (le_max_left H U).trans hT
  have h := hU T ((le_max_right _ _).trans hT)
  rw [← mul_div_assoc] at h
  have hvb := ((le_div_iff₀ (Real.log_pos (hH.trans_le hH'))).mpr hlim').trans h
  exact hw T hH' v ⟨hv.1, by linarith only [hvb]⟩

private theorem moving_log_le_power_div {T a η σ : ℝ} (hT : 1 ≤ T) (ha : 0 ≤ a)
    (hp : 0 < 1 - a * η) (hσ : σ ≤ 1 / 2 + η) :
    Real.log T ≤ T ^ (1 - a * (σ - 1 / 2)) / (1 - a * η) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ T ^ (1 - a * η) := by
      rw [Real.rpow_def_of_pos hT0]
      linarith only [Real.add_one_le_exp (Real.log T * (1 - a * η))]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT (by
      nlinarith only [mul_le_mul_of_nonneg_left
        (show σ - 1 / 2 ≤ η by linarith only [hσ]) ha])

theorem MovingSlopeTwoExcess.windows {W : ℝ} (hnear : MovingSlopeTwoExcess W) :
    ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T →
      ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ W * Real.log (Real.log T) →
        rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T := by
  let a := (2 : ℝ)
  let η := (1 / 4 : ℝ)
  have ha : 0 < a := by norm_num [a]
  have hp : 0 < 1 - a * η := by norm_num [a, η]
  obtain ⟨A, D, E, H₁, hD, hE, hH₁, hnear⟩ := hnear
  obtain ⟨B, hB, hband⟩ := exists_selberg_form_on_logarithmic_strip a (A + 1 / a) ha.le
  let H : ℝ := max H₁ 9
  let M : ℝ := a * Real.exp 1 * D + a * E / (1 - a * η)
  let K : ℝ := max B M
  have hH : 1 < H := hH₁.trans_le (le_max_left _ _)
  refine ⟨K, H, hB.le.trans (le_max_left _ _), hH, ?_⟩
  intro T hHT σ hσ' hbudget
  have hσ : σ ∈ Icc (1 / 2 : ℝ) (1 / 2 + η) := by
    exact ⟨hσ'.1, by unfold η; linarith only [hσ'.2]⟩
  rw [show 2 * (1 - σ) = 1 - a * (σ - 1 / 2) by unfold a; ring]
  have hT₁ : H₁ ≤ T := (le_max_left _ _).trans hHT
  have hT9 : 9 ≤ T := (le_max_right _ _).trans hHT
  have hT1 : 1 < T := hH.trans_le hHT
  have hT0 := zero_lt_one.trans hT1
  have hL := Real.log_pos hT1
  have enlarge {C : ℝ} (hCK : C ≤ K) :
      C * T ^ (1 - a * (σ - 1 / 2)) * Real.log T ≤
        K * T ^ (1 - a * (σ - 1 / 2)) * Real.log T :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hT0.le _)) hL.le
  by_cases hb : (σ - 1 / 2) * Real.log T ≤ A + 1 / a
  · have hw : rightInclusiveWindow (T / 2) T σ ≤ rightInclusiveCount T σ := by
      rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith)]
      exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
    exact hw.trans ((hband T hT9 σ hb).trans (enlarge (le_max_left _ _)))
  · have hq : 0 < a * Real.log T := mul_pos ha hL
    have hthin : (A + 1 / a) / Real.log T ≤ σ - 1 / 2 :=
      ((div_le_iff₀ hL).2 (le_of_not_ge hb))
    have hsum : A / Real.log T + 1 / (a * Real.log T) =
        (A + 1 / a) / Real.log T := by
      field_simp [ha.ne', hL.ne']
    rw [← hsum] at hthin
    have hshift : σ - 1 / (a * Real.log T) ∈
        Icc (1 / 2 + A / Real.log T) (1 / 2 + η) :=
      ⟨by linarith, by linarith only [hσ.2, one_div_pos.mpr hq]⟩
    have hm : (σ - 1 / (a * Real.log T) - 1 / 2) * Real.log T ≤
        W * Real.log (Real.log T) := by
      apply le_trans _ hbudget
      exact mul_le_mul_of_nonneg_right (by linarith only [one_div_pos.mpr hq]) hL.le
    have hs : σ - 1 / (a * Real.log T) ≤ 3 / 4 := by
      linarith only [hσ'.2, one_div_pos.mpr hq]
    have hw := densityWindow_le_of_shifted_logExcess hT1 ha (hnear T hT₁ _ ⟨hshift.1, hs⟩ hm)
    have hlog := moving_log_le_power_div hT1.le ha.le hp hσ.2
    have herror : a * E * (Real.log T) ^ 2 ≤
        (a * E / (1 - a * η)) * T ^ (1 - a * (σ - 1 / 2)) * Real.log T := by
      calc
        _ = (a * E * Real.log T) * Real.log T := by ring
        _ ≤ (a * E * Real.log T) * (T ^ (1 - a * (σ - 1 / 2)) / (1 - a * η)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (a * Real.exp 1 * D) *
            (T * Real.log T * Real.exp (-(a * Real.log T) * (σ - 1 / 2))) +
          a * E * (Real.log T) ^ 2 := by
        (convert hw using 1; ring)
      _ ≤ M * T ^ (1 - a * (σ - 1 / 2)) * Real.log T := by
        rw [← selberg_power_kernel_eq_exp T a σ hT0]
        dsimp [M]
        nlinarith only [herror]
      _ ≤ _ := enlarge (le_max_right _ _)


/-- A threshold tested at T is also tested at every relevant earlier height.
The inequality log y ≤ y - 1 is used at y = log T / log S. -/
theorem moving_budget_earlier {S T σ W : ℝ} (hW : 0 ≤ W)
    (hS : 1 ≤ Real.log (Real.log S)) (hS1 : 1 < S) (hST : S ≤ T)
    (h : (σ - 1 / 2) * Real.log T ≤ W * Real.log (Real.log T)) :
    (σ - 1 / 2) * Real.log S ≤ W * Real.log (Real.log S) := by
  have hs := Real.log_pos hS1
  have hle := Real.log_le_log (zero_lt_one.trans hS1) hST
  have ht := hs.trans_le hle
  have hy := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at hy
  have hv : (Real.log (Real.log T) - Real.log (Real.log S) + 1) * Real.log S ≤
      Real.log T := (le_div_iff₀ hs).mp (by linarith only [hy])
  have he : Real.log (Real.log T) * Real.log S ≤ Real.log (Real.log S) * Real.log T := by
    linarith only [hv, mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hle)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_left he hW, mul_le_mul_of_nonneg_right h hs.le]

/-- Freeze the height at T. Dyadic summation only uses smaller heights,
where the admissible range contains the one being estimated. -/
theorem MovingSlopeTwoExcess.count {W : ℝ} (hd : MovingSlopeTwoExcess W)
    (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
      (σ - 1 / 2) * Real.log T ≤ W * Real.log (Real.log T) →
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T := by
  obtain ⟨D, H₀, hD, hH₀, hw⟩ := hd.windows
  obtain ⟨H₂, h₂⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1)
  let H := max H₀ H₂
  have hH₁ : 1 < H := hH₀.trans_le (le_max_left _ _)
  let b := (3 / 4 : ℝ)
  have hb1 : b < 1 := by norm_num [b]
  let r : ℝ := (2 : ℝ) ^ (-(2 * (1 - b)))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    calc
      _ < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hb1])
      _ = 1 := Real.rpow_zero _
  let A : ℝ := (Ncount 0 (2 * H) : ℝ) / Real.log H
  have hA : 0 ≤ A := div_nonneg (Nat.cast_nonneg _) (Real.log_pos hH₁).le
  let K : ℝ := (A + D) / (1 - r)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hK : 0 ≤ K := div_nonneg (add_nonneg hA hD) hden.le
  have heq : K * (1 - r) = A + D := div_mul_cancel₀ _ hden.ne'
  have hAK : A ≤ K := by nlinarith only [heq, mul_nonneg hK hr0, hD]
  have hc : K * r + D ≤ K := by nlinarith only [heq, hA]
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * H)] with T hT
  intro σ hσ hbudget
  change σ ∈ Icc (1 / 2 : ℝ) b at hσ
  have hp : 0 ≤ 2 * (1 - σ) := by linarith only [hσ.2, hb1]
  have hscale : (2 : ℝ) ^ (-(2 * (1 - σ))) ≤ r := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hσ.2]
  let G := fun t => rightInclusiveCount (min t T) σ
  have hmono : Monotone G := fun _ _ hab =>
    rightInclusiveCount_monotone_height σ (min_le_min_right T hab)
  change rightInclusiveCount T σ ≤ _
  conv_lhs => rw [← min_self T]
  apply bound_of_dyadic_power_log G hH₁ hK hp hmono ?_ hscale hc ?_ T (by linarith)
  · unfold G
    rw [min_eq_left hT]
    calc
      rightInclusiveCount (2 * H) σ ≤ (Ncount 0 (2 * H) : ℝ) := rightInclusiveCount_le_count _ _
      _ = A * Real.log H := (div_mul_cancel₀ _ (Real.log_pos hH₁).ne').symm
      _ ≤ K * Real.log H := mul_le_mul_of_nonneg_right hAK (Real.log_pos hH₁).le
  · intro S hS
    let U := min S T
    have hU : 2 * H ≤ U := le_min hS hT
    have hu : H ≤ U := by linarith
    have hut : U ≤ T := min_le_right _ _
    have hus : U ≤ S := min_le_left _ _
    have hU1 := hH₁.trans_le hu
    have hU0 := zero_lt_one.trans hU1
    have hsmall : U / 2 ≤ min (S / 2) T :=
      le_min (by linarith only [hus]) (by linarith only [hU0, hut])
    apply (sub_le_sub_left (rightInclusiveCount_monotone_height σ hsmall)
      (rightInclusiveCount U σ)).trans
    rw [← rightInclusiveWindow_eq_sub (show U / 2 ≤ U by linarith only [hU0])]
    have hB := moving_budget_earlier hW (h₂ U ((le_max_right H₀ H₂).trans hu))
      hU1 hut hbudget
    apply (hw U ((le_max_left H₀ H₂).trans hu) σ hσ hB).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU0.le hus hp) hD)
      (Real.log_le_log hU0 hus) (Real.log_nonneg hU1.le)
      (mul_nonneg hD (Real.rpow_nonneg (hU0.le.trans hus) _))

#print axioms MovingSlopeTwoExcess.count

end RiemannResearch.Analysis.ActualZeroOrdinate
