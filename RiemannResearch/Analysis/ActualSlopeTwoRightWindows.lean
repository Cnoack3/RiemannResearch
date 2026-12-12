/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-strip summation at the endpoint

Source: user-provided request for a separate endpoint argument.
Write p = 2(1-σ). A right-strip increment can retain a logarithm with
coefficient p and an additional constant term. Keeping the difference
of consecutive logarithms pays for the constant even at p = 0.
This gives a sufficient condition, with no assertion of a provider.
-/

noncomputable section
open Filter Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A separate dyadic input on the right. The coefficient of the logarithm
vanishes at the boundary. -/
def SlopeTwoRightWindows (b : ℝ) : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc b 1,
    rightInclusiveWindow (T / 2) T σ ≤
      D * T ^ (2 * (1 - σ)) * (1 + 2 * (1 - σ) * Real.log T)

/-- The term from the difference of consecutive logarithms survives at p = 0. -/
theorem dyadic_power_log_increment {T : ℝ} (hT : 0 < T) (p : ℝ) :
    T ^ p * Real.log T - (T / 2) ^ p * Real.log (T / 2) =
      (T / 2) ^ p * (((2 : ℝ) ^ p - 1) * Real.log T + Real.log 2) := by
  have he : (T / 2) ^ p * (2 : ℝ) ^ p = T ^ p := by
    rw [← Real.mul_rpow (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  rw [Real.log_div hT.ne' (by norm_num), ← he]
  ring

theorem dyadic_power_log_increment_lower {T p : ℝ} (hT : 1 ≤ T)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    T ^ p * (1 + p * Real.log T) ≤
      (2 / Real.log 2) * (T ^ p * Real.log T - (T / 2) ^ p * Real.log (T / 2)) := by
  have ht := zero_lt_one.trans_le hT
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlog := Real.log_nonneg hT
  have hs : (2 : ℝ) ^ p ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp.2).trans_eq
      (Real.rpow_one _)
  have he : Real.log 2 * p ≤ (2 : ℝ) ^ p - 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [Real.add_one_le_exp (Real.log 2 * p)]
  rw [dyadic_power_log_increment ht]
  have htwo : T ^ p ≤ 2 * (T / 2) ^ p := by
    rw [show T ^ p = (2 : ℝ) ^ p * (T / 2) ^ p by
      rw [← Real.mul_rpow (by norm_num) (by positivity), show 2 * (T / 2) = T by ring]]
    exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (by positivity) _)
  have h0 : 0 ≤ 1 + p * Real.log T := add_nonneg zero_le_one (mul_nonneg hp.1 hlog)
  apply (mul_le_mul_of_nonneg_right htwo h0).trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hlog)
    (show 0 ≤ (T / 2) ^ p by positivity)]

/-- Summation with a finite head. The same constant works uniformly for
every p in [0,1], including arbitrarily small positive powers. -/
theorem SlopeTwoRightWindows.count {b : ℝ} (hr : SlopeTwoRightWindows b)
    (hb : 1 / 2 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T := by
  obtain ⟨D, H, hD, hH, hw⟩ := hr
  let K := D * (2 / Real.log 2)
  let A := (Ncount 0 (2 * H) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg hD (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hH0 := zero_lt_one.trans hH
  refine ⟨A + K, add_nonneg hA hK, ?_⟩
  filter_upwards [eventually_ge_atTop H, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL
  intro σ hσ
  let p := 2 * (1 - σ)
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    dsimp [p]
    constructor <;> linarith only [hb, hσ.1, hσ.2]
  have hstep (U : ℝ) (hU : 2 * H ≤ U) :
      rightInclusiveCount U σ - rightInclusiveCount (U / 2) σ ≤
        K * (U ^ p * Real.log U - (U / 2) ^ p * Real.log (U / 2)) := by
    rw [← rightInclusiveWindow_eq_sub (by linarith : U / 2 ≤ U)]
    apply (hw U hU σ hσ).trans
    simpa only [K, p, mul_assoc] using mul_le_mul_of_nonneg_left
      (dyadic_power_log_increment_lower (T := U) (by linarith) hp) hD
  have hbound (n : ℕ) : ∀ U : ℝ, H ≤ U → U ≤ 2 ^ n * (2 * H) →
      rightInclusiveCount U σ ≤ A + K * (U ^ p * Real.log U) := by
    induction n with
    | zero =>
      intro U hU hn
      simp only [pow_zero, one_mul] at hn
      have hhead : rightInclusiveCount U σ ≤ A :=
        (rightInclusiveCount_monotone_height σ hn).trans (rightInclusiveCount_le_count _ _)
      exact hhead.trans (le_add_of_nonneg_right (mul_nonneg hK
        (mul_nonneg (Real.rpow_nonneg (hH0.le.trans hU) _) (Real.log_nonneg (hH.le.trans hU)))))
    | succ n ih =>
      intro U hU hn
      by_cases hsmall : U ≤ 2 * H
      · exact ih U hU (hsmall.trans (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by norm_num))))
      rw [pow_succ] at hn
      have hh := ih (U / 2) (by linarith) (by linarith only [hn])
      linarith only [hh, hstep U (le_of_not_ge hsmall)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (2 * H)) (by norm_num : (1 : ℝ) < 2)
  apply (hbound n T hT ((div_lt_iff₀ (by positivity : 0 < 2 * H)).mp hn).le).trans
  have hpay := le_mul_of_one_le_right hA
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hH.le.trans hT) hp.1) hL)
  change A + K * (T ^ p * Real.log T) ≤ (A + K) * T ^ p * Real.log T
  linarith only [hpay]

/-- The endpoint uses two different estimates. The compact detector
sums geometrically. The right-strip count uses the logarithmic increment. -/
theorem uniformSelbergDensity_two_of_detector_right_windows {b : ℝ}
    (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hdet : SlopeTwoDetectorExcess b) (hr : SlopeTwoRightWindows b) :
    UniformSelbergDensity 2 := by
  obtain ⟨D, hD, hd⟩ := compact_oneLog_of_compact_dyadic hb1 (hdet.windows hb1)
  obtain ⟨F, _, hf⟩ := hr.count hb
  have h : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T (max D F) 2 := by
    filter_upwards [hd, hf, eventually_gt_atTop (1 : ℝ)] with T hnear hfar hT
    intro σ hσ
    rw [show 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) by ring]
    have hp := Real.rpow_nonneg (zero_lt_one.trans hT).le (2 * (1 - σ))
    have hl := (Real.log_pos hT).le
    rcases le_total σ b with hs | hs
    · exact (hnear σ ⟨hσ.1, hs⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D F) hp) hl)
    · exact (hfar σ ⟨hs, hσ.2⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right D F) hp) hl)
  obtain ⟨H, hH⟩ := eventually_atTop.1 h
  exact ⟨max D F, max 2 H, hD.trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
    fun T hT => hH T ((le_max_right _ _).trans hT)⟩

#print axioms uniformSelbergDensity_two_of_detector_right_windows

end RiemannResearch.Analysis.ActualZeroOrdinate
