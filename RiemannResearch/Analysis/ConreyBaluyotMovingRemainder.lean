/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotSharpTwists
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingExcess
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotTwistedMoment
import RiemannResearch.Analysis.ActualMovingAnalyticComparison

/-!
# One signed sharp-block remainder on the moving grid

Source: the user-provided moving-energy handoff. We isolate the signed
remainder over coprime ratios after removing the complete first pole.
The main correction has the requested rate unconditionally. The upper
bound for the remainder remains a separate arithmetic input.
-/
noncomputable section
open Filter Set Complex
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def movingRemainder (T : ℝ) (k : ℕ) : ℝ :=
  sharpRemainder (movingSigma T k) (movingScale T k) T (movingLength T k)

theorem movingMoment_sharp (T : ℝ) (k : ℕ) :
    movingMoment T k =
      sharpBlockMoment (movingSigma T k) (movingScale T k) T (movingLength T k) := by
  unfold movingMoment effectiveCutoffMoment
  rw [show 2 * (T / 2) = T by ring]
  rfl

theorem movingMoment_iff_signed {T : ℝ} (ht : 0 < T) {k : ℕ}
    (hy : 1 < movingScale T k) (hN : 1 ≤ movingLength T k) (E : ℝ) :
    let y := movingScale T k
    let σ := movingSigma T k
    let ε := sharpExponent y (movingLength T k)
    movingMoment T k - T / 2 ≤ E ↔
      (mollifiedSecondMomentOffDiagonal σ y ε σ (T / 2) T).re ≤
        T / 2 - mollifiedSecondMomentDiagonal σ y ε σ (T / 2) T + E := by
  rw [movingMoment_sharp]
  exact sharpBlockMoment_le_iff_offDiagonal _ _ ht hy hN

theorem movingMoment_two_terms {T : ℝ} (ht : 0 < T) {k : ℕ}
    (hy : 1 < movingScale T k) (hN : 1 ≤ movingLength T k) :
    movingMoment T k = movingFirstPole T k + movingRemainder T k := by
  rw [movingMoment_sharp]
  exact sharpBlockMoment_decomposition _ ht hy hN

theorem movingEnergy_signed_identity {T : ℝ} (ht : 0 < T) {k : ℕ}
    (hy : 1 < movingScale T k) (hN : 1 ≤ movingLength T k) :
    movingEnergy T k = (movingFirstPole T k - T / 2) + movingRemainder T k -
      2 * (∫ t in T / 2..T, movingProduct T k t - 1).re := by
  linarith only [movingMoment_center ht k,movingMoment_two_terms ht hy hN]

/-- The real part of the error has the lower bound for free, including
the equal-index fraction. The upper bound is the remaining direction. -/
theorem moving_remainder_comparison {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
        |movingEnergy T k - movingRemainder T k| ≤ C * T * Real.exp (-2 * (k : ℝ)) ∧
        -(C * T * Real.exp (-2 * (k : ℝ))) ≤ movingRemainder T k := by
  obtain ⟨C,hC,h⟩ := moving_energy_comparison hB
  refine ⟨C + (4 * Real.exp 2 + 4), by positivity, ?_⟩
  filter_upwards [h, movingLength_bounds hB, moving_firstPole_bound hB,
    eventually_gt_atTop (1 : ℝ)] with T hlin hlen hp ht
  intro k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  obtain ⟨hy,hN,_,_⟩ := hlen k hk hb
  have hy1 : 1 < movingScale T k := by linarith only [hy]
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hlow : T / 2 ≤ movingFirstPole T k :=
    le_mul_of_one_le_right (by positivity) (firstPoleFactor_lower hσ (zero_lt_one.trans hy1) hN)
  have he := movingMoment_two_terms ht0 hy1 hN
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hlin k hk hb)
  have hn : 0 ≤ movingEnergy T k := intervalIntegral.integral_nonneg (by linarith : T / 2 ≤ T)
    (fun _ _ => sq_nonneg _)
  have hex := hp k hk hb
  rw [abs_le]
  exact ⟨⟨by linarith only [h₂,he,hlow,hex],by linarith only [h₁,he,hex]⟩,
    by linarith only [hn,h₁,he,hex]⟩

def MovingRemainderUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingRemainder T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_energy_iff_remainder {B : ℝ} (hB : 0 < B) :
    MovingEnergyUpper B ↔ MovingRemainderUpper B := by
  obtain ⟨C,hC,h⟩ := moving_remainder_comparison hB
  obtain ⟨U,hU⟩ := eventually_atTop.mp h
  constructor
  · rintro ⟨K,H,hK,he⟩
    refine ⟨K+C,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (abs_le.mp (hU T ((le_max_right _ _).trans ht) k hk hb).1).1
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]
  · rintro ⟨K,H,hK,he⟩
    refine ⟨K+C,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    have hr := (abs_le.mp (hU T ((le_max_right _ _).trans ht) k hk hb).1).2
    linarith only [hr,he T ((le_max_left _ _).trans ht) hd k hk hb]

/-- Logarithmic savings after subtracting the first pole. -/
def MovingRemainderLogUpper (B A : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingRemainder T k ≤ K * T / Real.log T ^ A

theorem moving_log_slack {T B A : ℝ} (ht : 1 < T) {k : ℕ}
    (hb : (k : ℝ) ≤ B * Real.log (Real.log T)) :
    T / Real.log T ^ A ≤ T * Real.exp (-2 * (k : ℝ)) *
      Real.log T ^ (2 * B - A) := by
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [Real.rpow_def_of_pos hl,Real.rpow_def_of_pos hl,div_eq_mul_inv,
    ← Real.exp_neg,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ht0.le
  exact Real.exp_le_exp.mpr (by linarith only [hb])

theorem MovingRemainderLogUpper.energy {B A : ℝ} (hB : 0 < B) (hA : 2 * B ≤ A)
    (h : MovingRemainderLogUpper B A) : MovingEnergyUpper B := by
  apply (moving_energy_iff_remainder hB).mpr
  obtain ⟨K,H,hK,hr⟩ := h
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨K,max H U,hK,?_⟩
  intro T ht hd k hk hb
  obtain ⟨ht1,hl⟩ := hU T ((le_max_right _ _).trans ht)
  have ht0 := zero_lt_one.trans ht1
  have hsl := (moving_log_slack (A := A) ht1 hb).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith only [hA])))
  apply (hr T ((le_max_left _ _).trans ht) hd k hk hb).trans
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsl hK

/-- Conditional on a one-sided T/log T estimate for the explicit signed sum. -/
theorem rational_FMZ_of_sharp_remainder (hr : MovingRemainderLogUpper (3 / 7) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q :=
  rational_FMZ_of_moving_energy (hr.energy (by norm_num) (by norm_num))

theorem moving_75_14_of_sharp_remainder (hr : MovingRemainderLogUpper (75 / 14) (75 / 7)) :
    MovingSlopeTwoExcess (75 / 14) :=
  moving_75_14_of_energy (hr.energy (by norm_num) (by norm_num))

end RiemannResearch.Analysis.ConreyBaluyot
