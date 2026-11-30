/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ConreyHorizontalStopLoss
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.InclusiveCriticalLineDensity
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional inclusive counts from a fixed Conrey stop-loss strike

The equality counts threshold ties on both sides and keeps multiplicities.
The coefficient-one slope-two deduction uses a single fixed-strike hypothesis and
scalar endpoint inequalities. See `RiemannResearch/RH/ConreyUnitSlopeTwoMicroscopicWindow.md`
for the analytic derivation from Conrey's shifted moment (Section 5,
https://doi.org/10.1515/crll.1989.399.1) and the numerical certificates. -/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- At a positive strike the two closed directional tails are disjoint. -/
theorem microscopicClosedTail_eq_twice_rightInclusive {T y : ℝ} (hT : 1 < T) (hy : 0 < y) :
    microscopicClosedTail T y =
      (2 * rightInclusiveCount T (1 / 2 + y / Real.log T)) / (Ncount 0 T : ℝ) := by
  let d := y / Real.log T
  have hL := Real.log_pos hT
  have hd : 0 < d := div_pos hy hL
  let f : ℂ → ℝ := fun ρ => if 1 / 2 + d ≤ ρ.re then 1 else 0
  have hi (ρ : ℂ) :
      (if y ≤ |ρ.re - 1 / 2| * Real.log T then (1 : ℝ) else 0) =
        f ρ + f (reflect ρ) := by
    have ht : y ≤ |ρ.re - 1 / 2| * Real.log T ↔ d ≤ |ρ.re - 1 / 2| :=
      (div_le_iff₀ hL).symm
    simp only [ht, f, reflect_re]
    rcases le_total (0 : ℝ) (ρ.re - 1 / 2) with hp | hn
    · rw [abs_of_nonneg hp]
      have hneg : ¬ 1 / 2 + d ≤ 1 - ρ.re := by linarith
      have he : d ≤ ρ.re - 1 / 2 ↔ 1 / 2 + d ≤ ρ.re := by
        constructor <;> intro h <;> linarith
      simp only [if_neg hneg, he, add_zero]
    · rw [abs_of_nonpos hn]
      have hneg : ¬ 1 / 2 + d ≤ ρ.re := by linarith
      have he : d ≤ -(ρ.re - 1 / 2) ↔ 1 / 2 + d ≤ 1 - ρ.re := by
        constructor <;> intro h <;> linarith
      simp only [if_neg hneg, he, zero_add]
  unfold microscopicClosedTail
  congr 1
  calc
    _ = realSum T (fun ρ => if y ≤ |ρ.re - 1 / 2| * Real.log T then (1 : ℝ) else 0) :=
      (realSum_eq_copies T _).symm
    _ = realSum T (fun ρ => f ρ + f (reflect ρ)) := by simp_rw [hi]
    _ = 2 * realSum T f := by rw [realSum_add, realSum_reflect]; ring
    _ = _ := rfl

/-- A finite-height Markov inequality for the actual inclusive right count. -/
theorem rightInclusive_mul_strike_gap_le_excess {T y : ℝ} (hT : 1 < T) (hy : 0 < y) (v : ℝ) :
    (y - v) * (2 * rightInclusiveCount T (1 / 2 + y / Real.log T)) ≤
      microscopicExcess T v * (Ncount 0 T : ℝ) := by
  have h := microscopicClosedTail_le_excess T y (y - v)
  rw [microscopicClosedTail_eq_twice_rightInclusive hT hy, ← mul_div_assoc,
    show y - (y - v) = v by ring] at h
  by_cases hn : (Ncount 0 T : ℝ) = 0
  · have hr := rightInclusiveCount_le_count T (1 / 2 + y / Real.log T)
    rw [hn] at hr
    have hz := le_antisymm hr (rightInclusiveCount_nonneg _ _)
    rw [hz, hn]
    simp only [mul_zero, le_refl]
  · exact (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn))).1 h

/-- Once the strike gap is at least one half, the endpoint gives the least
value of the translated slope-two exponential majorant. -/
theorem strike_gap_exp_antitone {v y A : ℝ} (hgap : 1 / 2 ≤ y - v) (hyA : y ≤ A) :
    (A - v) * Real.exp (-(2 * A)) ≤ (y - v) * Real.exp (-(2 * y)) := by
  have h : A - v ≤ (y - v) * Real.exp (2 * (A - y)) := calc
    A - v ≤ (y - v) * (2 * (A - y) + 1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr hyA)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have hn := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(2 * A))).le
  simpa only [mul_assoc, ← Real.exp_add, show 2 * (A - y) + -(2 * A) = -(2 * y) by ring] using hn

/-- A fixed-strike upper limit with strict scalar margins yields one common
height for all inclusive counts in the closed microscopic band. -/
theorem eventually_unit_slopeTwo_of_fixed_strike {v Y A F : ℝ}
    (hYA : Y ≤ A) (hgap : 1 / 2 ≤ Y - v)
    (hlow : 1 / (2 * Real.pi) < 2 * Real.exp (-(2 * Y)))
    (hhigh : F < 4 * Real.pi * ((A - v) * Real.exp (-(2 * A))))
    (hstrike : ∀ B : ℝ, F < B → ∀ᶠ T : ℝ in atTop, microscopicExcess T v ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ Set.Icc (0 : ℝ) A,
      rightInclusiveCount T (1 / 2 + y / Real.log T) ≤ T * Real.log T * Real.exp (-(2 * y)) := by
  let K := (A - v) * Real.exp (-(2 * A))
  have hK : 0 < K := mul_pos (by linarith) (Real.exp_pos _)
  have hmax : max F 0 < 4 * Real.pi * K := max_lt hhigh (by positivity)
  obtain ⟨B, hFB, hBK⟩ := exists_between hmax
  have hB := (le_max_right F 0).trans_lt hFB
  have hq : 1 / (2 * Real.pi) < 2 * K / B := by
    apply (lt_div_iff₀ hB).2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    nlinarith only [hBK]
  have hcentral : 1 / (2 * Real.pi) < (1 : ℝ) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_le_log_of_lt hcentral,
    eventually_count_le_log_of_lt hlow, eventually_count_le_log_of_lt hq,
    hstrike B ((le_max_left F 0).trans_lt hFB)] with T hT hN₀ hN₁ hN₂ hE y hy
  have hTL : 0 ≤ T * Real.log T := mul_nonneg (by linarith) (Real.log_nonneg hT.le)
  rcases eq_or_lt_of_le hy.1 with rfl | hyp
  · simpa using (rightInclusiveCount_le_count T (1 / 2)).trans (by simpa using hN₀)
  by_cases hband : y ≤ Y
  · have hab := twice_inclusive_count_le_off_line
      (show (1 / 2 : ℝ) < 1 / 2 + y / Real.log T by
        linarith only [div_pos hyp (Real.log_pos hT)]) T
    have hexp : Real.exp (-(2 * Y)) ≤ Real.exp (-(2 * y)) := Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_left hexp hTL
    nlinarith only [hab, rightBoundaryCount_nonneg T (1 / 2), hN₁, hm]
  · have hg : 0 < y - v := by linarith only [hgap, not_le.mp hband]
    have hk := rightInclusive_mul_strike_gap_le_excess hT hyp v
    have he := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (Ncount 0 T))
    have hn := mul_le_mul_of_nonneg_right hN₂ hB.le
    have hnum : (2 * K / B * T * Real.log T) * B = 2 * K * (T * Real.log T) := by
      field_simp
    rw [hnum] at hn
    have hs := strike_gap_exp_antitone
      (by linarith only [hgap, not_le.mp hband] : 1 / 2 ≤ y - v) hy.2
    have hx := mul_le_mul_of_nonneg_right hs hTL
    apply le_of_mul_le_mul_left (a := 2 * (y - v)) _ (by linarith)
    nlinarith only [hk, he, hn, hx]

/-- The optimized Conrey stop-loss input supplies the fixed-strike hypothesis. -/
theorem ConreyStopLossHypothesis.eventually_unit_slopeTwo {v Y A : ℝ}
    (h : ConreyStopLossHypothesis) (hv : 0 ≤ v)
    (hYA : Y ≤ A) (hgap : 1 / 2 ≤ Y - v)
    (hlow : 1 / (2 * Real.pi) < 2 * Real.exp (-(2 * Y)))
    (hhigh : conreyStopLossProfile v < 4 * Real.pi * ((A - v) * Real.exp (-(2 * A)))) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ Set.Icc (0 : ℝ) A,
      rightInclusiveCount T (1 / 2 + y / Real.log T) ≤ T * Real.log T * Real.exp (-(2 * y)) :=
  eventually_unit_slopeTwo_of_fixed_strike hYA hgap hlow hhigh (h v hv)

end RiemannResearch.Analysis.ActualZeroOrdinate
