/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreySlopeTwoBandCertificate

/-!
# A closed coefficient-one window at the optimized Conrey strike

The only analytic premise in the count theorem is the fixed-strike consequence
of Conrey's shifted moment (§5, https://doi.org/10.1515/crll.1989.399.1).
The uniformity in the strike interval and analytic multiplicity are inherited
from the finite-height reflection and stop-loss inequality.
-/

noncomputable section
open Filter Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

namespace ClosedSlopeTwo

/-- A rational certificate for an exponential at arguments of size at most four.
The scale reduction multiplies four copies of the same enclosed exponential. -/
theorem exp_four_bounds {x l u L U : ℝ} (ht : |x / 4| ≤ 1) (hl : 0 ≤ l)
    (hlo : l ≤ (∑ i ∈ Finset.range 32, (x / 4) ^ i / i.factorial) -
      |x / 4| ^ 32 * (33 / ((32 : ℕ).factorial * (32 : ℝ))))
    (hhi : (∑ i ∈ Finset.range 32, (x / 4) ^ i / i.factorial) +
      |x / 4| ^ 32 * (33 / ((32 : ℕ).factorial * (32 : ℝ))) ≤ u)
    (hL : L ≤ l ^ (4 : ℕ)) (hU : u ^ (4 : ℕ) ≤ U) :
    L ≤ Real.exp x ∧ Real.exp x ≤ U := by
  have h := abs_le.mp (Real.exp_bound ht (n := 32) (by decide))
  have hx : Real.exp x = Real.exp (x / 4) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num <;> ring
  rw [hx]
  exact ⟨hL.trans (pow_le_pow_left₀ hl (by linarith only [h.1, hlo]) _),
    (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h.2, hhi]) _).trans hU⟩

end ClosedSlopeTwo


set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialEight :
    0.4668179702454574342144958 ≤ Real.exp (-(8 / 7) * 0.66658889731080942816) ∧
    Real.exp (-(8 / 7) * 0.66658889731080942816) ≤ 0.4668179702454574342144959 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.826583803960187866859971464)
    (u := 0.826583803960187866859971465)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialTwentyTwo :
    0.1230710217972670072557354 ≤ Real.exp (-(22 / 7) * 0.66658889731080942816) ∧
    Real.exp (-(22 / 7) * 0.66658889731080942816) ≤ 0.1230710217972670072557355 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.592296207150139365313605686)
    (u := 0.592296207150139365313605687)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialProfile :
    1.6447084283887791634829498 ≤ Real.exp (0.4975631213271239231186) ∧
    Real.exp (0.4975631213271239231186) ≤ 1.6447084283887791634829499 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 1.132458326982742981565215543)
    (u := 1.132458326982742981565215544)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialConreyEdge :
    0.0445259388853103231595369 ≤ Real.exp (-(2 * 1.55584168166444711)) ∧
    Real.exp (-(2 * 1.55584168166444711)) ≤ 0.0445259388853103231595370 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.459360101875567364402849369)
    (u := 0.459360101875567364402849370)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialLow :
    0.0969719678644050628099066 ≤ Real.exp (-(2 * (7 / 6))) ∧
    Real.exp (-(2 * (7 / 6))) ≤ 0.0969719678644050628099067 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.558035145770047071333504152)
    (u := 0.558035145770047071333504153)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem optimized_profile_lt :
    conreyStopLossProfile 0.66658889731080942816 < 0.4975631213271239231186 := by
  have hz := exponentialEight.2
  have hy := exponentialTwentyTwo.1
  have he := exponentialProfile.1
  have hd : 0 < 1 - Real.exp (-(8 / 7) * 0.66658889731080942816) := by linarith
  have hb : Real.exp (-(22 / 7) * 0.66658889731080942816) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [conreyStopLossProfile, if_neg (by norm_num : (0.66658889731080942816 : ℝ) ≠ 0)]
  apply (Real.log_lt_iff_lt_exp (div_pos (sub_pos.mpr hb) hd)).mpr
  apply (div_lt_iff₀ hd).mpr
  have hp := mul_le_mul he (sub_le_sub_left hz 1)
    (by norm_num : (0 : ℝ) ≤ 1 - 0.4668179702454574342144959) (Real.exp_pos _).le
  linarith only [hp, hy]

/-- One height threshold works for both endpoints and every intermediate cut. -/
theorem ConreyStopLossHypothesis.eventually_unit_slopeTwo_sharp_window
    (hF : ConreyStopLossHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) 1.55584168166444711,
      rightInclusiveCount T (1 / 2 + y / Real.log T) ≤
        T * Real.log T * Real.exp (-(2 * y)) := by
  apply hF.eventually_unit_slopeTwo (v := 0.66658889731080942816) (Y := 7 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  · have hp : 1 / (2 * Real.pi) < 1 / 6 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      linarith only [Real.pi_gt_three]
    linarith only [hp, exponentialLow.1]
  · apply optimized_profile_lt.trans
    calc
      _ < 4 * 3.14159265358979323846 *
          ((1.55584168166444711 - 0.66658889731080942816) * 0.0445259388853103231595369) := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num))
        (mul_le_mul_of_nonneg_left exponentialConreyEdge.1 (by norm_num))
        (by norm_num) (by positivity)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ConreyStopLossHypothesis.eventually_unit_slopeTwo_sharp_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConreyStopLossHypothesis.eventually_unit_slopeTwo_sharp_window

end RiemannResearch.Analysis.ActualZeroOrdinate
