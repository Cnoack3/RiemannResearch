/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreySharpClosedWindow
import Mathlib.Analysis.Convex.Deriv

/-!
# Sharpness of the closed-window deductions under their scalar inputs

A two-atom law with mass p at A and mass 1-p at zero has positive-strike
stop loss p (A-v)₊. Every strike constraint in Conrey's profile is checked
for the law below. This tests the information of the scalar inputs alone.
-/

noncomputable section
open Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate
namespace ClosedSlopeTwo

private def decay (a x : ℝ) : ℝ := Real.exp (-a * x)
private def logFactor (a x : ℝ) : ℝ := Real.log (1 - decay a x)
private def factorSlope (a x : ℝ) : ℝ := a * decay a x / (1 - decay a x)
private def factorCurvature (a x : ℝ) : ℝ := a ^ 2 * decay a x / (1 - decay a x) ^ 2
private def profile (x : ℝ) := logFactor (22 / 7) x - logFactor (8 / 7) x
private def profileSlope (x : ℝ) := factorSlope (22 / 7) x - factorSlope (8 / 7) x
private def curvature (x : ℝ) := factorCurvature (8 / 7) x - factorCurvature (22 / 7) x

private theorem decay_lt_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : decay a x < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hx)

private theorem profile_eq {x : ℝ} (hx : 0 < x) : conreyStopLossProfile x = profile x := by
  rw [conreyStopLossProfile, if_neg hx.ne']
  change Real.log ((1 - decay (22 / 7) x) / (1 - decay (8 / 7) x)) = _
  exact Real.log_div
    (sub_pos.mpr (decay_lt_one (by norm_num : 0 < (22 / 7 : ℝ)) hx)).ne'
    (sub_pos.mpr (decay_lt_one (by norm_num : 0 < (8 / 7 : ℝ)) hx)).ne'

private theorem factor_derivatives {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (logFactor a) (factorSlope a x) x ∧
      HasDerivAt (factorSlope a) (-factorCurvature a x) x := by
  have h : HasDerivAt (decay a) (-a * decay a x) x := by
    change HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-a)).exp)
  have hh : HasDerivAt (fun t => 1 - decay a t) (a * decay a x) x := by
    exact ((hasDerivAt_const x (1 : ℝ)).sub h).congr_deriv (by ring)
  have hn := (sub_pos.mpr (decay_lt_one ha hx)).ne'
  constructor
  · exact hh.log hn
  · apply ((h.const_mul a).div hh hn).congr_deriv
    dsimp only [factorCurvature]
    field_simp [hn] <;> ring

private theorem profile_derivatives {x : ℝ} (hx : 0 < x) :
    HasDerivAt profile (profileSlope x) x ∧ HasDerivAt profileSlope (curvature x) x := by
  have ha := factor_derivatives (by norm_num : 0 < (8 / 7 : ℝ)) hx
  have hb := factor_derivatives (by norm_num : 0 < (22 / 7 : ℝ)) hx
  exact ⟨hb.1.sub ha.1, (hb.2.sub ha.2).congr_deriv (by dsimp only [curvature]; ring)⟩

private theorem curvature_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ curvature x := by
  let u := Real.exp (-x / 7)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hx])
  have hd8 : 0 < 1 - u ^ 8 := sub_pos.mpr (pow_lt_one₀ hu.le hu1 (by decide))
  have hd22 : 0 < 1 - u ^ 22 := sub_pos.mpr (pow_lt_one₀ hu.le hu1 (by decide))
  have h8 : decay (8 / 7) x = u ^ 8 := by
    dsimp [decay, u]; rw [← Real.exp_nat_mul]; congr 1; norm_num <;> ring
  have h22 : decay (22 / 7) x = u ^ 22 := by
    dsimp [decay, u]; rw [← Real.exp_nat_mul]; congr 1; norm_num <;> ring
  have hpoly : 0 ≤ 8 * (1 - u ^ 22) - 22 * u ^ 7 * (1 - u ^ 8) := by
    let Q := 8 + 24 * u + 48 * u ^ 2 + 80 * u ^ 3 + 120 * u ^ 4 +
        168 * u ^ 5 + 224 * u ^ 6 + 266 * u ^ 7 + 294 * u ^ 8 + 308 * u ^ 9 +
        308 * u ^ 10 + 294 * u ^ 11 + 266 * u ^ 12 + 224 * u ^ 13 + 168 * u ^ 14 +
        120 * u ^ 15 + 80 * u ^ 16 + 48 * u ^ 17 + 24 * u ^ 18 + 8 * u ^ 19
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    calc
      _ ≤ (1 - u) ^ 3 * Q := mul_nonneg (pow_nonneg (sub_nonneg.mpr hu1.le) 3) hQ
      _ = _ := by dsimp only [Q]; ring
  have hhalf : (22 / 7) * u ^ 11 / (1 - u ^ 22) ≤ (8 / 7) * u ^ 4 / (1 - u ^ 8) := by
    apply (div_le_div_iff₀ hd22 hd8).mpr
    nlinarith only [mul_nonneg (pow_nonneg hu.le 4) hpoly]
  have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) hd22.le) hhalf 2
  dsimp only [curvature, factorCurvature]
  rw [h8, h22]
  apply sub_nonneg.mpr
  simp only [div_pow, mul_pow, ← pow_mul] at hsq
  simpa only [div_pow] using hsq

private theorem convex_profile : ConvexOn ℝ (Ioi 0) profile := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := profileSlope) (f'' := curvature) (convex_Ioi _)
  · exact fun x hx => (profile_derivatives hx).1.continuousAt.continuousWithinAt
  · intro x hx
    exact (profile_derivatives (interior_subset hx)).1.hasDerivWithinAt
  · intro x hx
    exact (profile_derivatives (interior_subset hx)).2.hasDerivWithinAt
  · intro x hx
    exact curvature_nonneg (interior_subset hx)

/-- Every positive strike has a global supporting tangent on the positive half-line. -/
private theorem profile_tangent {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    profile r + profileSlope r * (v - r) ≤ profile v := by
  rcases lt_trichotomy r v with h | he | h
  · have hs := convex_profile.le_slope_of_hasDerivAt hr hv h (profile_derivatives hr).1
    rw [slope_def_field] at hs
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hs]
  · subst v; simp
  · have hs := convex_profile.slope_le_of_hasDerivAt hv hr h (profile_derivatives hr).1
    rw [slope_def_field] at hs
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

private theorem profile_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ conreyStopLossProfile v := by
  rw [conreyStopLossProfile, if_neg hv.ne']
  apply Real.log_nonneg
  apply (le_div_iff₀ (sub_pos.mpr (decay_lt_one (by norm_num : 0 < (8 / 7 : ℝ)) hv))).mpr
  have h := Real.exp_le_exp.mpr (show -(22 / 7) * v ≤ -(8 / 7) * v by linarith only [hv])
  dsimp only [decay]
  linarith only [h]

private theorem atom_of_tangent_certificate {A p r f l u : ℝ} (hr : 0 < r) (hrA : r ≤ A)
    (hf : f ≤ conreyStopLossProfile r) (hl : l ≤ profileSlope r) (hu : profileSlope r ≤ u)
    (hleft : p * A ≤ f - u * r) (hright : 0 ≤ f + l * (A - r))
    (hzero : p * A ≤ Real.log (11 / 4)) : ∀ v : ℝ, 0 ≤ v →
      p * max (A - v) 0 ≤ conreyStopLossProfile v := by
  intro v hv
  rcases eq_or_lt_of_le hv with rfl | hv
  · simpa [conreyStopLossProfile, max_eq_left ((le_of_lt hr).trans hrA)] using hzero
  by_cases hA : v ≤ A
  · rw [max_eq_left (sub_nonneg.mpr hA), profile_eq hv]
    apply le_trans _ (profile_tangent hr hv)
    rw [profile_eq hr] at hf
    by_cases hd : 0 ≤ profileSlope r + p
    · nlinarith only [hleft, hf, mul_le_mul_of_nonneg_right hu hr.le,
        mul_nonneg hd hv.le]
    · nlinarith only [hright, hf, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hrA),
        mul_nonneg (neg_nonneg.mpr (le_of_not_ge hd)) (sub_nonneg.mpr hA)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hA)), mul_zero]
    exact profile_nonneg hv

private theorem slope_enclosure {z a l u : ℝ} (ha : 0 ≤ a) (hl : l ≤ z) (hu : z ≤ u)
    (h1 : u < 1) : a * l / (1 - l) ≤ a * z / (1 - z) ∧ a * z / (1 - z) ≤ a * u / (1 - u) := by
  have step {q w : ℝ} (h : q ≤ w) (hw : w < 1) :
      a * q / (1 - q) ≤ a * w / (1 - w) := by
    apply (div_le_div_iff₀ (sub_pos.mpr (h.trans_lt hw)) (sub_pos.mpr hw)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h ha]
  exact ⟨step hl (hu.trans_lt h1), step hu h1⟩

private theorem profile_lower_of_boxes {r a z q : ℝ} (hr : 0 < r)
    (ha : a ≤ decay (8 / 7) r) (hz : decay (22 / 7) r ≤ z)
    (hq : Real.exp q * (1 - a) ≤ 1 - z) :
    q ≤ conreyStopLossProfile r := by
  rw [conreyStopLossProfile, if_neg hr.ne']
  have hd := sub_pos.mpr (decay_lt_one (by norm_num : 0 < (8 / 7 : ℝ)) hr)
  have hb := sub_pos.mpr (decay_lt_one (by norm_num : 0 < (22 / 7 : ℝ)) hr)
  apply Real.exp_le_exp.mp
  change Real.exp q ≤ Real.exp (Real.log ((1 - decay (22 / 7) r) / (1 - decay (8 / 7) r)))
  rw [Real.exp_log (div_pos hb hd)]
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ha 1) (Real.exp_pos _).le).trans
    (hq.trans (sub_le_sub_left hz 1))

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem strikeEight :
    0.4668179702454574298450796 ≤ Real.exp (-(8 / 7) * 0.66658889731080943635) ∧
    Real.exp (-(8 / 7) * 0.66658889731080943635) ≤ 0.4668179702454574298450797 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.826583803960187864925765363)
    (u := 0.826583803960187864925765364)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem strikeTwentyTwo :
    0.1230710217972670040878873 ≤ Real.exp (-(22 / 7) * 0.66658889731080943635) ∧
    Real.exp (-(22 / 7) * 0.66658889731080943635) ≤ 0.1230710217972670040878874 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.592296207150139361502179593)
    (u := 0.592296207150139361502179594)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem strikeLogFloor :
    1.6447084283887791559459090 ≤ Real.exp (0.4975631213271239185360) ∧
    Real.exp (0.4975631213271239185360) ≤ 1.6447084283887791559459091 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 1.132458326982742980267814661)
    (u := 1.132458326982742980267814662)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem cutFactor :
    0.0445259388853103222690181 ≤ Real.exp (-(2 * 1.55584168166444712)) ∧
    Real.exp (-(2 * 1.55584168166444712)) ≤ 0.0445259388853103222690182 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.459360101875567362106048860)
    (u := 0.459360101875567362106048861)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem unitEight :
    0.3189065573239704164472718 ≤ Real.exp (-(8 / 7) * 1) ∧
    Real.exp (-(8 / 7) * 1) ≤ 0.3189065573239704164472719 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.751477293075285947799057917)
    (u := 0.751477293075285947799057918)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem unitTwentyTwo :
    0.0431593092614525979845920 ≤ Real.exp (-(22 / 7) * 1) ∧
    Real.exp (-(22 / 7) * 1) ≤ 0.0431593092614525979845921 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 0.455794018328017158656759060)
    (u := 0.455794018328017158656759061)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem unitLogFloor :
    1.4035433452127260808620979 ≤ Real.exp (0.339) ∧
    Real.exp (0.339) ≤ 1.4035433452127260808620980 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 1.088444921451297406746510138)
    (u := 1.088444921451297406746510139)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- An actual two-atom probability law obeys all Conrey profile inequalities
but its survival mass at this strike exceeds the unit slope-two budget. -/
theorem conrey_window_obstruction :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 4 * Real.pi * Real.exp (-(2 * 1.55584168166444712)) < p ∧
      ∀ v : ℝ, 0 ≤ v → p * max (1.55584168166444712 - v) 0 ≤ conreyStopLossProfile v := by
  refine ⟨0.559529449985116064, by norm_num, by norm_num, ?_, ?_⟩
  · have h := mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num : 0 ≤ (4 : ℝ)))
      cutFactor.2 (Real.exp_pos _).le (by norm_num)
    linarith only [h]
  apply atom_of_tangent_certificate (r := 0.66658889731080943635) (f := 0.4975631213271239185360)
    (l := -0.559529449985116064320) (u := -0.559529449985116064317) (by norm_num) (by norm_num)
  · apply profile_lower_of_boxes (a := 0.4668179702454574298450796)
      (z := 0.1230710217972670040878874) (by norm_num) strikeEight.1 strikeTwentyTwo.2
    have h := mul_le_mul_of_nonneg_right strikeLogFloor.2
      (by norm_num : 0 ≤ 1 - (0.4668179702454574298450796 : ℝ))
    linarith only [h]
  · have a := slope_enclosure (by norm_num : 0 ≤ (8 / 7 : ℝ))
      strikeEight.1 strikeEight.2 (by norm_num)
    have b := slope_enclosure (by norm_num : 0 ≤ (22 / 7 : ℝ)) strikeTwentyTwo.1 strikeTwentyTwo.2
      (by norm_num)
    dsimp [profileSlope, factorSlope, decay]
    linarith only [b.1, a.2]
  · have a := slope_enclosure (by norm_num : 0 ≤ (8 / 7 : ℝ))
      strikeEight.1 strikeEight.2 (by norm_num)
    have b := slope_enclosure (by norm_num : 0 ≤ (22 / 7 : ℝ)) strikeTwentyTwo.1 strikeTwentyTwo.2
      (by norm_num)
    dsimp [profileSlope, factorSlope, decay]
    linarith only [b.2, a.1]
  · norm_num
  · norm_num
  · have h : 1 ≤ Real.log (11 / 4) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (by norm_num : 0 < (11 / 4 : ℝ))]
      linarith only [Real.exp_one_lt_d9]
    linarith only [h]

/-- The same scalar stop-loss profile permits mass 0.328 at 1.85. Any
smaller mass at any smaller positive strike also obeys every profile bound. -/
theorem conrey_allows_proportion_atom {A p : ℝ} (hA : A ≤ 1.85)
    (hp : 0 ≤ p) (hp' : p ≤ 0.328) (v : ℝ) (hv : 0 ≤ v) :
    p * max (A - v) 0 ≤ conreyStopLossProfile v := by
  have hbase : ∀ v : ℝ, 0 ≤ v → (0.328 : ℝ) * max (1.85 - v) 0 ≤ conreyStopLossProfile v := by
    apply atom_of_tangent_certificate (r := 1) (f := 0.339)
      (l := -0.394) (u := -0.392) (by norm_num) (by norm_num)
    · apply profile_lower_of_boxes (a := 0.3189065573239704164472718)
        (z := 0.0431593092614525979845921) (by norm_num) unitEight.1 unitTwentyTwo.2
      have h := mul_le_mul_of_nonneg_right unitLogFloor.2
        (by norm_num : 0 ≤ 1 - (0.3189065573239704164472718 : ℝ))
      linarith only [h]
    · have a := slope_enclosure (by norm_num : 0 ≤ (8 / 7 : ℝ))
        unitEight.1 unitEight.2 (by norm_num)
      have b := slope_enclosure (by norm_num : 0 ≤ (22 / 7 : ℝ)) unitTwentyTwo.1 unitTwentyTwo.2
        (by norm_num)
      dsimp [profileSlope, factorSlope, decay]
      linarith only [b.1, a.2]
    · have a := slope_enclosure (by norm_num : 0 ≤ (8 / 7 : ℝ))
        unitEight.1 unitEight.2 (by norm_num)
      have b := slope_enclosure (by norm_num : 0 ≤ (22 / 7 : ℝ)) unitTwentyTwo.1 unitTwentyTwo.2
        (by norm_num)
      dsimp [profileSlope, factorSlope, decay]
      linarith only [b.2, a.1]
    · norm_num
    · norm_num
    · have h : 1 ≤ Real.log (11 / 4) := by
        apply Real.exp_le_exp.mp
        rw [Real.exp_log (by norm_num : 0 < (11 / 4 : ℝ))]
        linarith only [Real.exp_one_lt_d9]
      linarith only [h]
  exact ((mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hA v)) hp).trans
    (mul_le_mul_of_nonneg_right hp' (le_max_right _ _))).trans (hbase v hv)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ClosedSlopeTwo.conrey_window_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conrey_window_obstruction

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ClosedSlopeTwo.conrey_allows_proportion_atom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conrey_allows_proportion_atom

end ClosedSlopeTwo
end RiemannResearch.Analysis.ActualZeroOrdinate
