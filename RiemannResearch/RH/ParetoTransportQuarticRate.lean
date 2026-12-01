/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoTransportRate
import RiemannResearch.Analysis.ReflectedParetoQuartic
import RiemannResearch.Analysis.PRZZStopLossCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourth-moment asymptotics for the optimal reflected empirical transport

The source inputs are the repository's explicit cumulative Conrey stop-loss
estimate, PRZZ critical-line fraction, uniform Selberg density and edge clearance.
The expansion itself needs only the latter two. The absolute RH criterion
uses the sum of the row costs over occurrences. -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate ReflectedPareto

private theorem actualWasserstein_sq (T : ℝ) :
    (actualWasserstein T)^2 =
      (∑ j : Copies T, ReflectedPareto.radialCost (copyDisplacement T j)) / (Ncount 0 T : ℝ) := by
  rw [actualWasserstein_eq, Real.sq_sqrt]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => ReflectedPareto.radialCost_nonneg _))
    (Nat.cast_nonneg _)

/-- Exact fourth-order decomposition of the optimal coupling cost at every cutoff. -/
theorem actualWasserstein_sq_eq_quartic_add_remainder (T : ℝ) :
    (actualWasserstein T)^2 = quarticCoefficient * displacementMoment T 4 +
      (∑ j : Copies T, (ReflectedPareto.radialCost (copyDisplacement T j) -
        quarticCoefficient * (copyDisplacement T j)^4)) / (Ncount 0 T : ℝ) := by
  rw [actualWasserstein_sq, displacementMoment, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Multiplicity-exact finite-height bound on the error after subtracting the leading term. -/
theorem actualWasserstein_quartic_error {T g : ℝ} (hg : 0 < g)
    (hclear : ∀ j : Copies T, copyDisplacement T j ≤ 1/2-g) :
    0 ≤ (actualWasserstein T)^2 - quarticCoefficient * displacementMoment T 4 ∧
    (actualWasserstein T)^2 - quarticCoefficient * displacementMoment T 4 ≤
      8192 * displacementMoment T 6 +
        (1/(2*g)) * (strictTail T (1/4) / (Ncount 0 T : ℝ)) := by
  let e (j : Copies T) := ReflectedPareto.radialCost (copyDisplacement T j) -
    quarticCoefficient * (copyDisplacement T j)^4
  have heq : (actualWasserstein T)^2 - quarticCoefficient * displacementMoment T 4 =
      (∑ j : Copies T, e j) / (Ncount 0 T : ℝ) := by
    rw [actualWasserstein_sq_eq_quartic_add_remainder]
    dsimp only [e]
    ring
  rw [heq]
  have hrow (j : Copies T) : 0 ≤ e j := sub_nonneg.mpr
    (quarticCoefficient_mul_le_radialCost (abs_nonneg _) (displacement_lt_half j.1.2))
  refine ⟨div_nonneg (Finset.sum_nonneg (fun j _ => hrow j)) (Nat.cast_nonneg _), ?_⟩
  have h (j : Copies T) : e j ≤ 8192 * (copyDisplacement T j)^6 +
      (1/(2*g)) * (if 1/4 < copyDisplacement T j then 1 else 0) := by
    have hd : 0 ≤ copyDisplacement T j := abs_nonneg _
    split_ifs with hq
    · have hr := radialCost_le_inverse_clearance hd hg (hclear j)
      have hcoef := mul_nonneg quarticCoefficient_pos.le (pow_nonneg hd 4)
      dsimp only [e]
      nlinarith only [hr, hcoef, pow_nonneg hd 6]
    · simpa only [e, mul_zero, add_zero] using (radialCost_quartic_remainder hd (le_of_not_gt hq)).2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simpa only [displacementMoment, strictTail, FiniteStrictTail.tail, add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))

/-- At the logarithmic scale the signed error is between zero and K/(log T)².
The sixth moment and the outer-quarter cost are controlled separately. -/
theorem scaled_actualWasserstein_quartic_asymptotic {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2-κ/Real.log T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      let L := Real.log T
      let error := L^4 * (actualWasserstein T)^2 -
        quarticCoefficient * (L^4 * displacementMoment T 4)
      0 ≤ error ∧ error ≤ K/L^2 := by
  obtain ⟨M,hM,hmom⟩ := exists_selberg_displacementMoment_bound ha hD
  obtain ⟨C,hC,htail⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  let K := 8192*(M*720)/a^6 + C*5040/(2*κ*(a/4)^7)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hmom, htail, hclear, eventually_gt_atTop (1:ℝ)] with T hm ht he hT
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hx : 0 < a*L*(1/4 : ℝ) := by positivity
  have hm6 : displacementMoment T 6 ≤ M*720/(a*L)^6 := by
    apply (le_div_iff₀ (pow_pos (mul_pos ha hL) _)).mpr
    have h := hm 5
    norm_num [Nat.factorial,L] at h ⊢
    exact h
  have he7 : Real.exp (-(a*L)*(1/4)) ≤ 5040/(a*L*(1/4))^7 := by
    rw [show -(a*L)*(1/4) = -(a*L*(1/4)) by ring, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx _)).mpr
    have h := Real.pow_div_factorial_le_exp (a*L*(1/4)) hx.le 7
    norm_num [Nat.factorial] at h
    linarith
  have ht' := (ht (1/4) (by constructor <;> norm_num)).trans
    (mul_le_mul_of_nonneg_left he7 hC)
  have hraw := actualWasserstein_quartic_error (div_pos hκ hL) he
  have hs : (actualWasserstein T)^2 - quarticCoefficient * displacementMoment T 4 ≤
      8192*(M*720/(a*L)^6) + (1/(2*(κ/L)))*(C*(5040/(a*L*(1/4))^7)) :=
    hraw.2.trans (add_le_add (mul_le_mul_of_nonneg_left hm6 (by norm_num))
      (mul_le_mul_of_nonneg_left ht' (by positivity)))
  have hscaled := mul_le_mul_of_nonneg_left hs (pow_nonneg hL.le 4)
  have hid : L^4*(8192*(M*720/(a*L)^6) + (1/(2*(κ/L)))*(C*(5040/(a*L*(1/4))^7))) =
      K/L^2 := by dsimp [K]; field_simp [ha.ne',hL.ne',hκ.ne']
  rw [hid] at hscaled
  dsimp only
  constructor
  · nlinarith only [mul_nonneg (pow_nonneg hL.le 4) hraw.1]
  · nlinarith only [hscaled]

/-- The PRZZ-weighted profile supplies the leading limsup without a fourth-moment limit. -/
theorem przz_scaled_actualWasserstein_limsup (hF : ConreyStopLossHypothesis)
    (hp : PRZZLineProportion) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2-κ/Real.log T) :
    limsup (fun T : ℝ => (Real.log T)^4*(actualWasserstein T)^2) atTop ≤
      12 * quarticCoefficient * ∫ v in Ioi (0:ℝ), v^2 * fractionStopLossProfile 0.582706038 v := by
  obtain ⟨K,_,hrem⟩ := scaled_actualWasserstein_quartic_asymptotic ha hκ hD hclear
  let I := ∫ v in Ioi (0:ℝ), v^2 * fractionStopLossProfile 0.582706038 v
  have hzero : Tendsto (fun T : ℝ => K/(Real.log T)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop)
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/(2*quarticCoefficient) :=
    div_pos hε (mul_pos (by norm_num) quarticCoefficient_pos)
  have hm := eventual_scaled_fourthMoment_of_strikeBound
    (fractionStopLoss_measurable (by norm_num : (0:ℝ) ≤ 0.582706038))
    (fun _ hv => (fractionStopLoss_bounds (by norm_num) hv).1)
    (hp.fractionStrikeBound hF) (fractionStopLoss_square_integrable (by norm_num)) ha hD he
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (.of_forall fun T => show 0 ≤ (Real.log T)^4*(actualWasserstein T)^2 by positivity))
  filter_upwards [hm, hrem, hzero.eventually_lt_const (half_pos hε)] with T hmoment herror hsmall
  change (Real.log T)^4 * displacementMoment T 4 ≤ 12*I + ε/(2*quarticCoefficient) at hmoment
  have hmul := mul_le_mul_of_nonneg_left hmoment quarticCoefficient_pos.le
  have hid : quarticCoefficient*(12*I+ε/(2*quarticCoefficient)) =
      12*quarticCoefficient*I+ε/2 := by field_simp [quarticCoefficient_pos.ne']
  rw [hid] at hmul
  change (Real.log T)^4*(actualWasserstein T)^2 ≤ 12*quarticCoefficient*I+ε
  linarith only [hmul,herror.2,hsmall]

/-- Rational upper certificate for the logarithmically rescaled squared distance. -/
theorem przz_scaled_actualWasserstein_limsup_lt (hF : ConreyStopLossHypothesis)
    (hp : PRZZLineProportion) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2-κ/Real.log T) :
    limsup (fun T : ℝ => (Real.log T)^4*(actualWasserstein T)^2) atTop < 96.82 := by
  apply lt_of_le_of_lt (przz_scaled_actualWasserstein_limsup hF hp ha hκ hD hclear)
  have h := mul_le_mul_of_nonneg_left przz_square_area_lt.le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) quarticCoefficient_pos.le)
  nlinarith only [h, quarticCoefficient_lt_5849]

/-- An explicit eventual constant in Wasserstein units. -/
theorem przz_eventually_actualWasserstein_lt (hF : ConreyStopLossHypothesis)
    (hp : PRZZLineProportion) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2-κ/Real.log T) :
    ∀ᶠ T : ℝ in atTop, actualWasserstein T < 9.84/(Real.log T)^2 := by
  obtain ⟨K, _, hK⟩ := actualWasserstein_inverse_log_sq ha hκ hD hclear
  have hbound : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℝ => (Real.log T)^4*(actualWasserstein T)^2) := by
    refine ⟨K^2, ?_⟩
    apply eventually_map.mpr
    filter_upwards [hK, eventually_gt_atTop (1:ℝ)] with T hT ht
    have hl := sq_pos_of_pos (Real.log_pos ht)
    have hw : 0 ≤ actualWasserstein T := by rw [actualWasserstein_eq]; exact Real.sqrt_nonneg _
    have h := pow_le_pow_left₀ (mul_nonneg hw hl.le) ((le_div_iff₀ hl).mp hT) 2
    calc
      (Real.log T)^4*(actualWasserstein T)^2 = (actualWasserstein T*(Real.log T)^2)^2 := by ring
      _ ≤ K^2 := h
  filter_upwards [eventually_lt_of_limsup_lt
    (przz_scaled_actualWasserstein_limsup_lt hF hp ha hκ hD hclear) hbound,
    eventually_gt_atTop (1:ℝ)] with T hs hT
  apply (lt_div_iff₀ (sq_pos_of_pos (Real.log_pos hT))).mpr
  nlinarith only [hs, sq_nonneg (actualWasserstein T*(Real.log T)^2 - 9.84)]

/-- info: 'RiemannResearch.RH.Pareto.ReflectedTransport.przz_eventually_actualWasserstein_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms przz_eventually_actualWasserstein_lt

end RiemannResearch.RH.Pareto.ReflectedTransport
