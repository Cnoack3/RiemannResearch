import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap
import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import Mathlib.Tactic

/-! # Inclusive microscopic pairs from a wider triangle

The centered increment over the outer annulus uses only positive differences
above the inner strike. Its exact subtraction leaves every tied occurrence.
The fixed-width boundedness application uses the uniform second moment of
Goldston--Lee--Schettler--Suriajaya (https://arxiv.org/abs/2503.15449,
Propositions 1 and 2) as the repository's explicit analytic input.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve
open ActualZeroOrdinate ActualZeroWindowVariance ActualZeroCollisionCertificate
  OrdinateCollisionCertificate MontgomeryPositiveGap DyadicZeroWasserstein

/-- Integrates only those pairs with strictly larger difference than the inner strike. -/
def outerPairTriangle (T b r : ℝ) : ℝ :=
  ∫ u in b..r, positiveGapMass T u - positiveGapMass T b

private theorem density_times_inclusive {T b : ℝ} (hT : 1 < T) (hb : 0 < b)
    (hN : 0 < Ncount 0 T) :
    (Ncount 0 T : ℝ) / unfoldedCutoff T * (1 + 2 * firstUnfoldedCoeff T b) =
      (actualCollision T : ℝ) / unfoldedCutoff T + 2 * positiveGapMass T b := by
  have hc : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  rw [firstUnfoldedCoeff, firstCoeff_eq_ties_add_positiveGapMass hT hb, hc, Nat.cast_add]
  field_simp [hn, hd.ne']
  ring

/-- Exact two-strike decomposition in which the inner pairs carry full
weight. A lower bound on the outer annulus gives an upper bound on them. -/
theorem window_increment_eq_inclusive_add_outer {T b r : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hb : 0 < b) (hbr : b ≤ r) :
    unfoldedWindowEnergy T r - unfoldedWindowEnergy T b =
      (r-b) * ((Ncount 0 T : ℝ) / unfoldedCutoff T * (1 + 2 * firstUnfoldedCoeff T b)) +
        2 * outerPairTriangle T b r := by
  rw [unfoldedWindowEnergy, unfoldedWindowEnergy,
    physicalTriangle_sub_eq_collision_add_positiveGapBand hT hb.le hbr,
    density_times_inclusive hT hb hN, outerPairTriangle,
    intervalIntegral.integral_sub (positiveGapMass_mono hT).intervalIntegrable
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold unfoldedCutoff
  ring

theorem firstCoeff_le_of_outerTriangle_bounds {T b r U A : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hb : 0 < b) (hbr : b < r)
    (hu : unfoldedWindowEnergy T r - unfoldedWindowEnergy T b ≤ U)
    (ha : A ≤ outerPairTriangle T b r) :
    firstUnfoldedCoeff T b ≤
      (unfoldedCutoff T / (Ncount 0 T : ℝ) * ((U - 2*A)/(r-b)) - 1)/2 := by
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hn : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  rw [window_increment_eq_inclusive_add_outer hT hN hb hbr.le] at hu
  have hx : (Ncount 0 T : ℝ) / unfoldedCutoff T * (1 + 2 * firstUnfoldedCoeff T b) ≤
      (U - 2*A)/(r-b) :=
    (le_div_iff₀ (sub_pos.mpr hbr)).2 (by rw [mul_comm]; linarith only [hu, ha])
  have hz := mul_le_mul_of_nonneg_left hx (div_pos hd hn).le
  have hcancel : unfoldedCutoff T / (Ncount 0 T : ℝ) *
      ((Ncount 0 T : ℝ) / unfoldedCutoff T) = 1 := by field_simp [hn.ne', hd.ne']
  rw [← mul_assoc, hcancel, one_mul] at hz
  linarith

/-- The published unit-scale second moment bounds the true count uniformly
for all positive widths up to one. The resulting constant does not decay
as the width shrinks. -/
theorem eventually_bounded_microscopic_firstCoeff (hG : GLSSPhysicalUnitTriangle) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ 1 → firstUnfoldedCoeff T q ≤ B := by
  obtain ⟨A,hA,h⟩ := hG
  let B := 4 + Real.log 4 / Real.pi^2 + A*(2+Real.sqrt (Real.log 4))
  have hratio : Tendsto (fun T : ℝ => unfoldedCutoff T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
    simpa only [unfoldedCutoff, inv_div, inv_one] using
      (tendsto_count_div_mainTerm.inv₀ (by norm_num : (1:ℝ) ≠ 0))
  refine ⟨B, ?_⟩
  filter_upwards [h, eventually_count_pos, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*(2*Real.pi)),
    hratio.eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num))] with T hTri hN hT hL hrat
  intro q hq hq1
  have hL' : 2 ≤ Real.log T / (2*Real.pi) := (le_div_iff₀ (by positivity)).2 hL
  have hu := (abs_le.mp (hTri 2 (by norm_num) hL')).2
  have hfrac : 2^2 / (Real.log T / (2*Real.pi)) ≤ (2:ℝ) :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hW : unfoldedWindowEnergy T 2 ≤ B := by
    dsimp only [B]
    norm_num only [show (2:ℝ)+2=4 by norm_num, show (2:ℝ)^2=4 by norm_num] at hu hfrac
    linarith only [hu, mul_le_mul_of_nonneg_left (add_le_add_right hfrac (Real.sqrt (Real.log 4))) hA]
  have hTpos := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hW₁ : 0 ≤ unfoldedWindowEnergy T 1 := by
    rw [unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps hT zero_le_one]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one (fun u _ => positiveGapMass_nonneg hT u)))
  have hsec := (unfoldedWindowEnergy_secant_bounds hT zero_le_one (show (1:ℝ)<2 by norm_num)).1
  norm_num only [show (2:ℝ)-1=1 by norm_num, div_one] at hsec
  have hp := (positiveGapMass_mono hT) hq1
  have hn : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hb : (Ncount 0 T : ℝ) / unfoldedCutoff T * (1 + 2 * firstUnfoldedCoeff T q) ≤ B := by
    rw [density_times_inclusive hT hq hN]
    change (actualCollision T : ℝ) / (T*Real.log T/(2*Real.pi)) + 2*positiveGapMass T q ≤ B
    linarith
  have hz := mul_le_mul_of_nonneg_left hb (div_pos hd hn).le
  have hcancel : unfoldedCutoff T / (Ncount 0 T : ℝ) *
      ((Ncount 0 T : ℝ) / unfoldedCutoff T) = 1 := by field_simp [hn.ne', hd.ne']
  rw [← mul_assoc, hcancel, one_mul] at hz
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hupper := mul_le_mul_of_nonneg_right hrat.le hB
  linarith

#print axioms window_increment_eq_inclusive_add_outer
#print axioms firstCoeff_le_of_outerTriangle_bounds
#print axioms eventually_bounded_microscopic_firstCoeff

end RiemannResearch.Analysis.SinePalmGapBlockSieve
